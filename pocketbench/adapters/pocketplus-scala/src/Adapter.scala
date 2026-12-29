/* pocketplus-scala pocketbench adapter: per-packet hooks over Encoder.step and Decoder.step of
 * pocketplus's functional specification (package pocket.specification), run on the JVM. What is needed
 * around the two steps (checks of the inputs, bytes to bits, finding F) is in pocket.specification.EntryPoints. */
package pocketplusscala

import pocketbench.adapter.{Codec, Decoded, HookError, Plumbing, Record}
import pocket.specification.{Decoder, DecoderState, EncoderState, EntryPoints}
import stainless.collection.{List as SList}
import stainless.lang.{Some as SSome}

object Adapter extends Codec {
  final class Enc(val f: Int, var params: EncoderState)
  /** `f` is 0 while unknown. `state` is None while the decoder is not synchronized with the encoder: before the
    * first packet with f_t = r_t = 1, and from a lost or rejected packet to the next one with f_t = r_t = 1. */
  final class Dec(var f: Long, var state: Option[DecoderState])

  val buildProfile = "Stainless dotc to JVM bytecode, List[Boolean] / BigInt specification"
  val limitations =
    "functional specification (List[Boolean], BigInt), far slower than the codecs, so for " +
      "validation, not timing; packets up to 65535 bits; input that fails EncoderState.paramsInvariant " +
      "(F in 1..65535) or Encoder.paramsTraceValid (R <= 7, f_t = r_t = 1 while t <= R_t) is not " +
      "representable; the initial mask and input fields must have zero padding; " +
      "packets report failed until one with f_t = r_t = 1, at the start and after a lost or rejected " +
      "packet, whatever the robustness level"

  private def inputField(bytes: Array[Byte], f: Long): SList[Boolean] =
    EntryPoints.readField(bytes, f) match {
      case SSome(bits) => bits
      case _ => throw HookError.notRepresentable
    }

  def encCreate(f: Option[Long], mask: Option[Record]): Enc = (f, mask) match {
    case (Some(fv), Some(m)) =>
      EntryPoints.initialEncoderState(BigInt(fv), inputField(m.data, fv)) match {
        case SSome(params) => Enc(fv.toInt, params)
        case _ => throw HookError.notRepresentable
      }
    case _ => throw HookError.notRepresentable
  }

  def encPacket(state: Enc, flag: Int, field: Array[Byte]): (Array[Byte], Long) = {
    val robustness = flag & 0x0f
    val ft = (flag & 0x40) != 0
    val pt = (flag & 0x20) != 0
    val rt = (flag & 0x10) != 0
    EntryPoints.encoderStep(state.params, inputField(field, state.f), pt, ft, rt, BigInt(robustness)) match {
      case SSome((packet, next)) =>
        state.params = next
        EntryPoints.toBytes(packet)
      case _ => throw HookError.notRepresentable
    }
  }

  def decCreate(f: Long, records: IndexedSeq[Record]): Dec =
    if (f == 0) Dec(0, None)
    else
      EntryPoints.initialDecoderState(BigInt(f)) match {
        case SSome(_) => Dec(f, None)
        case _ => throw HookError.notRepresentable
      }

  def decPacket(state: Dec, data: Array[Byte], declaredBits: Long, availBits: Long): Decoded = {
    val bits = EntryPoints.readPacket(data, declaredBits) match {
      case SSome(bits) => bits
      case _ => throw HookError(s"codec error: a packet declares $declaredBits bits and $availBits arrived")
    }
    // The bits after the output vector, up to the declared length, are ignored (yellow book).
    state.state match {
      // A packet with f_t = r_t = 1 carries F, the whole mask and the whole input: it does not need a state.
      case None =>
        EntryPoints.decodeDiscoverF(bits) match {
          case SSome((it, next, _)) if state.f == 0 || next.f == state.f => decoded(state, it, next)
          case _ =>
            // A packet cut inside I_t is rejected, but it gives F when F is not known yet.
            if (state.f == 0)
              EntryPoints.inputVectorLengthOfTruncated(bits) match {
                case SSome(f) => state.f = f.toLong
                case _ =>
              }
            Decoded.Failed
        }
      case Some(st) =>
        Decoder.decodePrefix(st, bits) match {
          case SSome((it, next, _)) => decoded(state, it, next)
          case _ =>
            loseSynchronization(state)
            Decoded.Failed
        }
    }
  }

  /** The state does not have the changes of a packet that was lost or rejected. Decoding the next packets from
    * it could give wrong inputs without any error. */
  private def loseSynchronization(state: Dec): Unit = state.state = None

  private def decoded(state: Dec, it: SList[Boolean], next: DecoderState): Decoded = {
    state.f = next.f.toLong
    state.state = Some(next)
    val (bytes, bits) = EntryPoints.toBytes(it)
    Decoded.Field(bytes, bits)
  }

  def decLost(state: Dec): Unit = loseSynchronization(state)

  def decTrailerF(state: Dec): Long = state.f

  def main(args: Array[String]): Unit = Plumbing.main(this, args)
}
