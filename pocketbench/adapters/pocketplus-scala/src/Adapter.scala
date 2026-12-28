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
  final class Dec(var f: Long, var state: Option[DecoderState])

  val buildProfile = "Stainless dotc to JVM bytecode, List[Boolean] / BigInt specification"
  val limitations =
    "functional specification (List[Boolean], BigInt), far slower than the codecs, so for " +
      "validation, not timing; packets up to 65535 bits; input that fails EncoderState.paramsInvariant " +
      "(F in 1..65535) or Encoder.paramsTraceValid (R <= 7, f_t = r_t = 1 while t <= R_t) is not " +
      "representable; the initial mask and input fields must have zero padding; " +
      "no packet-loss handling; with F unknown, packets report failed until one with f_t = r_t = 1"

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
        case SSome(st) => Dec(f, Some(st))
        case _ => throw HookError.notRepresentable
      }

  def decPacket(state: Dec, data: Array[Byte], declaredBits: Long, availBits: Long): Decoded = {
    val bits = EntryPoints.toBits(data, availBits)
    state.state match {
      // F is not known yet: EntryPoints.decodeDiscoverF reads it from a packet with f_t = r_t = 1.
      case None =>
        EntryPoints.decodeDiscoverF(bits) match {
          case SSome((it, next)) => decoded(state, it, next)
          case _ => Decoded.Failed
        }
      case Some(st) =>
        Decoder.step(st, bits) match {
          case (SSome(it), next) => decoded(state, it, next)
          case _ => Decoded.Failed
        }
    }
  }

  private def decoded(state: Dec, it: SList[Boolean], next: DecoderState): Decoded = {
    state.f = next.f.toLong
    state.state = Some(next)
    val (bytes, bits) = EntryPoints.toBytes(it)
    Decoded.Field(bytes, bits)
  }

  def decLost(state: Dec): Unit = ()

  def decTrailerF(state: Dec): Long = state.f

  def main(args: Array[String]): Unit = Plumbing.main(this, args)
}
