/* pocketplus-scala pocketbench adapter: per-packet hooks over EntryPoints.encode and EntryPoints.decode of
 * pocketplus's functional specification (package pocket.specification), run on the JVM. All the checks and
 * decisions are in pocket.specification.EntryPoints: this file only maps the hooks to it. */
package pocketplusscala

import pocketbench.adapter.{Codec, Decoded, HookError, Plumbing, Record}
import pocket.specification.{EncoderState, EntryPoints}
import stainless.collection.{List as SList}
import stainless.lang.{None as SNone, Some as SSome}

object Adapter extends Codec {
  final class Enc(val f: Int, var params: EncoderState)
  final class Dec(var state: EntryPoints.DecoderEntryState)

  val buildProfile = "Stainless dotc to JVM bytecode, List[Boolean] / BigInt specification"
  val limitations =
    "functional specification (List[Boolean], BigInt), far slower than the codecs, so for " +
      "validation, not timing; packets up to 65535 bits; input that fails EncoderState.paramsInvariant " +
      "(F in 1..65535) or Encoder.paramsTraceValid (R <= 7, f_t = r_t = 1 while t <= R_t) is not " +
      "representable; the initial mask and input fields must have zero padding; " +
      "after lost or rejected packets, a packet with r_t = 0 is decoded only if at most V_t packets were " +
      "missed; a full mask is not checked against the mask rebuilt from h_t"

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
    EntryPoints.encode(state.params, inputField(field, state.f), pt, ft, rt, BigInt(robustness)) match {
      case SSome((packet, next)) =>
        state.params = next
        EntryPoints.toBytes(packet)
      case _ => throw HookError.notRepresentable
    }
  }

  def decCreate(f: Long, records: IndexedSeq[Record]): Dec =
    EntryPoints.initialDecoderEntryState(if (f == 0) SNone[BigInt]() else SSome(BigInt(f))) match {
      case SSome(state) => Dec(state)
      case _ => throw HookError.notRepresentable
    }

  def decPacket(state: Dec, data: Array[Byte], declaredBits: Long, availBits: Long): Decoded = {
    val bits = EntryPoints.readPacket(data, declaredBits) match {
      case SSome(bits) => bits
      case _ => throw HookError(s"codec error: a packet declares $declaredBits bits and $availBits arrived")
    }
    // pocketbench feeds the decoder test vectors of the yellow book (CCSDS 124.0-Y-1, section 3.3), where the
    // bits after the output vector, up to the declared length, are to be ignored: turn that rule on.
    val (decoded, next) = EntryPoints.decode(state.state, bits, yellowBookTrailingBits = true)
    state.state = next
    decoded match {
      case SSome(it) =>
        val (bytes, bits) = EntryPoints.toBytes(it)
        Decoded.Field(bytes, bits)
      case _ => Decoded.Failed
    }
  }

  def decLost(state: Dec): Unit = state.state = EntryPoints.afterLostPacket(state.state)

  def decTrailerF(state: Dec): Long = state.state.f match {
    case SSome(f) => f.toLong
    case _ => 0
  }

  def main(args: Array[String]): Unit = Plumbing.main(this, args)
}
