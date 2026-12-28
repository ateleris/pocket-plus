/* pocketplus-scala pocketbench adapter: per-packet hooks over Encoder.step and Decoder.step of
 * pocketplus's functional specification (package pocket.specification), run on the JVM. */
package pocketplusscala

import pocketbench.adapter.{Codec, Decoded, HookError, Plumbing, Record}
import pocket.format.PackedBits
import pocket.specification.{Decoder, DecoderState, Encoder, EncoderState, RunLengthEncDec}
import pocket.specification.EncoderState.build0
import stainless.collection.{Cons, List as SList, Nil as SNil}
import stainless.lang.{Some as SSome}

object Adapter extends Codec {
  final class Enc(val f: Int, var params: EncoderState)
  final class Dec(val f: Long, var state: Option[DecoderState])

  val buildProfile = "Stainless dotc to JVM bytecode, List[Boolean] / BigInt specification"
  val limitations =
    "functional specification (List[Boolean], BigInt), far slower than the codecs, so for " +
      "validation, not timing; packets up to 65535 bits; input that fails EncoderState.paramsInvariant " +
      "(F in 1..65535) or Encoder.paramsTraceValid (R <= 7, f_t = r_t = 1 while t <= R_t) is not " +
      "representable; the initial mask and input fields must have zero padding; " +
      "no packet-loss handling and no decoding with F unknown (every packet reports failed)"

  private val MaxF: Long = RunLengthEncDec.MAX_F.toLong

  private def inputField(bytes: Array[Byte], f: Long): SList[Boolean] =
    PackedBits.readField(bytes, f).getOrElse(throw HookError.notRepresentable)

  private def toBytes(bits: SList[Boolean]): (Array[Byte], Long) = {
    val out = scala.collection.mutable.ArrayBuffer.empty[Byte]
    var cur = 0
    var n = 0L
    var l = bits
    while (!l.isEmpty) {
      if (l.head) cur |= 0x80 >> (n & 7).toInt
      n += 1
      if ((n & 7) == 0) { out += cur.toByte; cur = 0 }
      l = l.tail
    }
    if ((n & 7) != 0) out += cur.toByte
    (out.toArray, n)
  }

  def encCreate(f: Option[Long], mask: Option[Record]): Enc = (f, mask) match {
    case (Some(fv), Some(m)) =>
      val m0 = inputField(m.data, fv)
      val b0 = build0(fv)
      if (!EncoderState.paramsInvariant(0, fv, m0, SNil(), b0, b0, m0, SNil()))
        throw HookError.notRepresentable
      Enc(fv.toInt, EncoderState(0, fv, m0, SNil(), b0, b0, m0, SNil()))
    case _ => throw HookError.notRepresentable
  }

  def encPacket(state: Enc, flag: Int, field: Array[Byte]): (Array[Byte], Long) = {
    val robustness = flag & 0x0f
    val ft = (flag & 0x40) != 0
    val pt = (flag & 0x20) != 0
    val rt = (flag & 0x10) != 0
    if (!Encoder.paramsTraceValid(state.params.t, Cons(ft, SNil()), Cons(rt, SNil()),
        Cons(BigInt(robustness), SNil())))
      throw HookError.notRepresentable
    val (packet, next) =
      Encoder.step(state.params, inputField(field, state.f), pt, ft, rt, BigInt(robustness))
    state.params = next
    toBytes(packet)
  }

  def decCreate(f: Long, records: IndexedSeq[Record]): Dec =
    if (f == 0) Dec(0, None)
    else if (f > MaxF) throw HookError.notRepresentable
    else Dec(f, Some(DecoderState(0, f, build0(f), build0(f))))

  def decPacket(state: Dec, data: Array[Byte], declaredBits: Long, availBits: Long): Decoded =
    state.state match {
      case None => Decoded.Failed
      case Some(st) =>
        Decoder.step(st, PackedBits.toBits(data, availBits)) match {
          case (SSome(it), next) =>
            state.state = Some(next)
            val (bytes, bits) = toBytes(it)
            Decoded.Field(bytes, bits)
          case _ => Decoded.Failed
        }
    }

  def decLost(state: Dec): Unit = ()

  def decTrailerF(state: Dec): Long = state.f

  def main(args: Array[String]): Unit = Plumbing.main(this, args)
}
