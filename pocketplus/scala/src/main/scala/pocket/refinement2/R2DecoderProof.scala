package pocket.refinement2

import datastructure.Utils.compareIntPreservedByToBigInt
import datastructure.arrays.BitArray
import pocket.PocketImperative.Errors
import pocket.PocketImperative.Witnesses.bits
import pocket.refinement1.R1DecoderState
import pocket.refinement2.Clock.nextTime
import pocket.specification.{Decoder, DecoderState}
import pocket.specification.EncDecUtils.{isAllZero, isByteAligned}
import stainless.annotation.{ghost, inlineOnce, opaque, pure}
import stainless.collection.List
import stainless.lang.{BigInt, None, Option, Some, requireWitness, unfold}
import stainless.lang.StaticChecks.{Ensuring, require}

/** What a decoding step of R2 must agree with: Decoder.decodePrefix or Decoder.decodePacket. */
object R2DecoderProof {
  /** Reintroduce the clock to use the specification's two parsing interfaces.
    * The clock does not affect parsing. Only R2 saturates it on commit. */
  @ghost @pure
  def expected(s: R1DecoderState, t: Int, packet: List[Boolean], padded: Boolean):
      Option[(List[Boolean], DecoderState, List[Boolean])] = {
    require(0 <= t && (!padded || isByteAligned(packet)))
    requireWitness(expected(R1DecoderState(1, List(false), List(false)), 0, List[Boolean](), true))
    compareIntPreservedByToBigInt(t, 0)
    val state = DecoderState(BigInt(t), s.f, s.itMinusOne, s.mtMinusOne)
    if padded then Decoder.decodePacket(state, packet) else Decoder.decodePrefix(state, packet)
  }

  /** The contract of both entry points: `st`, `out` and the returned `n` are what the specification
    * gives for `packet` from the state `before`. A rejected packet leaves the compacted state, the
    * clock and the loss counters unchanged. */
  @ghost @pure @inline
  def agrees(before: R2DecoderState, st: R2DecoderState, packet: BitArray, out: BitArray,
             n: Int, padded: Boolean): Boolean = {
    require(packet.valid && (!padded || isByteAligned(packet.toList)))
    requireWitness(agrees(R2DecoderState.witness(), R2DecoderState.witness(), bits(8), bits(8), 0, false))
    before.lemmaInvariant()
    out.valid && out.size == st.f && st.f == before.f &&
      st.unknownMasks == before.unknownMasks && st.unknownInputs == before.unknownInputs &&
      (expected(R2DecoderState.compact(before), before.t, packet.toList, padded) match {
        case None() => n == Errors.ErrMalformed && st.t == before.t && R2DecoderState.compact(st) == R2DecoderState.compact(before)
        case Some((it, next, suffix)) =>
          0 < n && n <= packet.size && BigInt(n) + suffix.size == packet.toList.size &&
            suffix == packet.toList.drop(BigInt(n)) && out.toList == it &&
            st.t == nextTime(before.t) && R2DecoderState.compact(st) == R1DecoderState.compact(next)
      })
  }

  @ghost @opaque @inlineOnce
  def lemmaExpected(s: R1DecoderState, t: Int, packet: List[Boolean], padded: Boolean): Unit = {
    require(0 <= t && (!padded || isByteAligned(packet)))
    requireWitness(lemmaExpected(R1DecoderState(1, List(false), List(false)), 0, List[Boolean](), true))
    compareIntPreservedByToBigInt(t, 0)
    val state = DecoderState(BigInt(t), s.f, s.itMinusOne, s.mtMinusOne)
    unfold(expected(s, t, packet, padded))
    if padded then unfold(Decoder.decodePacket(state, packet))
    unfold(Decoder.decodePrefix(state, packet))
  }.ensuring(_ => {
    val result = expected(s, t, packet, padded)
    Decoder.decodeFieldsPrefix(s.f, s.itMinusOne, s.mtMinusOne, packet) match {
      case None() => result.isEmpty
      case Some((it, mt, rest)) =>
        if padded && (rest.size > 7 || !isAllZero(rest)) then result.isEmpty
        else result == Some((it, DecoderState(BigInt(t) + 1, s.f, it, mt), rest))
    }
  })
}
