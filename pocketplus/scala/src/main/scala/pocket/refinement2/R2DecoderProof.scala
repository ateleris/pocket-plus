package pocket.refinement2

import datastructure.Utils.compareIntPreservedByToBigInt
import datastructure.arrays.BitArray
import pocket.PocketImperative.Errors
import pocket.PocketImperative.Witnesses.bits
import pocket.refinement1.{R1Decoder, R1DecoderState}
import pocket.refinement2.Clock.nextTime
import pocket.refinement2.R2DecoderState.r1View
import pocket.specification.{Decoder, DecoderState}
import pocket.specification.EncDecUtils.{isAllZero, isByteAligned}
import stainless.annotation.{ghost, inlineOnce, opaque, pure}
import stainless.collection.List
import stainless.lang.{BigInt, None, Option, Some, requireWitness, unfold}
import stainless.lang.StaticChecks.{Ensuring, require}

/** What a decoding step of R2 must agree with: Decoder.decodePrefix or Decoder.decodePacket for the bits it reads,
  * and R1Decoder.stepWithLoss for its result. */
object R2DecoderProof {
  /** Reintroduce the clock to use the specification's two parsing interfaces.
    * The clock does not affect parsing. Only R2 saturates it on commit. */
  @ghost @pure
  def expected(s: R1DecoderState, t: Int, packet: List[Boolean], padded: Boolean):
      Option[(List[Boolean], DecoderState, List[Boolean])] = {
    require(0 <= t && (!padded || isByteAligned(packet)))
    requireWitness(expected(R1DecoderState(1, List(false), List(false)), 0, List[Boolean](), true))
    val state = DecoderState(BigInt(t), s.f, s.itMinusOne, s.mtMinusOne)
    if padded then Decoder.decodePacket(state, packet) else Decoder.decodePrefix(state, packet)
  }

  /** The contract of both entry points. The step accepts the packet exactly when R1Decoder.stepWithLoss does. It
    * then gives the same input vector and next state, and returns the length of the output vector. A rejected
    * packet leaves the R1 view and the clock unchanged, so that the caller can retry; packetLost then
    * gives the state of stepWithLoss. ErrMalformed tells that the packet does not decode at all. */
  @ghost @pure @inline
  def agrees(before: R2DecoderState, st: R2DecoderState, packet: BitArray, out: BitArray,
             n: Int, padded: Boolean): Boolean = {
    require(packet.valid && (!padded || isByteAligned(packet.toList)))
    requireWitness(agrees(R2DecoderState.witness(), R2DecoderState.witness(), bits(8), bits(8), 0, false))
    before.lemmaInvariant()
    val parsed = expected(r1View(before).st, before.t, packet.toList, padded)
    val (decoded, next) = R1Decoder.stepWithLoss(r1View(before), Some(packet.toList), !padded)
    out.valid && out.size == st.f && st.f == before.f &&
      (n == Errors.ErrMalformed) == parsed.isEmpty && (n < 0) == decoded.isEmpty &&
      (if n < 0 then (n == Errors.ErrMalformed || n == Errors.ErrNotGuaranteed) && st.t == before.t && r1View(st) == r1View(before)
       else n > 0 && n <= packet.size && decoded == Some(out.toList) && st.t == nextTime(before.t) && r1View(st) == next &&
         (parsed match {
           case Some((_, _, suffix)) => suffix == packet.toList.drop(BigInt(n)) && BigInt(n) + suffix.size == packet.toList.size
           case None() => false
         }))
  }

  /** Both interfaces, and the decoding of R1, from the parser that they share. */
  @ghost @opaque @inlineOnce
  def lemmaExpected(s: R1DecoderState, t: Int, packet: List[Boolean], padded: Boolean): Unit = {
    require(0 <= t && (!padded || isByteAligned(packet)))
    requireWitness(lemmaExpected(R1DecoderState(1, List(false), List(false)), 0, List[Boolean](), true))
    compareIntPreservedByToBigInt(t, 0)
    val state = DecoderState(BigInt(t), s.f, s.itMinusOne, s.mtMinusOne)
    unfold(expected(s, t, packet, padded))
    if padded then unfold(Decoder.decodePacket(state, packet))
    unfold(Decoder.decodePrefix(state, packet))
    unfold(R1Decoder.decodeVector(s, packet, !padded))
  }.ensuring(_ => {
    val result = expected(s, t, packet, padded)
    val decoded = R1Decoder.decodeVector(s, packet, !padded)
    Decoder.decodeFieldsPrefix(s.f, s.itMinusOne, s.mtMinusOne, packet) match {
      case None() => result.isEmpty && decoded.isEmpty
      case Some((it, mt, rest)) =>
        if padded && (rest.size > 7 || !isAllZero(rest)) then result.isEmpty && decoded.isEmpty
        else result == Some((it, DecoderState(BigInt(t) + 1, s.f, it, mt), rest)) &&
          decoded == Some((it, R1DecoderState(s.f, it, mt)))
    }
  })
}
