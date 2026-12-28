package pocket.refinement2

import datastructure.arrays.BitArray
import pocket.PocketImperative.{Errors, Layout, copyBits, lemmaWidth}
import pocket.PocketImperative.Witnesses.bits
import pocket.refinement2.StateRefinement.{decoderView, nextTime}
import stainless.annotation.{cCode, ghost, inlineOnce}
import stainless.collection.List
import stainless.lang.{BigInt, StaticChecks, ghost => ghostExpr, old, requireWitness, unfold}
import stainless.lang.StaticChecks.Ensuring

/** Mutable decoder state and the corresponding GenC entry points. */
object R2Decoder {
  @ghost
  def decoderInvariant(f: Int, t: Int, lastInput: BitArray, mask: BitArray, unknownMasks: Int, unknownInputs: Int, xt: BitArray, sentMask: BitArray): Boolean = {
    1 <= f && f <= Layout.MaxF &&
    0 <= t && t <= Layout.TSaturation &&
    lastInput.valid && lastInput.size == f &&
    mask.valid && mask.size == f &&
    0 <= unknownMasks && unknownMasks <= Layout.LossSaturation &&
    0 <= unknownInputs && unknownInputs <= Layout.LossSaturation &&
    xt.valid && xt.size == f &&
    sentMask.valid && sentMask.size == f
  }

  /** Decoder state of one stream (green book 3.3.2). F is fixed at creation. */
  case class DecoderState(
      f: Int,
      var t: Int,                        // saturating at Layout.TSaturation
      lastInput: BitArray,               // I_{t-1}
      mask: BitArray,                    // M_{t-1}
      var unknownMasks: Int,             // L^M_t, saturating at Layout.LossSaturation
      var unknownInputs: Int,            // L^I_t, saturating at Layout.LossSaturation
      xt: BitArray,                      // scratch: X_t
      sentMask: BitArray                 // scratch: reconstructed M_t, kept apart until the checks pass (green book 3.3.3.2)
  ) {
    StaticChecks.require(decoderInvariant(f, t, lastInput, mask, unknownMasks, unknownInputs, xt, sentMask))

    @ghost
    @inlineOnce
    def lemmaInvariant(): Unit = {}.ensuring(_ => decoderInvariant(f, t, lastInput, mask, unknownMasks, unknownInputs, xt, sentMask))
  }

  def witnessState(): DecoderState =
    DecoderState(8, 0, bits(8), bits(8), 0, 0, bits(8), bits(8))

  /** Reset the decoder to time step 0. The first packet supplies the full mask and
    * uncompressed input, even when the encoder starts with a nonzero initial mask.
    *
    * @param st decoder state, sized by the caller for its f; every non-scratch field is overwritten
    */
  @cCode.`export`
  def decoderInit(st: DecoderState): Unit = {
    requireWitness(decoderInit(witnessState()))
    ghostExpr(st.lemmaInvariant())
    st.t = 0
    ghostExpr(lemmaWidth(st.lastInput, st.f))
    st.lastInput.clear()
    ghostExpr(lemmaWidth(st.mask, st.f))
    st.mask.clear()
    st.unknownMasks = 0
    st.unknownInputs = 0
    ghostExpr(unfold(decoderView(st)))
  }.ensuring(_ => {
    val s = decoderView(st)
    val zero = List.fill(BigInt(st.f))(false)
    st.t == 0 && st.unknownMasks == 0 && st.unknownInputs == 0 &&
      s.f == BigInt(st.f) && s.itMinusOne == zero && s.mtMinusOne == zero
  })

  /** Commit the reconstructed input and mask only after the validity checks have passed.
    * The loss counters are left to the loss handling.
    * The export is temporary, until decodeStep calls it directly. */
  @cCode.`export`
  def advanceDecoder(st: DecoderState, input: BitArray): Unit = {
    StaticChecks.require(input.valid)
    require(input.size == st.f)
    requireWitness(advanceDecoder(witnessState(), bits(8)))
    ghostExpr(st.lemmaInvariant())
    copyBits(input, st.lastInput)
    copyBits(st.sentMask, st.mask)
    st.t = nextTime(st.t)
    ghostExpr(unfold(decoderView(st)))
  }.ensuring(_ => {
    val s = decoderView(st)
    input.toList == old(input).toList &&
      st.t == nextTime(old(st).t) && s.f == BigInt(st.f) &&
      s.itMinusOne == input.toList && s.mtMinusOne == old(st).sentMask.toList &&
      st.unknownMasks == old(st).unknownMasks && st.unknownInputs == old(st).unknownInputs
  })

  /** Decodes one output vector from the front of `packet`, writes I_t into `out` and returns the
    * number of bits consumed. A malformed vector returns [[Errors.ErrMalformed]] with unchanged state.
    * This prefix operation leaves the suffix unrestricted. Packet decoding must check padding
    * before committing the new state (green book 3.3.6).
    *
    * @param st decoder state at time step t, updated in place to the state at t+1
    * @param packet received bits, starting with o_t at bit 0
    * @param out output buffer receiving I_t, of `st.f` bits
    */
  @cCode.`export`
  def decodeStep(st: DecoderState, packet: BitArray, out: BitArray): Int = {
    StaticChecks.require(packet.valid && out.valid)
    require(out.size == st.f)
    requireWitness(decodeStep(witnessState(), bits(128), bits(8)))
    Errors.ErrMalformed
  }.ensuring(res => packet.valid && res <= packet.size)
}
