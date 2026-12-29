package pocket.refinement2

import datastructure.Utils.compareIntPreservedByToBigInt
import datastructure.arrays.BitArray
import pocket.PocketImperative.{Layout, lemmaWidth}
import pocket.PocketImperative.Witnesses.bits
import pocket.refinement1.R1DecoderState
import stainless.annotation.{ghost, inlineOnce, pure}
import stainless.lang.{BigInt, StaticChecks, requireWitness}
import stainless.lang.StaticChecks.Ensuring

/** Decoder state of one stream (green book 3.3.2). F is fixed at creation. */
case class R2DecoderState(
    f: Int,
    var t: Int,                        // saturating at Layout.TSaturation
    lastInput: BitArray,               // I_{t-1}
    mask: BitArray,                    // M_{t-1}
    var unknownMasks: Int,             // L^M_t, saturating at Layout.LossSaturation
    var unknownInputs: Int,            // L^I_t, saturating at Layout.LossSaturation
    xt: BitArray,                      // scratch: X_t
    sentMask: BitArray                 // scratch: reconstructed M_t, kept apart until the checks pass (green book 3.3.3.2)
) {
  StaticChecks.require(R2DecoderState.invariant(f, t, lastInput, mask, unknownMasks, unknownInputs, xt, sentMask))

  @ghost
  @inlineOnce
  def lemmaInvariant(): Unit = {}.ensuring(_ => R2DecoderState.invariant(f, t, lastInput, mask, unknownMasks, unknownInputs, xt, sentMask))
}

object R2DecoderState {
  @ghost
  def invariant(f: Int, t: Int, lastInput: BitArray, mask: BitArray, unknownMasks: Int, unknownInputs: Int, xt: BitArray, sentMask: BitArray): Boolean = {
    1 <= f && f <= Layout.MaxF &&
    0 <= t && t <= Layout.TSaturation &&
    lastInput.valid && lastInput.size == f &&
    mask.valid && mask.size == f &&
    0 <= unknownMasks && unknownMasks <= Layout.LossSaturation &&
    0 <= unknownInputs && unknownInputs <= Layout.LossSaturation &&
    xt.valid && xt.size == f &&
    sentMask.valid && sentMask.size == f
  }

  /** The R1 state that `st` stands for. It leaves out the clock, the loss counters and the scratch
    * buffers. */
  @ghost @pure
  def compact(st: R2DecoderState): R1DecoderState = {
    requireWitness(compact(witness()))
    st.lemmaInvariant()
    lemmaWidth(st.lastInput, st.f)
    lemmaWidth(st.mask, st.f)
    compareIntPreservedByToBigInt(st.f, 1)
    compareIntPreservedByToBigInt(st.f, Layout.MaxF)
    R1DecoderState(BigInt(st.f), st.lastInput.toList, st.mask.toList)
  }.ensuring(s => s.f == BigInt(st.f))

  /** A state that satisfies the invariant, for requireWitness. */
  def witness(): R2DecoderState =
    R2DecoderState(8, 0, bits(8), bits(8), 0, 0, bits(8), bits(8))
}
