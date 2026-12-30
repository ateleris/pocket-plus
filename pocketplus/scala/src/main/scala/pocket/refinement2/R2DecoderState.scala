package pocket.refinement2

import datastructure.Utils.compareIntPreservedByToBigInt
import datastructure.arrays.BitArray
import pocket.PocketImperative.{Layout, lemmaWidth}
import pocket.PocketImperative.Witnesses.bits
import pocket.refinement1.{R1DecoderState, R1DecoderStateWithLoss}
import stainless.annotation.{ghost, inlineOnce, pure}
import stainless.lang.{BigInt, StaticChecks, requireWitness}
import stainless.lang.StaticChecks.Ensuring

/** Decoder state of one stream (green book 3.3.2). F is fixed at creation. */
case class R2DecoderState(
    f: Int,
    var t: Int,                        // saturating at Layout.TSaturation
    lastInput: BitArray,               // I_{t-1}
    mask: BitArray,                    // M_{t-1}
    var missed: Int,                   // vectors since the last one after which the state was right, saturating at Layout.LossSaturation
    xt: BitArray,                      // scratch: X_t
    sentMask: BitArray,                // scratch: reconstructed M_t, kept apart until the checks pass (green book 3.3.3.2)
    header: PacketHeader               // scratch: what the rule on missed vectors reads of the packet
) {
  StaticChecks.require(R2DecoderState.invariant(f, t, lastInput, mask, missed, xt, sentMask))

  @ghost
  @inlineOnce
  def lemmaInvariant(): Unit = {}.ensuring(_ => R2DecoderState.invariant(f, t, lastInput, mask, missed, xt, sentMask))
}

object R2DecoderState {
  @ghost
  def invariant(f: Int, t: Int, lastInput: BitArray, mask: BitArray, missed: Int, xt: BitArray, sentMask: BitArray): Boolean = {
    1 <= f && f <= Layout.MaxF &&
    0 <= t && t <= Layout.TSaturation &&
    lastInput.valid && lastInput.size == f &&
    mask.valid && mask.size == f &&
    0 <= missed && missed <= Layout.LossSaturation &&
    xt.valid && xt.size == f &&
    sentMask.valid && sentMask.size == f
  }

  /** The R1 state that `st` stands for. It leaves out the clock and the scratch space. */
  @ghost @pure
  def r1View(st: R2DecoderState): R1DecoderStateWithLoss = {
    requireWitness(r1View(witness()))
    st.lemmaInvariant()
    lemmaWidth(st.lastInput, st.f)
    lemmaWidth(st.mask, st.f)
    compareIntPreservedByToBigInt(st.missed, 0)
    compareIntPreservedByToBigInt(st.missed, Layout.LossSaturation)
    R1DecoderStateWithLoss(R1DecoderState(BigInt(st.f), st.lastInput.toList, st.mask.toList), BigInt(st.missed))
  }.ensuring(s => s.st.f == BigInt(st.f) && s.missed == BigInt(st.missed))

  /** A state that satisfies the invariant, for requireWitness. */
  def witness(): R2DecoderState =
    R2DecoderState(8, 0, bits(8), bits(8), 0, bits(8), bits(8), PacketHeader(0, false, false, true, true))
}
