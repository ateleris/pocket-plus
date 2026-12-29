package pocket.refinement2

import datastructure.Utils.compareIntPreservedByToBigInt
import datastructure.arrays.BitArray
import pocket.PocketImperative.{Layout, lemmaWidth}
import pocket.PocketImperative.Witnesses.bits
import pocket.refinement1.R1EncoderState
import stainless.annotation.{ghost, inlineOnce, pure}
import stainless.lang.{BigInt, StaticChecks, requireWitness}
import stainless.lang.StaticChecks.Ensuring
import stainless.math.Unsigned.{UShort, toUShort}

/** Encoder state of one stream, sized by the caller for a fixed f. It follows green book table 5-1,
  * except that `changeHistoryZero` replaces the counter of zero change vectors before D_{t-7}.
  * R_t is not stored: it is an input of every step, as in the functional specification. */
case class R2EncoderState(
    f: Int,
    var t: Int,                        // saturating at Layout.TSaturation
    lastInput: BitArray,               // I_{t-1}
    mask: BitArray,                    // M_{t-1}
    build: BitArray,                   // B_{t-1}
    changeHistory: BitArray,           // D_{t-1} .. D_{t-7}: ring buffer of HistoryVectors slots of Layout.bitsPerSlot(f) bits, newest at historyHead
    var historyHead: Int,
    var changeHistoryZero: UShort,     // newest 15 isAllZero(D) flags, newest in bit 0
    var newMaskHistory: UShort,        // newest 15 p flags, newest in bit 0
    xt: BitArray,                      // scratch: D_t, then X_t and finally D_t at commit
    yt: BitArray                       // scratch: M_t and its differences for q_t
) {
  StaticChecks.require(R2EncoderState.invariant(f, t, lastInput, mask, build, changeHistory, historyHead, xt, yt))

  @ghost
  @inlineOnce
  def lemmaInvariant(): Unit = {}.ensuring(_ => R2EncoderState.invariant(f, t, lastInput, mask, build, changeHistory, historyHead, xt, yt))
}

object R2EncoderState {
  @ghost
  def invariant(f: Int, t: Int, lastInput: BitArray, mask: BitArray, build: BitArray, changeHistory: BitArray, historyHead: Int, xt: BitArray, yt: BitArray): Boolean = {
    1 <= f && f <= Layout.MaxF &&
    0 <= t && t <= Layout.TSaturation &&
    lastInput.valid && lastInput.size == f &&
    mask.valid && mask.size == f &&
    build.valid && build.size == f &&
    changeHistory.valid && changeHistory.size == Layout.HistoryVectors * Layout.bitsPerSlot(f) &&
    0 <= historyHead && historyHead < Layout.HistoryVectors &&
    xt.valid && xt.size == f &&
    yt.valid && yt.size == f
  }

  /** The R1 state that `st` stands for: the live bits of the vectors and the live entries of the
    * histories. It leaves out the scratch buffers. */
  @ghost @pure
  def compact(st: R2EncoderState): R1EncoderState = {
    requireWitness(compact(witness()))
    st.lemmaInvariant()
    lemmaWidth(st.lastInput, st.f)
    lemmaWidth(st.mask, st.f)
    compareIntPreservedByToBigInt(st.f, 1)
    compareIntPreservedByToBigInt(st.f, Layout.MaxF)
    lemmaWidth(st.build, st.f)
    compareIntPreservedByToBigInt(st.t, 0)
    compareIntPreservedByToBigInt(st.t, Layout.TSaturation)
    val n = Clock.historySize(st.t, 15)
    R1EncoderState(BigInt(st.t), BigInt(st.f), st.lastInput.toList, st.build.toList, st.mask.toList,
      ChangeHistory.view(st.changeHistory, st.historyHead, st.f, Clock.historySize(st.t, Layout.HistoryVectors)),
      FlagHistory.view(st.changeHistoryZero, n), FlagHistory.view(st.newMaskHistory, n))
  }.ensuring(s => s.t == BigInt(st.t) && s.f == BigInt(st.f))

  /** A state that satisfies the invariant, for requireWitness. */
  def witness(): R2EncoderState =
    R2EncoderState(8, 0, bits(8), bits(8), bits(8), bits(Layout.HistoryVectors * BitArray.WordBits), 0, 0.toUShort, 0.toUShort, bits(8), bits(8))
}
