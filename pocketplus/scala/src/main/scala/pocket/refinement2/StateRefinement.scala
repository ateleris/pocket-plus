package pocket.refinement2

import datastructure.Utils.{additionIntPreservedByToBigInt, compareIntPreservedByToBigInt}
import pocket.PocketImperative.{Layout, lemmaWidth}
import pocket.refinement2.R2Decoder.DecoderState
import pocket.refinement2.R2Encoder.EncoderState
import pocket.refinement1.{R1DecoderState, R1EncoderState}
import pocket.specification.BitVectors.min
import stainless.annotation.{ghost, inlineOnce, opaque, pure}
import stainless.lang.{BigInt, ghost => ghostExpr, requireWitness}
import stainless.lang.StaticChecks.Ensuring

/** R1 reads only the live bits of a vector and the live entries of a history.
  * Scratch buffers and the decoder's loss counters are outside this projection.
  */
object StateRefinement {
  @pure
  def historySize(t: Int, bound: Int): Int = {
    require(0 <= t && t <= Layout.TSaturation && 0 <= bound && bound <= 15)
    ghostExpr(compareIntPreservedByToBigInt(t, bound))
    if t < bound then t else bound
  }.ensuring(n => 0 <= n && n <= bound && BigInt(n) == min(BigInt(t), BigInt(bound)))

  @pure
  def nextTime(t: Int): Int = {
    require(0 <= t && t <= Layout.TSaturation)
    ghostExpr {
      compareIntPreservedByToBigInt(t, Layout.TSaturation)
      compareIntPreservedByToBigInt(t, 0)
      additionIntPreservedByToBigInt(t, 1)
    }
    if t < Layout.TSaturation then t + 1 else t
  }.ensuring(u => 1 <= u && u <= Layout.TSaturation && BigInt(u) == min(BigInt(t) + 1, 16))

  @ghost @opaque @inlineOnce
  def lemmaHistorySizeAfterStep(t: Int, bound: Int): Unit = {
    require(0 <= t && t <= Layout.TSaturation && 1 <= bound && bound <= 15)
    val n = historySize(t, bound)
    if t < bound then assert(n == t)
  }.ensuring(_ => {
    val n = historySize(t, bound)
    historySize(nextTime(t), bound) == (if n < bound then n + 1 else bound)
  })

  @ghost @pure
  def encoderView(st: EncoderState): R1EncoderState = {
    requireWitness(encoderView(R2Encoder.witnessState()))
    st.lemmaInvariant()
    lemmaWidth(st.lastInput, st.f)
    lemmaWidth(st.mask, st.f)
    compareIntPreservedByToBigInt(st.f, 1)
    compareIntPreservedByToBigInt(st.f, Layout.MaxF)
    lemmaWidth(st.build, st.f)
    compareIntPreservedByToBigInt(st.t, 0)
    compareIntPreservedByToBigInt(st.t, Layout.TSaturation)
    val n = historySize(st.t, 15)
    R1EncoderState(BigInt(st.t), BigInt(st.f), st.lastInput.toList, st.build.toList, st.mask.toList,
      ChangeHistory.view(st.changeHistory, st.historyHead, st.f, historySize(st.t, Layout.HistoryVectors)),
      FlagHistory.view(st.changeHistoryZero, n), FlagHistory.view(st.newMaskHistory, n))
  }.ensuring(s => s.t == BigInt(st.t) && s.f == BigInt(st.f))

  @ghost @pure
  def decoderView(st: DecoderState): R1DecoderState = {
    requireWitness(decoderView(R2Decoder.witnessState()))
    st.lemmaInvariant()
    lemmaWidth(st.lastInput, st.f)
    lemmaWidth(st.mask, st.f)
    compareIntPreservedByToBigInt(st.f, 1)
    compareIntPreservedByToBigInt(st.f, Layout.MaxF)
    R1DecoderState(BigInt(st.f), st.lastInput.toList, st.mask.toList)
  }.ensuring(s => s.f == BigInt(st.f))
}
