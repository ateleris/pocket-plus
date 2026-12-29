package pocket.refinement2

import datastructure.Utils.{additionIntPreservedByToBigInt, compareIntPreservedByToBigInt}
import pocket.PocketImperative.Layout
import pocket.specification.BitVectors.min
import stainless.annotation.{ghost, inlineOnce, opaque, pure}
import stainless.lang.{BigInt, ghost => ghostExpr}
import stainless.lang.StaticChecks.Ensuring

/** The saturating clock of both states, and the number of live entries that it gives to a history. */
object Clock {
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
}
