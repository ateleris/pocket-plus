package pocket.refinement1

import stainless.lang.{BigInt, ghost => ghostExpr}
import stainless.collection.{List, ListSpecs}
import stainless.lang.StaticChecks.require
import pocket.specification.{EncoderState, RunLengthEncDec}
import pocket.specification.BitVectors.min
import pocket.specification.EncDecUtils.{MAX_R, isAllZero}

/** Functional refinement of Encoder. Histories are newest first.
  * X_t reads at most seven previous changes. V_t only needs their zero flags
  * and those of the older changes, up to fifteen in total.
  */
case class R1EncoderState(t: BigInt, f: BigInt, itMinusOne: List[Boolean], btMinusOne: List[Boolean],
                         mtMinusOne: List[Boolean], dts: List[List[Boolean]], zeros: List[Boolean], pts: List[Boolean]) {
  require(0 <= t && t <= 16 && 1 <= f && f <= RunLengthEncDec.MAX_F &&
    itMinusOne.size == f && btMinusOne.size == f && mtMinusOne.size == f &&
    dts.size == min(t, MAX_R) && dts.forall(d => d.size == f) &&
    zeros.size == min(t, 15) && pts.size == min(t, 15))
}

object R1EncoderState {
  /** At t = 0 mtMinusOne is M_0. No later step reads the initial mask.
    * Saturating at 16 preserves every comparison with R_t and every history length.
    */
  def compact(s: EncoderState): R1EncoderState = {
    ghostExpr {
      s.lemmaInvariant()
      ListSpecs.contentSubsetPreservesForall(s.dts, s.dts.take(MAX_R), (d: List[Boolean]) => d.size == s.f)
    }
    R1EncoderState(min(s.t, 16), s.f, s.itMinusOne, s.btMinusOne, s.mtMinusOne,
      s.dts.take(MAX_R), s.dts.map(isAllZero), s.pts)
  }
}
