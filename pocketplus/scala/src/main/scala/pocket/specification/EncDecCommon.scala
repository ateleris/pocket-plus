package pocket.specification

import stainless.lang.{ghost => ghostExpr, Option, None, Some, *}
import stainless.annotation.*
import stainless.collection.*
import stainless.lang.StaticChecks.*
import Utils.*

object PocketExecSpec {

  /** Whether a D_t vector represents "no change" (all bits zero). Named (rather than an inline
    * lambda) so every `takeWhile(isAllZero)` call site refers to the exact same function value for easier 
    * verification. */
  def isAllZero(dv: List[Boolean]): Boolean = dv.forall(b => b == false)

  /** Maximum robustness level R_t (bluebook 3.3.2). */
  val MAX_R: BigInt = 7

  def paramsInvariant(t: BigInt, f: BigInt, m0: List[Boolean], pts: List[Boolean], itMinusOne: List[Boolean], btMinusOne: List[Boolean], mtMinusOne: List[Boolean], dts: List[List[Boolean]]): Boolean = {
      (t >= 0)
      && (1 <= f && f <= RunLengthEncDec.MAX_F)
      && (m0.size == f)
      && (pts.size == min(t, 15)) // pts is the history of the previous new-mask flags p_{t-1}, p_{t-2}, ..., newest first (the current p_t is an input of the step): V_t <= 15, so the last min(t,15) are enough for eq. 20 for any R_t.
      && (itMinusOne.size == f)
      && (btMinusOne.size == f && (if t == 0 then btMinusOne == build0(f) else true))
      && (mtMinusOne.size == f && (if t == 0 then mtMinusOne == m0 else true))
      && (dts.forall(dv => dv.size == f) && dts.size == min(t, 15)) // last min(t,15) D_t's, newest first: enough history to compute both X_t (first R_t of them) and C_t (5.3.2.2, eq. 14) for any R_t

    }
  /**
    * Compression parameters as defined in the blue book (Section 3.3.2, page 3-4).
    * 
    * Note from the bluebook:
    *  The values of user-specified parameters Mo, Rt, ft, Pt, and it need not be known
    *  in advance, or communicated via means external to the compressor, for successful decompression.
    *
    * @param t current time step, starting from 0
    * @param f size of the vectors, in bits
    * @param m0 initial mask, a bit sequence of length f
    * @param pts history of the previous "new mask" flags p_{t-1}, p_{t-2}, ... (the last min(t, 15) of them), needed to compute c_t in the encoding step (eq 20 in bluebook section 5.3.3.1). Head is p_{t-1}; the current p_t is an input of the step.
    *           The unpredictable bits in the mask cannot be classified as predictable unless this flag is set by the user to true (bluebook section 2.1)
    * @param itMinusOne input vector at time step t-1
    * @param btMinusOne build vector at time step t-1
    * @param mtMinusOne mask vector at time step t-1
    * @param dts last min(t, 15) D_t's (used to compute X_t and C_t during encoding). The head is them most recent element, and at most D_{t-1}. This is NOT a parameter but some state.
    */
  case class CompressionState(t: BigInt, f: BigInt, m0: List[Boolean], pts: List[Boolean], itMinusOne: List[Boolean], btMinusOne: List[Boolean], mtMinusOne: List[Boolean], dts: List[List[Boolean]]) {
    require(paramsInvariant(t, f, m0, pts, itMinusOne, btMinusOne, mtMinusOne, dts))

    /** Whether the new-mask flag was set to one more than once over the current step (flag `pt`) and the
      * previous historyLength - 1 steps (bluebook eq. 20). If the window is longer than elapsed time, pts must
      * hold the whole history (pts.size == t). */
    def ptSetMoreThanOnceInHistory(pt: Boolean, historyLength: BigInt): Boolean = {
      require(historyLength >= 1 && (historyLength <= pts.size + 1 || pts.size == t))
      Cons(pt, pts).take(historyLength).count(b => b == true) > 1
    }

    @ghost
    @inlineOnce
    def lemmaInvariant(): Unit = {}.ensuring(_ => paramsInvariant(t, f, m0, pts, itMinusOne, btMinusOne, mtMinusOne, dts))
  }

  /**
  * Decompressor state at time step t. Unlike CompressionState it carries no user-specified
  * parameter (M_0, R_t, p_t, f_t, r_t): the blue book guarantees they are all recoverable from the
  * output vectors (section 3.1 and note of 3.3.2). Given F, the decompressor only needs the last
  * reconstructed vector and a mask synchronized with the compressor's (section 2.1, a and b).
  *
  * @param t current time step, starting from 0
  * @param f size of the vectors, in bits
  * @param itMinusOne last reconstructed input vector, I_{t-1}
  * @param mtMinusOne mask vector at time step t-1, M_{t-1}
  */
  case class DecompressionState(t: BigInt, f: BigInt, itMinusOne: List[Boolean], mtMinusOne: List[Boolean]) {
    require(t >= 0 && 1 <= f && f <= RunLengthEncDec.MAX_F && itMinusOne.size == f && mtMinusOne.size == f)
  }

  /**
    * Initial Build (B_0) vector, as defined in bluebook section 4.1 page 4-1.
    * 
    * f is the length of the vector, which is the length of compressed vectors.
    *
    * @param f
    */
  def build0(f: BigInt): List[Boolean] = {
    require(1 <= f && f <= RunLengthEncDec.MAX_F)
    List.fill(f)(false)
  }


  /**
    * The part of the compressor's state that the decompressor can track from the output vectors alone.
    * The remaining fields cannot be recovered: p_t and B_{t-1} never reach the output (different
    * histories can yield identical output vectors), and f_{t+1}, r_{t+1} are only known once o_{t+1}
    * arrives.
    */
  def decoderView(params: CompressionState): DecompressionState = {
    ghostExpr(params.lemmaInvariant())
    DecompressionState(params.t, params.f, params.itMinusOne, params.mtMinusOne)
  }

  /**
    * The decompressor is synchronized with the compressor when it holds the compressor's decoder view.
    * At t = 0 only t and f must match: f_0 = r_0 = 1 (section 3.3.2), so the first output vector
    * carries both the full mask and the uncompressed input.
    */
  def inSync(params: CompressionState, st: DecompressionState): Boolean = {
    params.t == st.t && params.f == st.f && (params.t == 0 || decoderView(params) == st)
  }
}
