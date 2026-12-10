package pocket.specification

import stainless.lang.{ghost => ghostExpr, Option, None, Some, *}
import stainless.annotation.*
import stainless.collection.*
import stainless.lang.StaticChecks.*
import BitVectors.*
import DecoderState.decoderView

/** What the encoder and the decoder share: helpers, and when their states are in sync. */
object EncDecUtils {

  /** Whether a D_t vector represents "no change" (all bits zero). Named (rather than an inline
    * lambda) so every `takeWhile(isAllZero)` call site refers to the exact same function value for easier 
    * verification. */
  def isAllZero(dv: List[Boolean]): Boolean = dv.forall(b => b == false)

  /** Named for the same reason as isAllZero: counts the set new-mask flags in ptSetMoreThanOnceInHistory. */
  def isTrue(b: Boolean): Boolean = b

  /** Maximum robustness level R_t (bluebook 3.3.2). */
  val MAX_R: BigInt = 7

  /**
    * The decoder is synchronized with the encoder when it holds the encoder's decoder view.
    * At t = 0 only t and f must match: f_0 = r_0 = 1 (section 3.3.2), so the first output vector
    * carries both the full mask and the uncompressed input.
    */
  def inSync(params: EncoderState, st: DecoderState): Boolean = {
    params.t == st.t && params.f == st.f && (params.t == 0 || decoderView(params) == st)
  }
}
