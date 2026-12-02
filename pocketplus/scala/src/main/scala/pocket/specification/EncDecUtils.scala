package pocket.specification

import stainless.lang.{ghost => ghostExpr, Option, None, Some, *}
import stainless.annotation.*
import stainless.collection.*
import stainless.lang.StaticChecks.*
import Utils.*

/** What the encoder and the decoder share: helpers, and how their states relate. */
object EncDecUtils {

  /** Whether a D_t vector represents "no change" (all bits zero). Named (rather than an inline
    * lambda) so every `takeWhile(isAllZero)` call site refers to the exact same function value for easier 
    * verification. */
  def isAllZero(dv: List[Boolean]): Boolean = dv.forall(b => b == false)

  /** Maximum robustness level R_t (bluebook 3.3.2). */
  val MAX_R: BigInt = 7

  /**
    * The part of the encoder's state that the decoder can track from the output vectors alone.
    * The remaining fields cannot be recovered: p_t and B_{t-1} never reach the output (different
    * histories can yield identical output vectors), and f_{t+1}, r_{t+1} are only known once o_{t+1}
    * arrives.
    */
  def decoderView(params: EncoderState): DecoderState = {
    ghostExpr(params.lemmaInvariant())
    DecoderState(params.t, params.f, params.itMinusOne, params.mtMinusOne)
  }

  /**
    * The decoder is synchronized with the encoder when it holds the encoder's decoder view.
    * At t = 0 only t and f must match: f_0 = r_0 = 1 (section 3.3.2), so the first output vector
    * carries both the full mask and the uncompressed input.
    */
  def inSync(params: EncoderState, st: DecoderState): Boolean = {
    params.t == st.t && params.f == st.f && (params.t == 0 || decoderView(params) == st)
  }
}
