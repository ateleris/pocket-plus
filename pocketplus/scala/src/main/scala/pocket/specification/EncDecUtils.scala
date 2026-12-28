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
  // Workaround: to be replaced by dv.forall(b => b == false) once we use a Stainless release with
  // https://github.com/epfl-lara/stainless/pull/2133. Until then, forall computes the size of the rest of the list at
  // each element when it runs, which is quadratic.
  def isAllZero(dv: List[Boolean]): Boolean = {
    dv match {
      case Nil() => true
      case Cons(b, tl) => b == false && isAllZero(tl)
    }
  }

  @ghost @inlineOnce @opaque
  def lemmaIsAllZeroIsForall(dv: List[Boolean]): Unit = {
    decreases(dv)
    dv match {
      case Nil() => ()
      case Cons(_, tl) => lemmaIsAllZeroIsForall(tl)
    }
  }.ensuring(_ => isAllZero(dv) == dv.forall(b => b == false))

  /** Whether a list of bits is a whole number of bytes. */
  def isByteAligned(l: List[Boolean]): Boolean = l.size % 8 == 0

  /** The number of bits, from 0 to 7, that bring a list of the given size to a whole number of bytes. */
  def paddingSize(size: BigInt): BigInt = {
    require(size >= 0)
    (8 - size % 8) % 8
  }.ensuring(res => 0 <= res && res < 8 && (size + res) % 8 == 0)

  /** The output vector as the transport layer carries it: followed by zeros up to the next byte boundary. */
  def padToByte(ot: List[Boolean]): List[Boolean] = {
    ghostExpr(lemmaFillFalseIsAllZero(paddingSize(ot.size)))
    ot ++ List.fill(paddingSize(ot.size))(false)
  }.ensuring(res => isByteAligned(res) && res.size == ot.size + paddingSize(ot.size))

  @ghost @inlineOnce @opaque
  def lemmaFillFalseIsAllZero(n: BigInt): Unit = {
    require(n >= 0)
    decreases(n)
    if n > 0 then lemmaFillFalseIsAllZero(n - 1)
  }.ensuring(_ => isAllZero(List.fill(n)(false)))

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
