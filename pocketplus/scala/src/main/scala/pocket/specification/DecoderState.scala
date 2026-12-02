package pocket.specification

import stainless.lang.{ghost => ghostExpr, Option, None, Some, *}
import stainless.annotation.*
import stainless.collection.*
import stainless.lang.StaticChecks.*
import Utils.*

/**
  * Decoder state at time step t. Unlike [[EncoderState]] it carries no user-specified
  * parameter (M_0, R_t, p_t, f_t, r_t): the blue book guarantees they are all recoverable from the
  * output vectors (section 3.1 and note of 3.3.2). Given F, the decoder only needs the last
  * reconstructed vector and a mask synchronized with the encoder's (section 2.1, a and b).
  *
  * @param t current time step, starting from 0
  * @param f size of the vectors, in bits
  * @param itMinusOne last reconstructed input vector, I_{t-1}
  * @param mtMinusOne mask vector at time step t-1, M_{t-1}
  */
case class DecoderState(t: BigInt, f: BigInt, itMinusOne: List[Boolean], mtMinusOne: List[Boolean]) {
  require(t >= 0 && 1 <= f && f <= RunLengthEncDec.MAX_F && itMinusOne.size == f && mtMinusOne.size == f)
}
