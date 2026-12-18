package pocket.specification

import stainless.lang.{ghost => ghostExpr, Option, None, Some, *}
import stainless.annotation.*
import stainless.collection.*
import stainless.lang.StaticChecks.*
import BitVectors.*

/**
  * Decoder: inverts Encoder.step using only the output vectors (bluebook section 2.1).
  */
object Decoder {
  import EncDecUtils.isAllZero
  /**
    * Mirror of Encoder.step: consumes one output vector o_t of the given length, and returns
    * the reconstructed input vector I_t, the state for step t+1. If the vector o_t is not a well formed packet
    * for the given state, returns None and leaves the state unchanged.
    * IMPORTANT: /!\ This function assumes that the received o_t is the whole packet to decode.
    */
  def step(st: DecoderState, ot: List[Boolean]): (Option[List[Boolean]], DecoderState) = {
    decodeOutputVector(st, ot) match {
      case Some((it, mt)) => (Some(it), DecoderState(st.t + 1, st.f, it, mt))
      case None() => (None(), st)
    }: (Option[List[Boolean]], DecoderState)
  }.ensuring(res => res match {
    case (Some(it), nextSt) => nextSt.t == st.t + 1 && nextSt.f == st.f && nextSt.itMinusOne == it && it.size == st.f
    case (None(), nextSt) => nextSt == st
  })

  /**
    * Counterpart of Encoder.encodeTrace: decodes the packets one after the other with Decoder.step, threading
    * the decoder state. Returns one result per packet, in order: Some(I_t) if the packet decoded, None if
    * it is not well formed. A malformed packet leaves the state unchanged (as in Decoder.step) and decoding goes
    * on with the next packet, so the packets that decode successfully are still returned.
    *
    * @param startState decoder state before the first packet
    * @param packets output vectors o_t, o_{t+1}, ..., each one a whole packet
    */
  def decodeTrace(startState: DecoderState, packets: List[List[Boolean]]): (List[Option[List[Boolean]]], DecoderState) = {
    decreases(packets)
    packets match {
      case Nil() => (List[Option[List[Boolean]]](), startState)
      case Cons(ot, tail) =>
        val (decoded, nextState) = step(startState, ot)
        val (restDecoded, finalState) = decodeTrace(nextState, tail)
        (Cons(decoded, restDecoded), finalState)
    }
  }.ensuring(res => res._1.size == packets.size && res._2.f == startState.f)

  /**
    * Mirror of Encoder.outputVector: parses o_t = h_t || q_t || u_t (bluebook section 5.3.3) and
    * returns the reconstructed input vector I_t along with the mask M_t, or None if o_t is not a well
    * formed packet for the given state (truncated field, invalid encoding, wrong COUNT(F) or trailing bits).
    *
    * M_t is read from q_t when f_t = 1. Otherwise it is recovered from h_t (bluebook section 2.1):
    * outside X_t, D_t = 0 so M_t = M_{t-1}; at the positions of X_t, M_t = M_{t-1} XOR X_t if V_t = 0
    * (then X_t = D_t), M_t is all ones if e_t = 0 (Y_t = 0), and M_t = NOT k_t if e_t = 1 (k_t = Y_t).
    *
    * @param st
    * @param ot
    * @return (it, mt)
    */
  def decodeOutputVector(st: DecoderState, ot: List[Boolean]): Option[(List[Boolean], List[Boolean])] = {
    decodeFields(st.f, st.itMinusOne, st.mtMinusOne, ot)
  }

  /** The exact packet parser depends only on the previous input, mask and vector width. */
  def decodeFields(f: BigInt, itMinusOne: List[Boolean], mtMinusOne: List[Boolean],
                   ot: List[Boolean]): Option[(List[Boolean], List[Boolean])] = {
    require(1 <= f && f <= RunLengthEncDec.MAX_F && itMinusOne.size == f && mtMinusOne.size == f)
    // ht decoding
    val xtSize = RunLengthEncDec.runLengthEncodingSize(ot, f)
    if xtSize == -1 then None()
    else {
      val (xtEncoded, afterXt) = ot.splitAtIndex(xtSize)
      val xt: List[Boolean] = RunLengthEncDec.runLengthDecode(xtEncoded, f)
      if afterXt.size < 4 then None()
      else {
        val (vtBits, afterVt) = afterXt.splitAtIndex(4)
        val vt: BigInt = RunLengthEncDec.decodeNBits(vtBits)
        val etSize: BigInt = if vt == 0 || isAllZero(xt) then 0 else 1
        if afterVt.size < etSize then None()
        else {
          val (et, afterEt) = afterVt.splitAtIndex(etSize)
          val ktSize: BigInt = if et == List(true) then hammingWeight(xt) else 0
          if afterEt.size < ktSize then None()
          else {
            val (kt, afterKt) = afterEt.splitAtIndex(ktSize)
            val ctSize: BigInt = if kt.isEmpty then 0 else 1
            if afterKt.size < ctSize + 1 then None()
            else {
              val (ct, afterCt) = afterKt.splitAtIndex(ctSize)
              val dt: Boolean = afterCt.head
              val afterHt = afterCt.tail

              // mask recovered from ht, used when ft = 0
              val mtFromHt: List[Boolean] =
                if vt == 0 || isAllZero(xt) then
                  xor(mtMinusOne, xt.reverse)
                else {
                  val yt: List[Boolean] = if et == List(true) then kt else List.fill(hammingWeight(xt))(false)
                  // Y_t = BE(NOT(M_t).reverse, X_t) (see Encoder.outputVector), so insert it back into NOT(M_{t-1}).reverse
                  not(RunLengthEncDec.bitInsertionFunction(not(mtMinusOne).reverse, xt, yt)).reverse
                }

              // qt decoding: (ft, mt, rest of the packet)
              val qtDecoded: Option[(Boolean, List[Boolean], List[Boolean])] =
                if dt then
                  Some((false, mtFromHt, afterHt))
                else if afterHt.isEmpty then
                  None()
                else if afterHt.head == false then
                  Some((false, mtFromHt, afterHt.tail))
                else {
                  val mtDiffSize = RunLengthEncDec.runLengthEncodingSize(afterHt.tail, f)
                  if mtDiffSize == -1 then None()
                  else {
                    val (mtDiffEncoded, afterQt) = afterHt.tail.splitAtIndex(mtDiffSize)
                    Some((true, maskFromDiff(RunLengthEncDec.runLengthDecode(mtDiffEncoded, f).reverse), afterQt))
                  }
                }

              // ut decoding
              qtDecoded match {
                case None() => None()
                case Some((ft, mt, afterQt)) =>
                  if !dt && afterQt.isEmpty then None()
                  else {
                    val rt: Boolean = !dt && afterQt.head
                    val ut: List[Boolean] = if dt then afterQt else afterQt.tail
                    if rt then {
                      if ut.isEmpty then None()
                      else {
                        val (count, it) = RunLengthEncDec.countDecodePrefix(ut)
                        if count == f && it.size == f then Some((it, mt)) else None()
                      }
                    } else {
                      val selector: List[Boolean] = if (dt || ft) && ct == List(true) then or(xt.reverse, mt) else mt
                      if ut.size == hammingWeight(selector) then
                        Some((RunLengthEncDec.bitInsertionFunction(itMinusOne, selector, ut), mt))
                      else
                        None()
                    }
                  }
              }
            }
          }
        }
      }
    }
  }
}
