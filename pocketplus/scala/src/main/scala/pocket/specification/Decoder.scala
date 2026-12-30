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
  import EncDecUtils.{isAllZero, isByteAligned, paddingSize, padToByte}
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

  // ------------------------------------- DECODING A STREAM WITH LOST PACKETS -------------------------------------

  /** The most that `missed` counts: V_t is at most 15, so 16 missed vectors are never covered. */
  val NOT_SYNCHRONISED: BigInt = 16

  /**
    * The state of a decoder in a stream where output vectors can be lost or rejected.
    *
    * @param st the state after the last accepted output vector, with t advanced by the vectors missed since, so
    *           that t stays the time step of the encoder
    * @param missed number of output vectors since the last one after which `st` was right, mask included: 0
    *               when the previous vector was such a vector, NOT_SYNCHRONISED when there was none
    */
  case class DecoderStateWithLoss(st: DecoderState, missed: BigInt) {
    require(0 <= missed && missed <= NOT_SYNCHRONISED)
  }

  /**
    * Decoder.step in a stream where output vectors can be lost: a lost vector is passed as None. A received
    * vector is decoded with decodeVector from the state of the last accepted vector, and the result is kept when
    * it is guaranteed:
    *  - r_t = 1: I_t is in the vector in full, whatever the state;
    *  - r_t = 0: the vectors missed are at most V_t, the effective robustness level that the vector announces
    *    (bluebook section 2.1).
    * A vector whose full mask is inconsistent with its h_t is rejected (CCSDS 124.0-Y-1, section 3.3: "If a full
    * mask is received and its contents can be determined to be inconsistent with those signaled in vector h of
    * the input given the decoder's synchronization status, the packet must also be flagged as invalid"). The
    * rule is the one of pocketrust, see the comment in the body.
    * Otherwise the vector is rejected. A lost vector and a rejected vector count as missed: they advance t and
    * keep I_{t-1} and M_{t-1} of the last accepted vector.
    *
    * After an accepted vector the state is right, mask included, except for a vector with r_t = 1 that came after
    * more than V_t missed vectors without the mask (f_t = 0, and X_t not all ones with V_t > 0): it is accepted
    * and still counts as missed for the next ones (green book 3.3.4.2 d)).
    *
    * The robustness theorems (RobustnessProof) are stated on this function.
    *
    * @param yellowBookTrailingBits the rule on the bits that follow the output vector, see decodeVector
    * @return (I_t if the vector is accepted, state for the next vector)
    */
  def stepWithLoss(s: DecoderStateWithLoss, otOpt: Option[List[Boolean]], yellowBookTrailingBits: Boolean): (Option[List[Boolean]], DecoderStateWithLoss) = {
    val st = s.st
    val missedState = DecoderStateWithLoss(
      DecoderState(st.t + 1, st.f, st.itMinusOne, st.mtMinusOne),
      if s.missed < NOT_SYNCHRONISED then s.missed + 1 else NOT_SYNCHRONISED)
    otOpt match {
      case None() => (None[List[Boolean]](), missedState)
      case Some(ot) =>
        (decodeVector(st, ot, yellowBookTrailingBits), readHeader(st.f, st.mtMinusOne, ot)) match {
          case (Some((it, nextSt)), Some(header)) =>
            val withinRobustness: Boolean = s.missed <= header.vt
            // A full mask (f_t = 1) is checked against the mask that h_t gives from the state.
            //  - r_t = 0, or the state is within the robustness of the vector: the two masks must be equal.
            //  - Otherwise the mask of the state is not reliable, but at the positions of X_t, when V_t > 0, h_t
            //    gives the value of the mask whatever the state: the two masks must be equal there.
            val mt: List[Boolean] = nextSt.mtMinusOne
            val maskIsInconsistent: Boolean =
              header.ft && header.maskFromHt != mt && (
                !header.rt || withinRobustness ||
                (header.vt > 0 && differWhereSelectIsOne(header.maskFromHt, mt, header.changed)))
            if !maskIsInconsistent && (header.rt || withinRobustness) then {
              val maskIsRight: Boolean =
                !header.rt || header.ft || withinRobustness || (header.vt > 0 && header.xtOnes == st.f)
              (Some[List[Boolean]](it), DecoderStateWithLoss(nextSt, if maskIsRight then BigInt(0) else missedState.missed))
            } else (None[List[Boolean]](), missedState)
          case _ => (None[List[Boolean]](), missedState)
        }
    }
  }.ensuring(res => res._2.st.f == s.st.f && (otOpt.isEmpty ==> res._1.isEmpty))

  /**
    * Counterpart of decodeTrace for a stream with losses: decodes the vectors one after the other with
    * stepWithLoss, threading the decoder state. A lost vector is None, and gives None.
    *
    * @param startState decoder state before the first vector
    * @param packets output vectors o_t, o_{t+1}, ..., or None if lost
    */
  def decodeTraceWithLoss(startState: DecoderStateWithLoss, packets: List[Option[List[Boolean]]], yellowBookTrailingBits: Boolean): (List[Option[List[Boolean]]], DecoderStateWithLoss) = {
    decreases(packets)
    packets match {
      case Nil() => (List[Option[List[Boolean]]](), startState)
      case Cons(ot, tail) =>
        val (decoded, nextState) = stepWithLoss(startState, ot, yellowBookTrailingBits)
        val (restDecoded, finalState) = decodeTraceWithLoss(nextState, tail, yellowBookTrailingBits)
        (Cons(decoded, restDecoded), finalState)
    }
  }.ensuring(res => res._1.size == packets.size && res._2.st.f == startState.st.f)

  /**
    * Decodes one output vector from a state with Decoder.decodePacket or Decoder.decodePrefix, under one of two
    * rules on the bits that follow the output vector o_t.
    *
    * Strict rule (yellowBookTrailingBits = false): Decoder.decodePacket. `bits` must be whole bytes, and o_t must
    * be followed by its padding only: 0 to 7 bits, all zero. This is how a compressed packet is padded
    * (CCSDS 124.0-Y-1, draft yellow book, March 2022, section 3.2: "At most 7 padding bits are added per
    * compressed packet, all of which are defined to be zero").
    *
    * Yellow book rule (yellowBookTrailingBits = true): Decoder.decodePrefix, and the bits after o_t are ignored,
    * whatever their number and value. The decoder test vectors of the yellow book need it (CCSDS 124.0-Y-1,
    * section 3.3, test case 2):
    *  - "If the Received Packet Length field is larger than the number of bits needed for decompressing a packet,
    *    the remainder of the Compressed Packet Bitstream is to be ignored and decoding should resume normally at
    *    the next byte."
    *  - of the padding that completes the last byte of a received packet: "The value of these padding bits must
    *    be ignored."
    * These are considerations made "in addition to the normative specification" to produce the test vectors, not
    * rules of the blue book. With this rule a corrupted packet that happens to decode as a shorter output vector
    * is accepted, so it should be turned on to run these test vectors only.
    *
    * @return (I_t, state for the next step), or None if the vector does not decode under the chosen rule
    */
  def decodeVector(st: DecoderState, bits: List[Boolean], yellowBookTrailingBits: Boolean): Option[(List[Boolean], DecoderState)] = {
    if yellowBookTrailingBits then
      decodePrefix(st, bits) match {
        case Some((it, next, _)) => Some((it, next))
        case None() => None()
      }
    else if EncDecUtils.isByteAligned(bits) then
      decodePacket(st, bits) match {
        case Some((it, next, _)) => Some((it, next))
        case None() => None()
      }
    else None()
  }

  /**
    * What stepWithLoss reads of an output vector besides I_t and M_t.
    *
    * @param vt V_t, the effective robustness level
    * @param ft f_t: q_t carries the mask
    * @param rt r_t: u_t carries the whole I_t
    * @param xtOnes number of ones of X_t
    * @param changed X_t as a vector of F bits (not reversed): the positions where the mask changed in the last
    *                V_t + 1 steps
    * @param maskFromHt M_t as h_t gives it from the mask of the state (bluebook section 2.1), as
    *                   decodeFieldsPrefix computes it when f_t = 0
    * @param fullMask the mask that q_t carries when f_t = 1, as decodeFieldsPrefix reads it
    */
  case class Header(vt: BigInt, ft: Boolean, rt: Boolean, xtOnes: BigInt, changed: List[Boolean], maskFromHt: List[Boolean],
                    fullMask: Option[List[Boolean]])

  /**
    * Reads the header of the output vector at the start of `ot`, for vectors of F bits. It parses h_t and q_t as
    * Decoder.decodeFieldsPrefix does, up to the flag r_t, and rebuilds the mask from h_t and the mask of the
    * state in the same way.
    *
    * @param mtMinusOne the mask of the decoder state
    * @return the header, or None if `ot` is not well formed up to r_t
    */
  def readHeader(f: BigInt, mtMinusOne: List[Boolean], ot: List[Boolean]): Option[Header] = {
    require(1 <= f && f <= RunLengthEncDec.MAX_F && mtMinusOne.size == f)
    val xtSize = RunLengthEncDec.runLengthEncodingSizeFast(ot, ot.size, f)
    if xtSize == -1 then None()
    else {
      val (xtEncoded, afterXt) = ot.splitAtIndex(xtSize)
      val xt: List[Boolean] = RunLengthEncDec.runLengthDecode(xtEncoded, f)
      val xtOnes: BigInt = hammingWeight(xt)
      if afterXt.size < 4 then None()
      else {
        val (vtBits, afterVt) = afterXt.splitAtIndex(4)
        val vt: BigInt = RunLengthEncDec.decodeNBits(vtBits)
        val etSize: BigInt = if vt == 0 || isAllZero(xt) then 0 else 1
        if afterVt.size < etSize then None()
        else {
          val (et, afterEt) = afterVt.splitAtIndex(etSize)
          val ktSize: BigInt = if et == List(true) then xtOnes else 0
          if afterEt.size < ktSize then None()
          else {
            val (kt, afterKt) = afterEt.splitAtIndex(ktSize)
            val ctSize: BigInt = if kt.isEmpty then 0 else 1
            if afterKt.size < ctSize + 1 then None()
            else {
              val (ct, afterCt) = afterKt.splitAtIndex(ctSize)
              // The mask recovered from h_t, as in decodeFieldsPrefix
              val maskFromHt: List[Boolean] =
                if vt == 0 || isAllZero(xt) then
                  xor(mtMinusOne, xt.reverse)
                else {
                  val yt: List[Boolean] = if et == List(true) then kt else List.fill(xtOnes)(false)
                  not(RunLengthEncDec.bitInsertionFunction(not(mtMinusOne).reverse, xt, yt)).reverse
                }
              val changed: List[Boolean] = xt.reverse
              afterCt match {
                case Cons(true, _) => Some(Header(vt, false, false, xtOnes, changed, maskFromHt, None[List[Boolean]]())) // d_t = 1: f_t = r_t = 0
                case Cons(false, Cons(false, Cons(rt, _))) => Some(Header(vt, false, rt, xtOnes, changed, maskFromHt, None[List[Boolean]]()))
                case Cons(false, Cons(true, maskAndRest)) =>
                  val maskSize = RunLengthEncDec.runLengthEncodingSizeFast(maskAndRest, maskAndRest.size, f)
                  if maskSize == -1 then None()
                  else {
                    val (maskEncoded, afterMask) = maskAndRest.splitAtIndex(maskSize)
                    afterMask match {
                      case Cons(rt, _) =>
                        val fullMask = maskFromDiff(RunLengthEncDec.runLengthDecode(maskEncoded, f).reverse)
                        Some(Header(vt, true, rt, xtOnes, changed, maskFromHt, Some(fullMask)))
                      case Nil() => None()
                    }
                  }
                case _ => None()
              }
            }
          }
        }
      }
    }
  }.ensuring(res => res match {
    case Some(header) =>
      header.changed.size == f && header.maskFromHt.size == f && (header.fullMask match {
        case Some(mask) => mask.size == f
        case None() => true
      })
    case None() => true
  })

  /**
    * Decodes the output vector o_t at the start of `bits`, and returns the bits that follow it. Unlike
    * Decoder.step, it does not assume that `bits` ends with o_t, and it assumes nothing on the bits that follow:
    * delimiting the packets stays outside the codec. Returns None if `bits` does not start with a well formed
    * output vector for the given state.
    *
    * A successful decode consumes at least one bit and returns the remaining suffix (postcondition). Also,
    * decoding o_t followed by a suffix is decoding o_t with Decoder.step (theoremDecodePrefixEquivalent).
    *
    * @param st decoder state before o_t
    * @param bits o_t, followed by any bits
    * @return (I_t, state for step t+1, bits after o_t)
    */
  def decodePrefix(st: DecoderState, bits: List[Boolean]): Option[(List[Boolean], DecoderState, List[Boolean])] = {
    decodeFieldsPrefix(st.f, st.itMinusOne, st.mtMinusOne, bits) match {
      case Some((it, mt, suffix)) =>
        ghostExpr(lemmaDecodeFieldsPrefixSound(st.f, st.itMinusOne, st.mtMinusOne, bits))
        Some((it, DecoderState(st.t + 1, st.f, it, mt), suffix))
      case None() => None()
    }: Option[(List[Boolean], DecoderState, List[Boolean])]
  }.ensuring(res => res match {
    case Some((it, nextSt, suffix)) =>
      nextSt.t == st.t + 1 && nextSt.f == st.f && nextSt.itMinusOne == it && it.size == st.f
      && suffix.size < bits.size && bits.take(bits.size - suffix.size) ++ suffix == bits
    case None() => true
  })

  /**
    * Decodes a packet as the transport layer delivers it, in whole bytes: the output vector o_t followed by its
    * padding, which is 0 to 7 bits, all zero. It is decodePrefix with the check of the padding, which is done
    * here so that a packet with an invalid padding is rejected before the state changes. The number of padding
    * bits is the size of the returned suffix.
    *
    * @param st decoder state before the packet
    * @param packet o_t and its padding, 8 * k bits
    * @return (I_t, state for step t+1, padding)
    */
  def decodePacket(st: DecoderState, packet: List[Boolean]): Option[(List[Boolean], DecoderState, List[Boolean])] = {
    require(isByteAligned(packet))
    decodePrefix(st, packet) match {
      case Some((it, nextSt, suffix)) if suffix.size <= 7 && isAllZero(suffix) => Some((it, nextSt, suffix))
      case _ => None()
    }: Option[(List[Boolean], DecoderState, List[Boolean])]
  }.ensuring(res => res match {
    case Some((it, nextSt, suffix)) =>
      decodePrefix(st, packet) == res && suffix.size < packet.size && suffix.size <= 7 && isAllZero(suffix)
    case None() => true
  })

  /**
    * Counterpart of decodeTrace for packets in whole bytes: decodes them one after the other with decodePacket,
    * threading the decoder state. As in decodeTrace, a malformed packet gives None, leaves the state unchanged,
    * and decoding goes on with the next packet.
    *
    * @param startState decoder state before the first packet
    * @param packets output vectors o_t, o_{t+1}, ..., each one followed by its padding
    */
  def decodePacketTrace(startState: DecoderState, packets: List[List[Boolean]]): (List[Option[List[Boolean]]], DecoderState) = {
    require(packets.forall(isByteAligned))
    decreases(packets)
    packets match {
      case Nil() => (List[Option[List[Boolean]]](), startState)
      case Cons(packet, tail) =>
        val stepResult: (Option[List[Boolean]], DecoderState) = decodePacket(startState, packet) match {
          case Some((it, nextSt, _)) => (Some[List[Boolean]](it), nextSt)
          case None() => (None[List[Boolean]](), startState)
        }
        val (decoded, nextState) = stepResult
        val (restDecoded, finalState) = decodePacketTrace(nextState, tail)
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

  /** An exact output vector must leave no bits after the last field. */
  def decodeFields(f: BigInt, itMinusOne: List[Boolean], mtMinusOne: List[Boolean],
                   ot: List[Boolean]): Option[(List[Boolean], List[Boolean])] = {
    require(1 <= f && f <= RunLengthEncDec.MAX_F && itMinusOne.size == f && mtMinusOne.size == f)
    decodeFieldsPrefix(f, itMinusOne, mtMinusOne, ot) match {
      case Some((it, mt, Nil())) => Some((it, mt))
      case _ => None()
    }
  }

  /**
    * Parses one output vector and returns the remaining bits. When r_t = 1, I_t has F bits.
    * Otherwise u_t has one bit per set bit of the mask (or of X_t OR M_t).
    *
    * @return (it, mt, bits after o_t)
    */
  def decodeFieldsPrefix(f: BigInt, itMinusOne: List[Boolean], mtMinusOne: List[Boolean],
                         ot: List[Boolean]): Option[(List[Boolean], List[Boolean], List[Boolean])] = {
    require(1 <= f && f <= RunLengthEncDec.MAX_F && itMinusOne.size == f && mtMinusOne.size == f)
    // ht decoding
    val xtSize = RunLengthEncDec.runLengthEncodingSizeFast(ot, ot.size, f)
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
                  val mtDiffSize = RunLengthEncDec.runLengthEncodingSizeFast(afterHt.tail, afterHt.tail.size, f)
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
                        val (count, afterCount) = RunLengthEncDec.countDecodePrefix(ut)
                        if count == f && afterCount.size >= f then {
                          val (it, suffix) = afterCount.splitAtIndex(f)
                          Some((it, mt, suffix))
                        } else None()
                      }
                    } else {
                      // r_t = 0: u_t carries the bits of I_t at the ones of M_t, or of X_t OR M_t when c_t = 1.
                      // The widening depends on c_t alone. Bluebook 5.3.3.3 (eq. 22) writes it for d_t = 1 and
                      // for f_t = 1, which are all the output vectors of an encoder with r_t = 0, since d_t = 1
                      // when f_t = r_t = 0 (5.3.2.1). An output vector with d_t = 0, f_t = 0, r_t = 0 and c_t = 1
                      // would fall in the "otherwise" case of eq. 22 and use M_t; the reference decoder of the
                      // yellow book test vectors (CCSDS 124.0-Y-1, section 3.3) and pocketrust widen it too.
                      val selector: List[Boolean] = if ct == List(true) then or(xt.reverse, mt) else mt
                      val utSize = hammingWeight(selector)
                      if ut.size >= utSize then {
                        val (utBits, suffix) = ut.splitAtIndex(utSize)
                        Some((RunLengthEncDec.bitInsertionFunction(itMinusOne, selector, utBits), mt, suffix))
                      } else
                        None()
                    }
                  }
              }
            }
          }
        }
      }
    }
  }.ensuring(res => res match {
    case Some((it, mt, suffix)) => it.size == f && mt.size == f && suffix.size < ot.size
    case None() => true
  })

  // ------------------------------------- EQUIVALENCE OF decodePrefix AND decodePacket WITH Decoder.step -------------------------------------

  /**
    * decodePrefix on an output vector followed by a suffix is Decoder.step on the output vector: for every o_t and
    * every suffix, decodePrefix on o_t ++ suffix returns an input vector, a state and this suffix if and only if
    * Decoder.step on o_t returns this input vector and this state.
    *
    * With the postcondition of decodePrefix (its input is the bits it decoded followed by the suffix it returns),
    * every result of decodePrefix is one of Decoder.step on the bits it decoded.
    */
  @ghost @inlineOnce @opaque
  def theoremDecodePrefixEquivalent(st: DecoderState, ot: List[Boolean], suffix: List[Boolean],
                                    it: List[Boolean], nextSt: DecoderState): Unit = {
    // The mask is the one of the next state, on both sides
    theoremDecodeFieldsPrefixEquivalent(st.f, st.itMinusOne, st.mtMinusOne, ot, suffix, it, nextSt.mtMinusOne)
  }.ensuring(_ =>
    (decodePrefix(st, ot ++ suffix) == Some((it, nextSt, suffix))) == (step(st, ot) == (Some[List[Boolean]](it), nextSt))
  )

  /**
    * decodePacket on an output vector followed by its padding is Decoder.step on the output vector: for every o_t
    * and every padding of 0 to 7 zeros that brings it to whole bytes, decodePacket on o_t ++ padding returns an
    * input vector, a state and this padding if and only if Decoder.step on o_t returns this input vector and this
    * state.
    */
  @ghost @inlineOnce @opaque
  def theoremDecodePacketEquivalent(st: DecoderState, ot: List[Boolean], padding: List[Boolean],
                                    it: List[Boolean], nextSt: DecoderState): Unit = {
    require(isAllZero(padding) && padding.size <= 7 && isByteAligned(ot ++ padding))
    requireWitness({
      val witnessFacts = lemmaWitness()
      theoremDecodePacketEquivalent(witnessState, witnessPacket, witnessPadding, List(false), witnessState)
    })
    theoremDecodePrefixEquivalent(st, ot, padding, it, nextSt)
  }.ensuring(_ =>
    (decodePacket(st, ot ++ padding) == Some((it, nextSt, padding))) == (step(st, ot) == (Some[List[Boolean]](it), nextSt))
  )

  /** theoremDecodePacketEquivalent for the padding of padToByte, when Decoder.step decodes. */
  @ghost @inlineOnce @opaque
  def lemmaDecodePacketOfPadToByte(st: DecoderState, ot: List[Boolean]): Unit = {
    require(step(st, ot)._1.isDefined)
    requireWitness(lemmaDecodePacketOfPadToByte(witnessState, witnessPacket))
    EncDecUtils.lemmaFillFalseIsAllZero(paddingSize(ot.size))
    theoremDecodePacketEquivalent(st, ot, List.fill(paddingSize(ot.size))(false), step(st, ot)._1.get, step(st, ot)._2)
  }.ensuring(_ => decodePacket(st, padToByte(ot)) == Some((step(st, ot)._1.get, step(st, ot)._2, List.fill(paddingSize(ot.size))(false))))

  /**
    * The same for a trace: when decodeTrace decodes every packet, decodePacketTrace on the padded packets returns
    * the same input vectors and the same final state.
    */
  @ghost @inlineOnce @opaque
  def theoremDecodePacketTraceEquivalent(startState: DecoderState, packets: List[List[Boolean]]): Unit = {
    require(decodeTrace(startState, packets)._1.forall(decoded => decoded.isDefined))
    decreases(packets)
    packets match {
      case Nil() => ()
      case Cons(ot, tail) =>
        lemmaDecodePacketOfPadToByte(startState, ot)
        theoremDecodePacketTraceEquivalent(step(startState, ot)._2, tail)
    }
  }.ensuring(_ =>
    packets.map(padToByte).forall(isByteAligned)
    && decodePacketTrace(startState, packets.map(padToByte)) == decodeTrace(startState, packets)
  )

  /** Witness of the preconditions: the first packet of a stream of 1-bit vectors, with the mask and the input
    * sent in full (f_t = r_t = 1): o_t = RLE(X_t) v_t d_t q_t u_t = 10 0000 0 110 100, of 13 bits, and its padding. */
  @ghost def witnessState: DecoderState = DecoderState(0, 1, List(false), List(false))
  @ghost def witnessPacket: List[Boolean] = List(true, false, false, false, false, false, false, true, true, false, true, false, false)
  @ghost def witnessPadding: List[Boolean] = List(false, false, false)

  @ghost def witnessPaddedPacket: List[Boolean] =
    List(true, false, false, false, false, false, false, true, true, false, true, false, false, false, false, false)

  @ghost @opaque
  def lemmaWitnessDecodes(): Unit = {
  }.ensuring(_ => step(witnessState, witnessPacket)._1.isDefined)

  @ghost @opaque
  def lemmaWitnessPadding(): Unit = {
  }.ensuring(_ => isAllZero(witnessPadding) && witnessPadding.size <= 7)

  @ghost @opaque
  def lemmaWitnessAligned(): Unit = {
    assert(witnessPacket.size == 13)
  }.ensuring(_ => witnessPacket ++ witnessPadding == witnessPaddedPacket && isByteAligned(witnessPaddedPacket))

  @ghost @opaque
  def lemmaWitness(): Unit = {
    lemmaWitnessDecodes()
    lemmaWitnessPadding()
    lemmaWitnessAligned()
  }.ensuring(_ =>
    step(witnessState, witnessPacket)._1.isDefined
    && isAllZero(witnessPadding) && witnessPadding.size <= 7 && isByteAligned(witnessPacket ++ witnessPadding)
  )

  /**
    * decodeFieldsPrefix on an output vector followed by a suffix is decodeFields on the output vector: for every
    * o_t and every suffix, decodeFieldsPrefix on o_t ++ suffix returns an input vector, a mask and this suffix if
    * and only if decodeFields on o_t returns this input vector and this mask.
    *
    * Each direction has its lemma below, since the fields are followed from o_t to o_t ++ suffix in one, and
    * back in the other.
    */
  @ghost @inlineOnce @opaque
  def theoremDecodeFieldsPrefixEquivalent(f: BigInt, itMinusOne: List[Boolean], mtMinusOne: List[Boolean],
                                          ot: List[Boolean], suffix: List[Boolean], it: List[Boolean], mt: List[Boolean]): Unit = {
    require(1 <= f && f <= RunLengthEncDec.MAX_F && itMinusOne.size == f && mtMinusOne.size == f)
    if decodeFields(f, itMinusOne, mtMinusOne, ot).isDefined then
      lemmaDecodeFieldsPrefixComplete(f, itMinusOne, mtMinusOne, ot, suffix)
    else if decodeFieldsPrefix(f, itMinusOne, mtMinusOne, ot ++ suffix) == Some((it, mt, suffix)) then {
      // The bits that decodeFieldsPrefix parsed are o_t, which decodeFields then parses
      lemmaDecodeFieldsPrefixSound(f, itMinusOne, mtMinusOne, ot ++ suffix)
      ListUtils.lemmaSplitAtIndexConcatSize(ot, suffix, ot.size)
      assert((ot ++ suffix).take(ot.size) == ot)
    }
  }.ensuring(_ =>
    (decodeFieldsPrefix(f, itMinusOne, mtMinusOne, ot ++ suffix) == Some((it, mt, suffix)))
      == (decodeFields(f, itMinusOne, mtMinusOne, ot) == Some((it, mt)))
  )

  /**
    * Appending bits after a successful prefix decode only extends the returned suffix.
    * The forward direction of theoremDecodeFieldsPrefixEquivalent uses the case where
    * the original suffix is empty.
    */
  @ghost @inlineOnce @opaque
  def lemmaDecodeFieldsPrefixComplete(f: BigInt, itMinusOne: List[Boolean], mtMinusOne: List[Boolean],
                                      ot: List[Boolean], suffix: List[Boolean]): Unit = {
    require(1 <= f && f <= RunLengthEncDec.MAX_F && itMinusOne.size == f && mtMinusOne.size == f)
    require(decodeFieldsPrefix(f, itMinusOne, mtMinusOne, ot).isDefined)
    requireWitness(lemmaDecodeFieldsPrefixComplete(1, List(false), List(false), witnessPacket, List(true)))
    val xtSize = RunLengthEncDec.runLengthEncodingSize(ot, f)
    RunLengthEncDec.lemmaRunLengthEncodingSizeWithSuffix(ot, suffix, f)
    ListUtils.lemmaSplitAtIndexAppendLeft(ot, suffix, xtSize)
    val (xtEncoded, afterXt) = ot.splitAtIndex(xtSize)
    val xt: List[Boolean] = RunLengthEncDec.runLengthDecode(xtEncoded, f)
    ListUtils.lemmaSplitAtIndexAppendLeft(afterXt, suffix, 4)
    val (vtBits, afterVt) = afterXt.splitAtIndex(4)
    val vt: BigInt = RunLengthEncDec.decodeNBits(vtBits)
    val etSize: BigInt = if vt == 0 || isAllZero(xt) then 0 else 1
    ListUtils.lemmaSplitAtIndexAppendLeft(afterVt, suffix, etSize)
    val (et, afterEt) = afterVt.splitAtIndex(etSize)
    val ktSize: BigInt = if et == List(true) then hammingWeight(xt) else 0
    ListUtils.lemmaSplitAtIndexAppendLeft(afterEt, suffix, ktSize)
    val (kt, afterKt) = afterEt.splitAtIndex(ktSize)
    val ctSize: BigInt = if kt.isEmpty then 0 else 1
    ListUtils.lemmaSplitAtIndexAppendLeft(afterKt, suffix, ctSize)
    val (ct, afterCt) = afterKt.splitAtIndex(ctSize)
    val dt: Boolean = afterCt.head
    val afterHt = afterCt.tail
    assert((afterCt ++ suffix).head == dt && (afterCt ++ suffix).tail == afterHt ++ suffix)
    val afterQt: List[Boolean] =
      if dt then afterHt
      else if afterHt.head == false then afterHt.tail
      else {
        val mtDiffSize = RunLengthEncDec.runLengthEncodingSize(afterHt.tail, f)
        RunLengthEncDec.lemmaRunLengthEncodingSizeWithSuffix(afterHt.tail, suffix, f)
        ListUtils.lemmaSplitAtIndexAppendLeft(afterHt.tail, suffix, mtDiffSize)
        afterHt.tail.splitAtIndex(mtDiffSize)._2
      }
    val rt: Boolean = !dt && afterQt.head
    val ut: List[Boolean] = if dt then afterQt else afterQt.tail
    unfold(decodeFieldsPrefix(f, itMinusOne, mtMinusOne, ot))
    if rt then {
      // I_t has F >= 1 bits after COUNT(F), so the COUNT is whole in u_t
      val countSize = RunLengthEncDec.countDecodeSize(ut)
      val (_, afterCount) = RunLengthEncDec.countDecodePrefix(ut)
      assert(afterCount.size >= f)
      assert(countSize > 0)
      assert(afterCount == ut.drop(countSize))
      assert(countSize < ut.size)
      RunLengthEncDec.lemmaCountDecodePrefixWithSuffix(ut, suffix)
      ListUtils.lemmaSplitAtIndexAppendLeft(afterCount, suffix, f)
    } else {
      val (_, mt, _) = decodeFieldsPrefix(f, itMinusOne, mtMinusOne, ot).get
      val ft = !dt && afterHt.head
      val selector = if ct == List(true) then or(xt.reverse, mt) else mt
      ListUtils.lemmaSplitAtIndexAppendLeft(ut, suffix, hammingWeight(selector))
    }
    unfold(decodeFieldsPrefix(f, itMinusOne, mtMinusOne, ot ++ suffix))
  }.ensuring(_ => {
    val (it, mt, rest) = decodeFieldsPrefix(f, itMinusOne, mtMinusOne, ot).get
    decodeFieldsPrefix(f, itMinusOne, mtMinusOne, ot ++ suffix) == Some((it, mt, rest ++ suffix))
  })

  /**
    * Second direction of theoremDecodeFieldsPrefixEquivalent, for any input, which also gives the postcondition
    * of decodePrefix: the bits that decodeFieldsPrefix parses are an output vector that decodeFields parses to the same result.
    * The proof rebuilds this output vector from its fields, last one first, so that at each field the rest of the
    * input is the rest of the output vector followed by the suffix.
    */
  @ghost @inlineOnce @opaque
  def lemmaDecodeFieldsPrefixSound(f: BigInt, itMinusOne: List[Boolean], mtMinusOne: List[Boolean], bits: List[Boolean]): Unit = {
    require(1 <= f && f <= RunLengthEncDec.MAX_F && itMinusOne.size == f && mtMinusOne.size == f)
    require(decodeFieldsPrefix(f, itMinusOne, mtMinusOne, bits).isDefined)
    requireWitness(lemmaDecodeFieldsPrefixSound(1, List(false), List(false), witnessPaddedPacket))
    val (it, mt, suffix) = decodeFieldsPrefix(f, itMinusOne, mtMinusOne, bits).get

    // The fields, as decodeFieldsPrefix cuts them
    val xtSize = RunLengthEncDec.runLengthEncodingSize(bits, f)
    val (xtEncoded, afterXt) = bits.splitAtIndex(xtSize)
    val xt: List[Boolean] = RunLengthEncDec.runLengthDecode(xtEncoded, f)
    val (vtBits, afterVt) = afterXt.splitAtIndex(4)
    val vt: BigInt = RunLengthEncDec.decodeNBits(vtBits)
    val etSize: BigInt = if vt == 0 || isAllZero(xt) then 0 else 1
    val (et, afterEt) = afterVt.splitAtIndex(etSize)
    val ktSize: BigInt = if et == List(true) then hammingWeight(xt) else 0
    val (kt, afterKt) = afterEt.splitAtIndex(ktSize)
    val ctSize: BigInt = if kt.isEmpty then 0 else 1
    val (ct, afterCt) = afterKt.splitAtIndex(ctSize)
    val dt: Boolean = afterCt.head
    val afterHt = afterCt.tail
    val ft: Boolean = !dt && afterHt.head
    val mtDiffSize: BigInt = if ft then RunLengthEncDec.runLengthEncodingSize(afterHt.tail, f) else 0
    val qtSplit: (List[Boolean], List[Boolean]) =
      if dt then (Nil[Boolean](), afterHt)
      else if !ft then (Nil[Boolean](), afterHt.tail)
      else afterHt.tail.splitAtIndex(mtDiffSize)
    val (mtDiffEncoded, afterQt) = qtSplit
    val rt: Boolean = !dt && afterQt.head
    val ut: List[Boolean] = if dt then afterQt else afterQt.tail
    val countSize: BigInt = if rt then RunLengthEncDec.countDecodeSize(ut) else 0
    val selector: List[Boolean] = if ct == List(true) then or(xt.reverse, mt) else mt
    // u_t without the suffix, and COUNT(F) when r_t = 1
    val utSplit: (List[Boolean], List[Boolean]) =
      if rt then {
        val (countBits, afterCount) = ut.splitAtIndex(countSize)
        assert(afterCount.splitAtIndex(f) == (it, suffix))
        ListSpecs.appendAssoc(countBits, it, suffix)
        (countBits, countBits ++ it)
      } else {
        assert(ut.splitAtIndex(hammingWeight(selector))._2 == suffix)
        (Nil[Boolean](), ut.splitAtIndex(hammingWeight(selector))._1)
      }
    val (countBits, utBits) = utSplit
    assert(ut == utBits ++ suffix)

    // The output vector without the suffix, from u_t back to h_t
    val afterQtP: List[Boolean] = if dt then utBits else Cons(afterQt.head, utBits)
    assert(afterQt == afterQtP ++ suffix)
    val afterHtP: List[Boolean] =
      if dt then afterQtP
      else if !ft then Cons(false, afterQtP)
      else {
        ListSpecs.appendAssoc(mtDiffEncoded, afterQtP, suffix)
        Cons(true, mtDiffEncoded ++ afterQtP)
      }
    assert(afterHt == afterHtP ++ suffix)
    val afterCtP: List[Boolean] = Cons(dt, afterHtP)
    assert(afterCt == afterCtP ++ suffix)
    val afterKtP = ct ++ afterCtP
    ListSpecs.appendAssoc(ct, afterCtP, suffix)
    assert(afterKt == afterKtP ++ suffix)
    val afterEtP = kt ++ afterKtP
    ListSpecs.appendAssoc(kt, afterKtP, suffix)
    assert(afterEt == afterEtP ++ suffix)
    val afterVtP = et ++ afterEtP
    ListSpecs.appendAssoc(et, afterEtP, suffix)
    assert(afterVt == afterVtP ++ suffix)
    val afterXtP = vtBits ++ afterVtP
    ListSpecs.appendAssoc(vtBits, afterVtP, suffix)
    assert(afterXt == afterXtP ++ suffix)
    val prefix = xtEncoded ++ afterXtP
    ListSpecs.appendAssoc(xtEncoded, afterXtP, suffix)
    assert(bits == prefix ++ suffix)
    ListUtils.lemmaSplitAtIndexConcatSize(prefix, suffix, prefix.size)
    assert(prefix == bits.take(bits.size - suffix.size))

    // decodeFields cuts the same fields in the output vector
    RunLengthEncDec.lemmaRunLengthEncodingSizeWithoutSuffix(prefix, suffix, f)
    ListUtils.lemmaSplitAtIndexConcatSize(xtEncoded, afterXtP, xtSize)
    ListUtils.lemmaSplitAtIndexConcatSize(vtBits, afterVtP, 4)
    ListUtils.lemmaSplitAtIndexConcatSize(et, afterEtP, etSize)
    ListUtils.lemmaSplitAtIndexConcatSize(kt, afterKtP, ktSize)
    ListUtils.lemmaSplitAtIndexConcatSize(ct, afterCtP, ctSize)
    if ft then {
      RunLengthEncDec.lemmaRunLengthEncodingSizeWithoutSuffix(mtDiffEncoded ++ afterQtP, suffix, f)
      ListUtils.lemmaSplitAtIndexConcatSize(mtDiffEncoded, afterQtP, mtDiffSize)
    }
    if rt then {
      RunLengthEncDec.lemmaCountDecodeSizeWithoutSuffix(utBits, suffix)
      RunLengthEncDec.lemmaCountDecodePrefixWithSuffix(utBits, suffix)
      ListUtils.lemmaSplitAtIndexConcatSize(countBits, it, countSize)
      assert(RunLengthEncDec.countDecodePrefix(utBits) == (f, it))
    }
    unfold(decodeFieldsPrefix(f, itMinusOne, mtMinusOne, bits))
    unfold(decodeFieldsPrefix(f, itMinusOne, mtMinusOne, prefix))
    unfold(decodeFields(f, itMinusOne, mtMinusOne, prefix))
    if rt then ListUtils.lemmaSplitAtIndexSize(it)
    else ListUtils.lemmaSplitAtIndexSize(utBits)
  }.ensuring(_ => {
    val (it, mt, suffix) = decodeFieldsPrefix(f, itMinusOne, mtMinusOne, bits).get
    val decodedPrefix = bits.take(bits.size - suffix.size)
    decodedPrefix ++ suffix == bits && decodeFields(f, itMinusOne, mtMinusOne, decodedPrefix) == Some((it, mt))
  })
}
