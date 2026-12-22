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

  /**
    * Decodes the output vector o_t at the start of `bits`, and returns the bits that follow it. Unlike
    * Decoder.step, it does not assume that `bits` ends with o_t, and it assumes nothing on the bits that follow:
    * delimiting the packets stays outside the codec. Returns None if `bits` does not start with a well formed
    * output vector for the given state.
    *
    * The bits before the suffix are an output vector that Decoder.step decodes to the same input vector and
    * state (theoremDecodePrefixSound), and every output vector that Decoder.step decodes is decoded the same
    * whatever follows it (theoremDecodePrefixComplete).
    *
    * @param st decoder state before o_t
    * @param bits o_t, followed by any bits
    * @return (I_t, state for step t+1, bits after o_t)
    */
  def decodePrefix(st: DecoderState, bits: List[Boolean]): Option[(List[Boolean], DecoderState, List[Boolean])] = {
    decodeFieldsPrefix(st.f, st.itMinusOne, st.mtMinusOne, bits) match {
      case Some((it, mt, suffix)) => Some((it, DecoderState(st.t + 1, st.f, it, mt), suffix))
      case None() => None()
    }: Option[(List[Boolean], DecoderState, List[Boolean])]
  }.ensuring(res => res match {
    case Some((it, nextSt, suffix)) =>
      nextSt.t == st.t + 1 && nextSt.f == st.f && nextSt.itMinusOne == it && it.size == st.f && suffix.size <= bits.size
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
      decodePrefix(st, packet) == res && suffix.size <= 7 && isAllZero(suffix)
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

  /**
    * decodeFields for an output vector followed by any bits: parses the same fields, and instead of requiring
    * that u_t ends the list, returns what follows it: I_t has F bits when r_t = 1, and u_t has one bit per one of
    * the mask (or of X_t OR M_t) otherwise.
    *
    * @return (it, mt, bits after o_t)
    */
  def decodeFieldsPrefix(f: BigInt, itMinusOne: List[Boolean], mtMinusOne: List[Boolean],
                         ot: List[Boolean]): Option[(List[Boolean], List[Boolean], List[Boolean])] = {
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
                        val (count, afterCount) = RunLengthEncDec.countDecodePrefix(ut)
                        if count == f && afterCount.size >= f then {
                          val (it, suffix) = afterCount.splitAtIndex(f)
                          Some((it, mt, suffix))
                        } else None()
                      }
                    } else {
                      val selector: List[Boolean] = if (dt || ft) && ct == List(true) then or(xt.reverse, mt) else mt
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
    case Some((it, mt, suffix)) => it.size == f && mt.size == f && suffix.size <= ot.size
    case None() => true
  })

  // ------------------------------------- EQUIVALENCE OF decodePrefix AND decodePacket WITH Decoder.step -------------------------------------

  /**
    * What decodePrefix decodes, Decoder.step decodes: the input is the decoded prefix followed by the returned
    * suffix, and Decoder.step on the decoded prefix returns the same input vector and the same state.
    */
  @ghost @inlineOnce @opaque
  def theoremDecodePrefixSound(st: DecoderState, bits: List[Boolean]): Unit = {
    require(decodePrefix(st, bits).isDefined)
    requireWitness(theoremDecodePrefixSound(witnessState, witnessPaddedPacket))
    lemmaDecodeFieldsPrefixSound(st.f, st.itMinusOne, st.mtMinusOne, bits)
  }.ensuring(_ => {
    val (it, nextSt, suffix) = decodePrefix(st, bits).get
    val decodedPrefix = bits.take(bits.size - suffix.size)
    decodedPrefix ++ suffix == bits && step(st, decodedPrefix) == (Some[List[Boolean]](it), nextSt)
  })

  /**
    * What Decoder.step decodes, decodePrefix decodes whatever follows: for every output vector o_t that
    * Decoder.step decodes and every suffix, decodePrefix on o_t ++ suffix returns the same input vector, the
    * same state, and the suffix.
    */
  @ghost @inlineOnce @opaque
  def theoremDecodePrefixComplete(st: DecoderState, ot: List[Boolean], suffix: List[Boolean]): Unit = {
    require(step(st, ot)._1.isDefined)
    requireWitness(theoremDecodePrefixComplete(witnessState, witnessPacket, List(true)))
    lemmaDecodeFieldsPrefixComplete(st.f, st.itMinusOne, st.mtMinusOne, ot, suffix)
  }.ensuring(_ => decodePrefix(st, ot ++ suffix) == Some((step(st, ot)._1.get, step(st, ot)._2, suffix)))

  /**
    * What decodePacket decodes, Decoder.step decodes: the packet is an output vector followed by 0 to 7 zeros,
    * and Decoder.step on this output vector returns the same input vector and the same state.
    */
  @ghost @inlineOnce @opaque
  def theoremDecodePacketSound(st: DecoderState, packet: List[Boolean]): Unit = {
    require(isByteAligned(packet))
    require(decodePacket(st, packet).isDefined)
    requireWitness({
      val witnessFacts = lemmaWitness()
      val aligned = lemmaWitnessAligned()
      val decodes = theoremDecodePacketComplete(witnessState, witnessPacket, witnessPadding)
      theoremDecodePacketSound(witnessState, witnessPaddedPacket)
    })
    theoremDecodePrefixSound(st, packet)
  }.ensuring(_ => {
    val (it, nextSt, padding) = decodePacket(st, packet).get
    val ot = packet.take(packet.size - padding.size)
    ot ++ padding == packet && padding.size <= 7 && isAllZero(padding) && step(st, ot) == (Some[List[Boolean]](it), nextSt)
  })

  /**
    * What Decoder.step decodes, decodePacket decodes once padded: for every output vector o_t that Decoder.step
    * decodes and every padding of 0 to 7 zeros that brings it to whole bytes, decodePacket returns the same input
    * vector, the same state, and the padding.
    */
  @ghost @inlineOnce @opaque
  def theoremDecodePacketComplete(st: DecoderState, ot: List[Boolean], padding: List[Boolean]): Unit = {
    require(step(st, ot)._1.isDefined)
    require(isAllZero(padding) && padding.size <= 7 && isByteAligned(ot ++ padding))
    requireWitness({
      val witnessFacts = lemmaWitness()
      theoremDecodePacketComplete(witnessState, witnessPacket, witnessPadding)
    })
    theoremDecodePrefixComplete(st, ot, padding)
  }.ensuring(_ => decodePacket(st, ot ++ padding) == Some((step(st, ot)._1.get, step(st, ot)._2, padding)))

  /** theoremDecodePacketComplete for the padding of padToByte. */
  @ghost @inlineOnce @opaque
  def theoremDecodePacketOfPadToByte(st: DecoderState, ot: List[Boolean]): Unit = {
    require(step(st, ot)._1.isDefined)
    requireWitness(theoremDecodePacketOfPadToByte(witnessState, witnessPacket))
    EncDecUtils.lemmaFillFalseIsAllZero(paddingSize(ot.size))
    theoremDecodePacketComplete(st, ot, List.fill(paddingSize(ot.size))(false))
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
        theoremDecodePacketOfPadToByte(startState, ot)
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
    * decodeFieldsPrefix parses an output vector followed by a suffix as decodeFields parses the output vector:
    * no field is cut by the end of the output vector, so every field is parsed the same when the suffix follows.
    */
  @ghost @inlineOnce @opaque
  def lemmaDecodeFieldsPrefixComplete(f: BigInt, itMinusOne: List[Boolean], mtMinusOne: List[Boolean],
                                      ot: List[Boolean], suffix: List[Boolean]): Unit = {
    require(1 <= f && f <= RunLengthEncDec.MAX_F && itMinusOne.size == f && mtMinusOne.size == f)
    require(decodeFields(f, itMinusOne, mtMinusOne, ot).isDefined)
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
    if rt then {
      // I_t has F >= 1 bits after COUNT(F), so the COUNT is whole in u_t
      val countSize = RunLengthEncDec.countDecodeSize(ut)
      val (count, it) = RunLengthEncDec.countDecodePrefix(ut)
      assert(count == f && it.size == f)
      assert(countSize > 0)
      assert(it == ut.drop(countSize))
      assert(countSize < ut.size)
      RunLengthEncDec.lemmaCountDecodePrefixWithSuffix(ut, suffix)
      ListUtils.lemmaSplitAtIndexConcatSize(it, suffix, f)
    } else
      ListUtils.lemmaSplitAtIndexConcatSize(ut, suffix, ut.size)
  }.ensuring(_ => {
    val (it, mt) = decodeFields(f, itMinusOne, mtMinusOne, ot).get
    decodeFieldsPrefix(f, itMinusOne, mtMinusOne, ot ++ suffix) == Some((it, mt, suffix))
  })

  /**
    * The bits that decodeFieldsPrefix parses are an output vector that decodeFields parses to the same result.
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
    val selector: List[Boolean] = if (dt || ft) && ct == List(true) then or(xt.reverse, mt) else mt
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
  }.ensuring(_ => {
    val (it, mt, suffix) = decodeFieldsPrefix(f, itMinusOne, mtMinusOne, bits).get
    val decodedPrefix = bits.take(bits.size - suffix.size)
    decodedPrefix ++ suffix == bits && decodeFields(f, itMinusOne, mtMinusOne, decodedPrefix) == Some((it, mt))
  })
}
