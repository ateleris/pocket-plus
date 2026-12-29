package pocket.specification

import stainless.lang.{ghost => ghostExpr, Option, None, Some, *}
import stainless.annotation.*
import stainless.collection.*
import stainless.lang.StaticChecks.*
import BitVectors.*

/**
  * Decoder for a stream where output vectors can be lost or rejected. It decodes each vector with
  * Decoder.decodePrefix from the state of the last accepted vector, and decides from the header of the vector and
  * from the number of vectors missed whether the result can be kept (bluebook section 2.1).
  */
object StreamDecoder {
  import EncDecUtils.isAllZero

  /** The most that `missed` counts: V_t is at most 15, so 16 missed vectors are never covered. */
  val NOT_SYNCHRONISED: BigInt = 16

  /**
    * What decodeInStream reads of an output vector besides I_t and M_t.
    *
    * @param vt V_t, the effective robustness level
    * @param ft f_t: q_t carries the mask
    * @param rt r_t: u_t carries the whole I_t
    * @param xtOnes number of ones of X_t
    */
  case class Header(vt: BigInt, ft: Boolean, rt: Boolean, xtOnes: BigInt)

  /**
    * Reads the header of the output vector at the start of `ot`, for vectors of F bits. It parses h_t and q_t as
    * Decoder.decodeFieldsPrefix does, up to the flag r_t.
    *
    * @return the header, or None if `ot` is not well formed up to r_t
    */
  def readHeader(f: BigInt, ot: List[Boolean]): Option[Header] = {
    require(1 <= f && f <= RunLengthEncDec.MAX_F)
    val xtSize = RunLengthEncDec.runLengthEncodingSize(ot, f)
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
              afterCt match {
                case Cons(true, _) => Some(Header(vt, false, false, xtOnes)) // d_t = 1: f_t = r_t = 0
                case Cons(false, Cons(false, Cons(rt, _))) => Some(Header(vt, false, rt, xtOnes))
                case Cons(false, Cons(true, maskAndRest)) =>
                  val maskSize = RunLengthEncDec.runLengthEncodingSize(maskAndRest, f)
                  if maskSize == -1 then None()
                  else
                    maskAndRest.splitAtIndex(maskSize)._2 match {
                      case Cons(rt, _) => Some(Header(vt, true, rt, xtOnes))
                      case Nil() => None()
                    }
                case _ => None()
              }
            }
          }
        }
      }
    }
  }

  /**
    * The state of a decoder in a stream where output vectors can be lost or rejected.
    *
    * @param st the state after the last accepted output vector, with t advanced by the vectors missed since
    * @param missed number of output vectors since the last one after which `st` was right, mask included: 0
    *               when the previous vector was such a vector, NOT_SYNCHRONISED when there was none
    */
  case class StreamDecoderState(st: DecoderState, missed: BigInt) {
    require(0 <= missed && missed <= NOT_SYNCHRONISED)
  }

  /** The state after an output vector that was lost or rejected: as in Decoder.stepWithLoss, t advances. */
  def afterMissedVector(s: StreamDecoderState): StreamDecoderState =
    StreamDecoderState(Decoder.stepWithLoss(s.st, None[List[Boolean]]())._2,
      if s.missed < NOT_SYNCHRONISED then s.missed + 1 else NOT_SYNCHRONISED)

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
      Decoder.decodePrefix(st, bits) match {
        case Some((it, next, _)) => Some((it, next))
        case None() => None()
      }
    else if EncDecUtils.isByteAligned(bits) then
      Decoder.decodePacket(st, bits) match {
        case Some((it, next, _)) => Some((it, next))
        case None() => None()
      }
    else None()
  }

  /**
    * Decodes the next output vector of a stream, from a state that may have missed vectors. A lost vector is
    * None. A received vector is decoded with decodeVector from the state of the last accepted vector, and the
    * result is kept when it is guaranteed:
    *  - r_t = 1: I_t is in the vector in full, whatever the state;
    *  - r_t = 0: the vectors missed are at most V_t.
    * Otherwise the vector is rejected and counts as missed.
    *
    * After an accepted vector the state is right, mask included, except for a vector with r_t = 1 that came after
    * more than V_t missed vectors without the mask (f_t = 0, and X_t not all ones with V_t > 0): it is accepted
    * and still counts as missed for the next ones (green book 3.3.4.2 d)).
    *
    * @param yellowBookTrailingBits the rule on the bits that follow the output vector, see decodeVector
    * @return (I_t if the vector is accepted, state for the next vector)
    */
  def decodeInStream(s: StreamDecoderState, bitsOpt: Option[List[Boolean]], yellowBookTrailingBits: Boolean): (Option[List[Boolean]], StreamDecoderState) = {
    bitsOpt match {
      case None() => (None[List[Boolean]](), afterMissedVector(s))
      case Some(bits) =>
        (decodeVector(s.st, bits, yellowBookTrailingBits), readHeader(s.st.f, bits)) match {
          case (Some((it, nextSt)), Some(header)) =>
            val withinRobustness: Boolean = s.missed <= header.vt
            if header.rt || withinRobustness then {
              val maskIsRight: Boolean =
                !header.rt || header.ft || withinRobustness || (header.vt > 0 && header.xtOnes == s.st.f)
              val missed: BigInt = if maskIsRight then BigInt(0) else afterMissedVector(s).missed
              (Some[List[Boolean]](it), StreamDecoderState(nextSt, missed))
            } else (None[List[Boolean]](), afterMissedVector(s))
          case _ => (None[List[Boolean]](), afterMissedVector(s))
        }
    }
  }

  /** Decodes the vectors of a stream one after the other with decodeInStream, threading the state. */
  def decodeTraceInStream(s: StreamDecoderState, packets: List[Option[List[Boolean]]], yellowBookTrailingBits: Boolean): (List[Option[List[Boolean]]], StreamDecoderState) = {
    decreases(packets)
    packets match {
      case Nil() => (List[Option[List[Boolean]]](), s)
      case Cons(ot, tail) =>
        val (decoded, next) = decodeInStream(s, ot, yellowBookTrailingBits)
        val (restDecoded, last) = decodeTraceInStream(next, tail, yellowBookTrailingBits)
        (Cons(decoded, restDecoded), last)
    }
  }.ensuring(res => res._1.size == packets.size)

  // --------------------------------------------------------------- PROOFS ---------------------------------------------------------------

  /**
    * readHeader on the fields of an output vector, as Encoder.assemblePacket lays them out, gives V_t, f_t and r_t.
    * `diff` is the vector whose RLE q_t carries when f_t = 1.
    */
  @ghost @inlineOnce @opaque
  def lemmaReadHeader(f: BigInt, xt: List[Boolean], yt: List[Boolean], vt: BigInt, et: List[Boolean], kt: List[Boolean], ct: List[Boolean], dt: Boolean, ft: Boolean, rt: Boolean, diff: List[Boolean], qt: List[Boolean], ut: List[Boolean]): Unit = {
    require(1 <= f && f <= RunLengthEncDec.MAX_F && xt.size == f && diff.size == f)
    require(0 <= vt && vt < 16)
    require(yt.size == hammingWeight(xt))
    require(et == (if vt == 0 || isAllZero(xt) then List[Boolean]() else if isAllZero(yt) then List(false) else List(true)))
    require(kt == (if vt == 0 || isAllZero(xt) || isAllZero(yt) then List[Boolean]() else yt))
    require(kt.isEmpty == ct.isEmpty && (ct.isEmpty || ct.size == 1))
    require(dt == (!ft && !rt))
    require(qt == (if dt then List[Boolean]() else if ft then List(true) ++ RunLengthEncDec.runLengthEncode(diff) else List(false)))
    require(dt || (!ut.isEmpty && ut.head == rt))

    val vtBits = RunLengthEncDec.encodeNBits(vt, 4, RunLengthEncDec.pow2Fast(4))
    val rle = RunLengthEncDec.runLengthEncode(xt)
    val afterHt = qt ++ ut
    val afterCt = List(dt) ++ afterHt
    val afterKt = ct ++ afterCt
    val afterEt = kt ++ afterKt
    val afterVt = et ++ afterEt
    val afterXt = vtBits ++ afterVt
    val ot = rle ++ afterXt

    RunLengthEncDec.lemmaRunLengthEncodingSizeCorrectWithSuffix(xt, afterXt)
    ListUtils.lemmaSplitAtIndexConcatSize(rle, afterXt, rle.size)
    RunLengthEncDec.lemmarunLengthEncodeRoundTrip(xt)

    assert(vtBits.size == 4)
    ListUtils.lemmaSplitAtIndexConcatSize(vtBits, afterVt, 4)
    RunLengthEncDec.lemmaEncodeNBitsDecodeNBitsRoundTrip(vt, 4, RunLengthEncDec.pow2Fast(4), vtBits)
    assert(RunLengthEncDec.decodeNBits(vtBits) == vt)

    val etSize: BigInt = if vt == 0 || isAllZero(xt) then 0 else 1
    assert(et.size == etSize)
    ListUtils.lemmaSplitAtIndexConcatSize(et, afterEt, etSize)

    val ktSize: BigInt = if et == List(true) then hammingWeight(xt) else 0
    assert(kt.size == ktSize)
    ListUtils.lemmaSplitAtIndexConcatSize(kt, afterKt, ktSize)

    val ctSize: BigInt = if kt.isEmpty then 0 else 1
    assert(ct.size == ctSize)
    ListUtils.lemmaSplitAtIndexConcatSize(ct, afterCt, ctSize)
    assert(afterCt.head == dt && afterCt.tail == afterHt)

    if !dt then {
      if ft then {
        val diffEncoded = RunLengthEncDec.runLengthEncode(diff)
        assert(afterHt.head == true && afterHt.tail == diffEncoded ++ ut)
        RunLengthEncDec.lemmaRunLengthEncodingSizeCorrectWithSuffix(diff, ut)
        ListUtils.lemmaSplitAtIndexConcatSize(diffEncoded, ut, diffEncoded.size)
      } else {
        assert(afterHt.head == false && afterHt.tail == ut)
      }
    }
  }.ensuring(_ => {
    val rle = RunLengthEncDec.runLengthEncode(xt)
    val vtBits = RunLengthEncDec.encodeNBits(vt, 4, RunLengthEncDec.pow2Fast(4))
    readHeader(f, rle ++ (vtBits ++ (et ++ (kt ++ (ct ++ (List(dt) ++ (qt ++ ut))))))) match {
      case Some(header) => header.vt == vt && header.ft == ft && header.rt == rt
      case None() => false
    }
  })

  /** readHeader on an output vector of the encoder gives its V_t, f_t and r_t. */
  @ghost @inlineOnce @opaque
  def lemmaReadHeaderOfOutputVector(params: EncoderState, it: List[Boolean], pt: Boolean, ft: Boolean, rt: Boolean, robustnessT: BigInt): Unit = {
    require(params.f == it.size)
    require(0 <= robustnessT && robustnessT <= EncDecUtils.MAX_R)
    params.lemmaInvariant()
    val f = params.f

    val (bt, mt) = Encoder.updateMaskAndBuild(params, it, pt)
    val dvect = Encoder.updateChangeVector(params, mt)
    val ds = params.dts.take(robustnessT)
    ListSpecs.contentSubsetPreservesForall(params.dts, ds, (dv: List[Boolean]) => dv.size == f)
    ListSpecs.listAppendValidProp(List(dvect), ds, (dv: List[Boolean]) => dv.size == f)
    assert((ds ++ List(dvect)).forall(dv => dv.size == f))
    val xt: List[Boolean] = or(f, ds ++ List(dvect)).reverse
    val yt: List[Boolean] = RunLengthEncDec.bitExtractionFunction(not(mt).reverse, xt)
    val vt: BigInt = Encoder.compVt(params, robustnessT)
    assert(vt + 1 <= params.pts.size + 1 || params.pts.size == params.t)
    val et: List[Boolean] = if vt == 0 || isAllZero(xt) then List[Boolean]() else if isAllZero(yt) && vt > 0 && !isAllZero(xt) then List(false) else List(true)
    val kt: List[Boolean] = if vt == 0 || isAllZero(xt) || isAllZero(yt) then List[Boolean]() else yt
    val ct: List[Boolean] = if kt.isEmpty then List[Boolean]() else if !kt.isEmpty && !params.ptSetMoreThanOnceInHistory(pt, vt + 1) then List(false) else List(true)
    val dt: Boolean = Encoder.compDt(ft, rt)
    val rle = RunLengthEncDec.runLengthEncode(xt)
    val vtBits = RunLengthEncDec.encodeNBits(vt, 4, RunLengthEncDec.pow2Fast(4))
    val ht: List[Boolean] = rle ++ vtBits ++ et ++ kt ++ ct ++ List(dt)
    val diff: List[Boolean] = xor(mt, leftShift(mt)).reverse
    val qt: List[Boolean] =
      if dt then
        List[Boolean]()
      else if ft then
        List(true) ++ RunLengthEncDec.runLengthEncode(diff)
      else
        List(false)
    val ut: List[Boolean] =
      if dt && ct == List(true) then
        RunLengthEncDec.bitExtractionFunction(it, or(xt.reverse, mt))
      else if dt && ct != List(true) then
        RunLengthEncDec.bitExtractionFunction(it, mt)
      else if rt then
        List(true) ++ RunLengthEncDec.countEncode(f) ++ it
      else if !rt && ft && ct == List(true) then
        List(false) ++ RunLengthEncDec.bitExtractionFunction(it, or(xt.reverse, mt))
      else
        List(false) ++ RunLengthEncDec.bitExtractionFunction(it, mt)
    assert(Encoder.outputVector(params, it, pt, ft, rt, robustnessT) == (ht ++ qt ++ ut, bt, mt, dvect))

    RunLengthEncDec.lemmaBitExtractionSize(not(mt).reverse, xt)
    lemmaReadHeader(f, xt, yt, vt, et, kt, ct, dt, ft, rt, diff, qt, ut)
    ListUtils.lemmaPacketAssoc(rle, vtBits, et, kt, ct, List(dt), qt, ut)
  }.ensuring(_ =>
    readHeader(params.f, Encoder.outputVector(params, it, pt, ft, rt, robustnessT)._1) match {
      case Some(header) => header.vt == Encoder.compVt(params, robustnessT) && header.ft == ft && header.rt == rt
      case None() => false
    }
  )

  /**
    * Induction over the trace, as RobustnessProof.lemmaRoundTripAfterLosses: the stream decoder holds the stale
    * (sI, sM) of a vector k steps back and has counted k missed vectors; every vector of the trace but the last
    * one is lost.
    */
  @ghost @inlineOnce @opaque
  def lemmaStreamRoundTripAfterLosses(cs: EncoderState, sI: List[Boolean], sM: List[Boolean], k: BigInt, t0: BigInt, trace: List[List[Boolean]], traceWithLoss: List[Option[List[Boolean]]], ptTrace: List[Boolean], ftTrace: List[Boolean], rtTrace: List[Boolean], robustnessTTrace: List[BigInt]): Unit = {
    require(trace.size == ptTrace.size && trace.size == ftTrace.size && trace.size == rtTrace.size && trace.size == robustnessTTrace.size)
    require(trace.forall(it => it.size == cs.f))
    require(Encoder.paramsTraceValid(cs.t, ftTrace, rtTrace, robustnessTTrace))
    require(trace.size >= 1 && traceWithLoss.size == trace.size)
    require(traceWithLoss.init.forall(_.isEmpty))
    require(traceWithLoss.last == Some(Encoder.encodeTrace(cs, trace, ptTrace, ftTrace, rtTrace, robustnessTTrace)._1.last))
    require(0 <= k && k + trace.size - 1 <= robustnessTTrace.last)
    require(sI.size == cs.f && sM.size == cs.f)
    require(k == 0 ==> (sI == cs.itMinusOne && sM == cs.mtMinusOne))
    require(t0 == cs.t - k)
    require(t0 > 0 ==> RobustnessProof.lossInvariant(cs, sI, sM, k))
    // Witness: the first packet of a stream of 1-bit vectors (f_t = r_t = 1), which is not lost.
    requireWitness({
      val cs = EncoderState(0, 1, List(false), Nil[Boolean](), List(false), List(false), List(false), Nil[List[Boolean]]())
      val trace = List(List(false))
      val ones = List(true)
      val rs = List(BigInt(0))
      val encoded = Encoder.encodeTrace(cs, trace, ones, ones, ones, rs)._1
      lemmaStreamRoundTripAfterLosses(cs, cs.itMinusOne, cs.mtMinusOne, 0, 0, trace, List(Some(encoded.last)), ones, ones, ones, rs)
    })
    decreases(trace)
    cs.lemmaInvariant()
    // k is at most the last R_t, which is at most MAX_R
    RobustnessProof.lemmaParamsTraceValidLast(cs.t, ftTrace, rtTrace, robustnessTTrace)
    assert(k <= EncDecUtils.MAX_R)
    val st = DecoderState(cs.t, cs.f, sI, sM)
    val s = StreamDecoderState(st, k)
    val it = trace.head
    val (pt, ft, rt, r) = (ptTrace.head, ftTrace.head, rtTrace.head, robustnessTTrace.head)
    val (ot, cs2) = Encoder.step(cs, it, pt, ft, rt, r)
    trace match {
      case Cons(_, Nil()) =>
        if k == 0 then {
          assert(st == DecoderState.decoderView(cs))
          RoundTripProof.lemmaDecodeOutputVector(cs, it, pt, ft, rt, r)
        } else {
          assert(t0 > 0 || (ft && rt))
          RobustnessProof.lemmaDecodeOutputVectorStale(cs, sI, sM, k, it, pt, ft, rt, r)
        }
        val next = DecoderState.decoderView(cs2)
        assert(Decoder.stepWithLoss(st, Some(ot)) == (Some(it), next))
        assert(Decoder.step(st, ot) == (Some[List[Boolean]](it), next))
        // decodePrefix on the vector alone is Decoder.step
        Decoder.theoremDecodePrefixEquivalent(st, ot, Nil[Boolean](), it, next)
        ListSpecs.rightUnitAppend(ot)
        assert(Decoder.decodePrefix(st, ot) == Some((it, next, Nil[Boolean]())))
        // the vector announces V_t >= R_t >= k
        lemmaReadHeaderOfOutputVector(cs, it, pt, ft, rt, r)
        assert(k <= Encoder.compVt(cs, r))
        assert(decodeInStream(s, Some(ot), true) == (Some[List[Boolean]](it), StreamDecoderState(next, 0)))
      case Cons(_, tl) =>
        if t0 > 0 then RobustnessProof.lemmaLossInvariantStep(cs, sI, sM, k, it, pt, ft, rt, r)
        assert(decodeInStream(s, None[List[Boolean]](), true) == (None[List[Boolean]](), StreamDecoderState(DecoderState(cs2.t, cs2.f, sI, sM), k + 1)))
        lemmaStreamRoundTripAfterLosses(cs2, sI, sM, k + 1, t0, tl, traceWithLoss.tail, ptTrace.tail, ftTrace.tail, rtTrace.tail, robustnessTTrace.tail)
    }
  }.ensuring(_ => {
    val (_, finalCs) = Encoder.encodeTrace(cs, trace, ptTrace, ftTrace, rtTrace, robustnessTTrace)
    val (decoded, last) = decodeTraceInStream(StreamDecoderState(DecoderState(cs.t, cs.f, sI, sM), k), traceWithLoss, true)
    decoded.init.forall(_.isEmpty) && decoded.last == Some(trace.last) && last == StreamDecoderState(DecoderState.decoderView(finalCs), 0)
  })

  /**
    * Round trip across a loss for the stream decoder: it is in sync with the encoder before the trace, every
    * vector of the trace but the last one is lost, and the number of lost vectors is at most the robustness level
    * R_t of the last one. Then decodeInStream accepts the last vector, returns its input vector, and is back in
    * sync with the encoder with no vector counted as missed.
    *
    * The vectors are given alone, with nothing after them, and decoded with the yellow book rule on trailing
    * bits (Decoder.decodePrefix); the strict rule, on vectors with their padding, has no theorem yet.
    *
    * It is RobustnessProof.theoremRoundTripWithLosses for the decoder that decides by itself, from V_t and the
    * number of vectors it missed, whether to keep what it decodes. The hypothesis is on R_t, as in that theorem:
    * the acceptance of a vector after more than R_t and at most V_t missed vectors is not covered.
    */
  @ghost @inlineOnce @opaque
  def theoremStreamRoundTripWithLosses(encoderStateBefore: EncoderState, trace: List[List[Boolean]], encodedTrace: List[List[Boolean]], traceWithLoss: List[Option[List[Boolean]]], ptTrace: List[Boolean], ftTrace: List[Boolean], rtTrace: List[Boolean], robustnessTTrace: List[BigInt]): Unit = {
    require(trace.size == ptTrace.size && trace.size == ftTrace.size && trace.size == rtTrace.size && trace.size == robustnessTTrace.size)
    require(Encoder.paramsTraceValid(encoderStateBefore.t, ftTrace, rtTrace, robustnessTTrace))
    require(trace.forall(it => it.size == encoderStateBefore.f))
    require(encodedTrace == Encoder.encodeTrace(encoderStateBefore, trace, ptTrace, ftTrace, rtTrace, robustnessTTrace)._1)
    require(traceWithLoss.size == trace.size)
    require(RobustnessProof.validTraceAroundLoss(encoderStateBefore, trace, encodedTrace, traceWithLoss, ptTrace, ftTrace, rtTrace, robustnessTTrace))
    // Witness: the first packet of a stream of 1-bit vectors (f_t = r_t = 1), which is not lost.
    requireWitness({
      val cs = EncoderState(0, 1, List(false), Nil[Boolean](), List(false), List(false), List(false), Nil[List[Boolean]]())
      val trace = List(List(false))
      val ones = List(true)
      val rs = List(BigInt(0))
      val encoded = Encoder.encodeTrace(cs, trace, ones, ones, ones, rs)._1
      theoremStreamRoundTripWithLosses(cs, trace, encoded, List(Some(encoded.last)), ones, ones, ones, rs)
    })
    val cs = encoderStateBefore
    cs.lemmaInvariant()
    if cs.t > 0 then {
      RobustnessProof.lemmaFillFalseIsAllZero(cs.f)
      RobustnessProof.lemmaEqualWhereSelectIsZeroRefl(cs.mtMinusOne, RobustnessProof.orAll(cs.f, cs.dts.take(0)))
      RobustnessProof.lemmaInvBitsInit(cs.itMinusOne, cs.mtMinusOne, cs.btMinusOne, RobustnessProof.orAll(cs.f, cs.dts.take(0)), cs.pts.take(0).count(EncDecUtils.isTrue))
      assert(RobustnessProof.lossInvariant(cs, cs.itMinusOne, cs.mtMinusOne, 0))
    }
    lemmaStreamRoundTripAfterLosses(cs, cs.itMinusOne, cs.mtMinusOne, 0, cs.t, trace, traceWithLoss, ptTrace, ftTrace, rtTrace, robustnessTTrace)
  }.ensuring(_ => {
    val (_, finalCs) = Encoder.encodeTrace(encoderStateBefore, trace, ptTrace, ftTrace, rtTrace, robustnessTTrace)
    val (decoded, last) = decodeTraceInStream(StreamDecoderState(DecoderState.decoderView(encoderStateBefore), 0), traceWithLoss, true)
    decoded.size == trace.size &&
    decoded.init.forall(_.isEmpty) &&
    decoded.last == Some(trace.last) &&
    last == StreamDecoderState(DecoderState.decoderView(finalCs), 0)
  })
}
