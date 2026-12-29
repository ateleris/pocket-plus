package pocket.specification

import stainless.lang.{BooleanDecorations, None, Option, Some, decreases, requireWitness}
import stainless.annotation.{ghost, inlineOnce, opaque}
import stainless.collection.{Cons, List, ListSpecs, Nil}
import stainless.lang.StaticChecks.{Ensuring, assert, require}
import BitVectors.*
import EncDecUtils.{MAX_R, isAllZero}
import RobustnessProof.*
import RoundTripProof.*

/**
  * Round trip of a whole stream. The theorems of RobustnessProof start from a decoder in sync with the encoder.
  * A real decoder only knows F: it does not have the initial mask M_0, and the first packets can be lost. The first
  * packet it receives puts it in sync, since f_t = r_t = 1 while t <= R_t (bluebook 3.3.2 c) and d)), so the packet
  * carries M_t and I_t in full.
  */
object SynchronizationProof {

  /**
    * Round trip of a stream from its start, with losses: the encoder is at t = 0 with any initial mask, and the
    * decoder is in any state for the same F, not synchronised. If every loss of the trace is within the robustness
    * (validTraceWithLoss, which allows R_t lost packets at the start), the decoder reconstructs the input vector of
    * every packet it receives, and ends in sync with the encoder.
    */
  @ghost @inlineOnce @opaque
  def theoremRoundTripFromStart(cs: EncoderState, ds: DecoderState, trace: List[List[Boolean]], traceWithLoss: List[Option[List[Boolean]]],
                                ptTrace: List[Boolean], ftTrace: List[Boolean], rtTrace: List[Boolean], robustnessTTrace: List[BigInt]): Unit = {
    require(cs.t == 0 && ds.t == 0 && ds.f == cs.f && !trace.isEmpty)
    require(trace.size == ptTrace.size && trace.size == ftTrace.size && trace.size == rtTrace.size && trace.size == robustnessTTrace.size)
    require(Encoder.paramsTraceValid(cs.t, ftTrace, rtTrace, robustnessTTrace))
    require(trace.forall(it => it.size == cs.f))
    require(traceWithLoss.size == trace.size)
    require(validTraceWithLoss(cs, trace, Encoder.encodeTrace(cs, trace, ptTrace, ftTrace, rtTrace, robustnessTTrace)._1,
      traceWithLoss, ptTrace, ftTrace, rtTrace, robustnessTTrace))
    // Witness: the first packet of a stream of 1-bit vectors, which is not lost.
    requireWitness({
      val cs = EncoderState(0, 1, List(false), Nil[Boolean](), List(false), List(false), List(false), Nil[List[Boolean]]())
      val trace = List(List(false))
      val ones = List(true)
      val rs = List(BigInt(0))
      val packet = Encoder.encodeTrace(cs, trace, ones, ones, ones, rs)._1.head
      theoremRoundTripFromStart(cs, DecoderState(0, 1, List(true), List(true)), trace, List(Some(packet)), ones, ones, ones, rs)
    })
    val encoded = Encoder.encodeTrace(cs, trace, ptTrace, ftTrace, rtTrace, robustnessTTrace)._1
    val n = leadingLosses(traceWithLoss) + 1
    lemmaEncodeTraceSplit(cs, trace, ptTrace, ftTrace, rtTrace, robustnessTTrace, n)
    val (firstPackets, midCs) = Encoder.encodeTrace(cs, trace.take(n), ptTrace.take(n), ftTrace.take(n), rtTrace.take(n), robustnessTTrace.take(n))
    lemmaFirstReceived(cs, trace, encoded, traceWithLoss, ptTrace, ftTrace, rtTrace, robustnessTTrace)
    lemmaRoundTripAfterLeadingLosses(cs, ds, trace.take(n), traceWithLoss.take(n), ptTrace.take(n), ftTrace.take(n), rtTrace.take(n), robustnessTTrace.take(n))
    theoremRoundTripTraceWithLosses(midCs, trace.drop(n), encoded.drop(n), traceWithLoss.drop(n), ptTrace.drop(n), ftTrace.drop(n), rtTrace.drop(n), robustnessTTrace.drop(n))

    val start = Decoder.DecoderStateWithLoss(ds, Decoder.NOT_SYNCHRONISED)
    val decoded = Decoder.decodeTraceWithLoss(start, traceWithLoss, true)._1
    lemmaDecodeTraceSplit(start, traceWithLoss, n)
    lemmaDecodedAroundLoss(trace.take(n), traceWithLoss.take(n), decoded.take(n))
    lemmaDecodedExceptLostSplit(trace, traceWithLoss, decoded, n)
  }.ensuring(_ => {
    val (_, finalCs) = Encoder.encodeTrace(cs, trace, ptTrace, ftTrace, rtTrace, robustnessTTrace)
    val (decoded, finalDs) = Decoder.decodeTraceWithLoss(Decoder.DecoderStateWithLoss(ds, Decoder.NOT_SYNCHRONISED), traceWithLoss, true)
    decodedExceptLost(trace, traceWithLoss, decoded) &&
    finalDs == Decoder.DecoderStateWithLoss(DecoderState.decoderView(finalCs), 0)
  })

  /** At t = 0, the lost packets and the first one received are a trace around a loss, and the latter has f_t = r_t = 1. */
  @ghost @inlineOnce @opaque
  def lemmaFirstReceived(cs: EncoderState, trace: List[List[Boolean]], encodedTrace: List[List[Boolean]], traceWithLoss: List[Option[List[Boolean]]],
                         ptTrace: List[Boolean], ftTrace: List[Boolean], rtTrace: List[Boolean], robustnessTTrace: List[BigInt]): Unit = {
    require(cs.t == 0 && !trace.isEmpty)
    require(trace.size == ptTrace.size && trace.size == ftTrace.size && trace.size == rtTrace.size && trace.size == robustnessTTrace.size)
    require(Encoder.paramsTraceValid(cs.t, ftTrace, rtTrace, robustnessTTrace))
    require(trace.forall(it => it.size == cs.f))
    require(encodedTrace == Encoder.encodeTrace(cs, trace, ptTrace, ftTrace, rtTrace, robustnessTTrace)._1)
    require(traceWithLoss.size == trace.size)
    require(validTraceWithLoss(cs, trace, encodedTrace, traceWithLoss, ptTrace, ftTrace, rtTrace, robustnessTTrace))
    requireWitness({
      val cs = EncoderState(0, 1, List(false), Nil[Boolean](), List(false), List(false), List(false), Nil[List[Boolean]]())
      val trace = List(List(false))
      val ones = List(true)
      val rs = List(BigInt(0))
      val encoded = Encoder.encodeTrace(cs, trace, ones, ones, ones, rs)._1
      lemmaFirstReceived(cs, trace, encoded, List(Some(encoded.head)), ones, ones, ones, rs)
    })
    val n = leadingLosses(traceWithLoss) + 1
    assert(n <= trace.size)
    lemmaEncodeTraceSplit(cs, trace, ptTrace, ftTrace, rtTrace, robustnessTTrace, n)
    lemmaLastFlags(cs.t, ftTrace.take(n), rtTrace.take(n), robustnessTTrace.take(n))
  }.ensuring(_ => {
    val n = leadingLosses(traceWithLoss) + 1
    lemmaEncodeTraceSplit(cs, trace, ptTrace, ftTrace, rtTrace, robustnessTTrace, n)
    val (packets, midCs) = Encoder.encodeTrace(cs, trace.take(n), ptTrace.take(n), ftTrace.take(n), rtTrace.take(n), robustnessTTrace.take(n))
    1 <= n && n <= trace.size &&
    allUndefinedExceptLast(traceWithLoss.take(n)) && traceWithLoss.take(n).last == Some(packets.last) &&
    ftTrace.take(n).last && rtTrace.take(n).last &&
    validTraceWithLoss(midCs, trace.drop(n), encodedTrace.drop(n), traceWithLoss.drop(n), ptTrace.drop(n), ftTrace.drop(n), rtTrace.drop(n), robustnessTTrace.drop(n))
  })

  /** The flags of the last step of a valid trace: f_t = r_t = 1 if t <= R_t. */
  @ghost @inlineOnce @opaque
  def lemmaLastFlags(t: BigInt, ftTrace: List[Boolean], rtTrace: List[Boolean], robustnessTTrace: List[BigInt]): Unit = {
    require(!ftTrace.isEmpty && ftTrace.size == rtTrace.size && ftTrace.size == robustnessTTrace.size)
    require(Encoder.paramsTraceValid(t, ftTrace, rtTrace, robustnessTTrace))
    decreases(ftTrace)
    if ftTrace.size > 1 then lemmaLastFlags(t + 1, ftTrace.tail, rtTrace.tail, robustnessTTrace.tail)
  }.ensuring(_ => t + ftTrace.size - 1 <= robustnessTTrace.last ==> (ftTrace.last && rtTrace.last))

  /** The decoder is not synchronised, and only receives the last packet, which has f_t = r_t = 1: it is then in sync. */
  @ghost @inlineOnce @opaque
  def lemmaRoundTripAfterLeadingLosses(cs: EncoderState, ds: DecoderState, trace: List[List[Boolean]], traceWithLoss: List[Option[List[Boolean]]],
                                       ptTrace: List[Boolean], ftTrace: List[Boolean], rtTrace: List[Boolean], robustnessTTrace: List[BigInt]): Unit = {
    require(ds.t == cs.t && ds.f == cs.f && !trace.isEmpty)
    require(trace.size == ptTrace.size && trace.size == ftTrace.size && trace.size == rtTrace.size && trace.size == robustnessTTrace.size)
    require(Encoder.paramsTraceValid(cs.t, ftTrace, rtTrace, robustnessTTrace))
    require(trace.forall(it => it.size == cs.f))
    require(traceWithLoss.size == trace.size && allUndefinedExceptLast(traceWithLoss))
    require(traceWithLoss.last == Some(Encoder.encodeTrace(cs, trace, ptTrace, ftTrace, rtTrace, robustnessTTrace)._1.last))
    require(ftTrace.last && rtTrace.last)
    requireWitness({
      val cs = EncoderState(0, 1, List(false), Nil[Boolean](), List(false), List(false), List(false), Nil[List[Boolean]]())
      val trace = List(List(false))
      val ones = List(true)
      val rs = List(BigInt(0))
      val packet = Encoder.encodeTrace(cs, trace, ones, ones, ones, rs)._1.last
      lemmaRoundTripAfterLeadingLosses(cs, DecoderState(0, 1, List(true), List(true)), trace, List(Some(packet)), ones, ones, ones, rs)
    })
    decreases(trace)
    trace match {
      case Cons(it, Nil()) =>
        lemmaSynchronisingPacket(cs, ds.itMinusOne, ds.mtMinusOne, it, ptTrace.head, robustnessTTrace.head)
      case Cons(it, tl) =>
        val next = Encoder.step(cs, it, ptTrace.head, ftTrace.head, rtTrace.head, robustnessTTrace.head)._2
        lemmaRoundTripAfterLeadingLosses(next, DecoderState(ds.t + 1, ds.f, ds.itMinusOne, ds.mtMinusOne), tl, traceWithLoss.tail,
          ptTrace.tail, ftTrace.tail, rtTrace.tail, robustnessTTrace.tail)
    }
  }.ensuring(_ => {
    val (_, finalCs) = Encoder.encodeTrace(cs, trace, ptTrace, ftTrace, rtTrace, robustnessTTrace)
    val (decoded, last) = Decoder.decodeTraceWithLoss(Decoder.DecoderStateWithLoss(ds, Decoder.NOT_SYNCHRONISED), traceWithLoss, true)
    decoded.size == trace.size && decoded.init.forall(_.isEmpty) && decoded.last == Some(trace.last) &&
    last == Decoder.DecoderStateWithLoss(DecoderState.decoderView(finalCs), 0)
  })

  /** An output vector with f_t = r_t = 1 puts a decoder that is not synchronised in sync, whatever its I and M. */
  @ghost @inlineOnce @opaque
  def lemmaSynchronisingPacket(cs: EncoderState, sI: List[Boolean], sM: List[Boolean], it: List[Boolean], pt: Boolean, robustnessT: BigInt): Unit = {
    require(it.size == cs.f && sI.size == cs.f && sM.size == cs.f && 0 <= robustnessT && robustnessT <= MAX_R)
    val st = DecoderState(cs.t, cs.f, sI, sM)
    val (ot, cs2) = Encoder.step(cs, it, pt, true, true, robustnessT)
    val next = DecoderState.decoderView(cs2)
    lemmaDecodeOutputVectorStale(cs, sI, sM, 0, it, pt, true, true, robustnessT)
    assert(Decoder.step(st, ot) == (Some[List[Boolean]](it), next))
    Decoder.theoremDecodePrefixEquivalent(st, ot, Nil[Boolean](), it, next)
    ListSpecs.rightUnitAppend(ot)
    assert(Decoder.decodePrefix(st, ot) == Some((it, next, Nil[Boolean]())))
    lemmaHeaderFromAnyMask(cs, sM, it, pt, robustnessT)
  }.ensuring(_ => {
    val (ot, cs2) = Encoder.step(cs, it, pt, true, true, robustnessT)
    Decoder.stepWithLoss(Decoder.DecoderStateWithLoss(DecoderState(cs.t, cs.f, sI, sM), Decoder.NOT_SYNCHRONISED), Some(ot), true) ==
      (Some[List[Boolean]](it), Decoder.DecoderStateWithLoss(DecoderState.decoderView(cs2), 0))
  })

  /** From any mask sM, the header of such a vector gives the values of M_t at the positions of X_t, if V_t > 0. */
  @ghost @inlineOnce @opaque
  def lemmaHeaderFromAnyMask(params: EncoderState, sM: List[Boolean], it: List[Boolean], pt: Boolean, robustnessT: BigInt): Unit = {
    require(params.f == it.size && sM.size == params.f && 0 <= robustnessT && robustnessT <= MAX_R)
    params.lemmaInvariant()
    val f = params.f
    val (bt, mt) = Encoder.updateMaskAndBuild(params, it, pt)
    val dvect = Encoder.updateChangeVector(params, mt)
    val ds = params.dts.take(robustnessT)
    ListSpecs.contentSubsetPreservesForall(params.dts, ds, (dv: List[Boolean]) => dv.size == f)
    ListSpecs.listAppendValidProp(List(dvect), ds, (dv: List[Boolean]) => dv.size == f)
    val xt: List[Boolean] = or(f, ds ++ List(dvect)).reverse
    val yt: List[Boolean] = RunLengthEncDec.bitExtractionFunction(not(mt).reverse, xt)
    val vt: BigInt = Encoder.compVt(params, robustnessT)
    assert(vt + 1 <= params.pts.size + 1 || params.pts.size == params.t)
    val et: List[Boolean] = if vt == 0 || isAllZero(xt) then List[Boolean]() else if isAllZero(yt) && vt > 0 && !isAllZero(xt) then List(false) else List(true)
    val kt: List[Boolean] = if vt == 0 || isAllZero(xt) || isAllZero(yt) then List[Boolean]() else yt
    val ct: List[Boolean] = if kt.isEmpty then List[Boolean]() else if !kt.isEmpty && !params.ptSetMoreThanOnceInHistory(pt, vt + 1) then List(false) else List(true)
    val rle = RunLengthEncDec.runLengthEncode(xt)
    val vtBits = RunLengthEncDec.encodeNBits(vt, 4, RunLengthEncDec.pow2Fast(4))
    val diff: List[Boolean] = xor(mt, leftShift(mt)).reverse
    val qt: List[Boolean] = List(true) ++ RunLengthEncDec.runLengthEncode(diff)
    val ut: List[Boolean] = List(true) ++ RunLengthEncDec.countEncode(f) ++ it
    val ht: List[Boolean] = rle ++ vtBits ++ et ++ kt ++ ct ++ List(false)
    assert(Encoder.outputVector(params, it, pt, true, true, robustnessT) == (ht ++ qt ++ ut, bt, mt, dvect))

    RunLengthEncDec.lemmaBitExtractionSize(not(mt).reverse, xt)
    lemmaReadHeader(f, sM, xt, yt, vt, et, kt, ct, false, true, true, diff, qt, ut)
    ListUtils.lemmaPacketAssoc(rle, vtBits, et, kt, ct, List(false), qt, ut)
    lemmaMaskAtChanges(mt, sM, xt)
    if isAllZero(xt) then {
      lemmaIsAllZeroReverse(xt)
      lemmaDifferNowhere(xor(sM, xt.reverse), mt, xt.reverse)
    }
  }.ensuring(_ => {
    val res = Encoder.outputVector(params, it, pt, true, true, robustnessT)
    Decoder.readHeader(params.f, sM, res._1) match {
      case Some(header) =>
        header.ft && header.rt && header.vt <= 15 &&
        (header.vt > 0 ==> !differWhereSelectIsOne(header.maskFromHt, res._3, header.changed))
      case None() => false
    }
  })

  /** The mask that h_t gives from any mask sM is M_t at the positions of X_t: the bits of Y_t replace those of sM. */
  @ghost @inlineOnce @opaque
  def lemmaMaskAtChanges(mt: List[Boolean], sM: List[Boolean], xt: List[Boolean]): Unit = {
    require(mt.size == xt.size && sM.size == xt.size)
    val inverted = not(mt).reverse
    val yt = RunLengthEncDec.bitExtractionFunction(inverted, xt)
    RunLengthEncDec.lemmaBitExtractionSize(inverted, xt)
    lemmaEqualWhereSelectIsZeroRefl(inverted, xt)
    RunLengthEncDec.lemmaBitInsertionExtraction(inverted, inverted, xt)
    lemmaInsertionIgnoresBase(not(sM).reverse, inverted, xt, yt.reverse)
    val inserted = RunLengthEncDec.bitInsertionFunction(not(sM).reverse, xt, yt)
    assert(equalWhereSelectIsZero(inserted, inverted, not(xt)))
    lemmaEqualWhereSelectIsZeroNot(inserted, inverted, not(xt))
    lemmaEqualWhereSelectIsZeroReverse(not(inserted), not(inverted), not(xt))
    lemmaNotReverseNotReverse(mt)
    lemmaNotReverse(xt)
    lemmaDifferNowhereOutside(not(inserted).reverse, mt, xt.reverse)
  }.ensuring(_ => {
    RunLengthEncDec.lemmaBitExtractionSize(not(mt).reverse, xt)
    val yt = RunLengthEncDec.bitExtractionFunction(not(mt).reverse, xt)
    !differWhereSelectIsOne(not(RunLengthEncDec.bitInsertionFunction(not(sM).reverse, xt, yt)).reverse, mt, xt.reverse)
  })

  /** Where the selector is one, an insertion gives the inserted bits, whatever the base. */
  @ghost @inlineOnce @opaque
  def lemmaInsertionIgnoresBase(a: List[Boolean], b: List[Boolean], selector: List[Boolean], bits: List[Boolean]): Unit = {
    require(a.size == selector.size && b.size == selector.size && bits.size == hammingWeight(selector))
    decreases(selector)
    selector match {
      case Nil() => ()
      case Cons(sh, stl) => lemmaInsertionIgnoresBase(a.tail, b.tail, stl, if sh then bits.tail else bits)
    }
  }.ensuring(_ => equalWhereSelectIsZero(RunLengthEncDec.bitInsertionMsbFirst(a, selector, bits),
    RunLengthEncDec.bitInsertionMsbFirst(b, selector, bits), not(selector)))

  @ghost @inlineOnce @opaque
  def lemmaDifferNowhereOutside(a: List[Boolean], b: List[Boolean], selector: List[Boolean]): Unit = {
    require(a.size == selector.size && b.size == selector.size)
    require(equalWhereSelectIsZero(a, b, not(selector)))
    decreases(selector)
    selector match {
      case Nil() => ()
      case Cons(_, stl) => lemmaDifferNowhereOutside(a.tail, b.tail, stl)
    }
  }.ensuring(_ => !differWhereSelectIsOne(a, b, selector))

  @ghost @inlineOnce @opaque
  def lemmaDifferNowhere(a: List[Boolean], b: List[Boolean], selector: List[Boolean]): Unit = {
    require(a.size == selector.size && b.size == selector.size && isAllZero(selector))
    decreases(selector)
    selector match {
      case Nil() => ()
      case Cons(_, stl) => lemmaDifferNowhere(a.tail, b.tail, stl)
    }
  }.ensuring(_ => !differWhereSelectIsOne(a, b, selector))
}
