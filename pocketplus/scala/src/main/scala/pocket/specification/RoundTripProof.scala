package pocket.specification

import stainless.lang.{ghost => ghostExpr, Option, None, Some, *}
import stainless.annotation.*
import stainless.collection.*
import stainless.lang.StaticChecks.*
import BitVectors.*

object RoundTripProof {
  import EncDecUtils.{isAllZero, MAX_R}
  import DecoderState.decoderView

    // --------------------------------------------------------------------- MAIN ROUND TRIP THEOREMS --------------------------------------------------------------------------------
  /**
    * This theorem states that for any valid encoder state and input vector, if we encode the input vector using the encoder and then decode the resulting output vector
    * using the decoder, we will recover the original input vector. This is a fundamental property of the encoding and decoding process, 
    * ensuring that no information is lost during compression and decompression.
    * The state the decoder uses is the decoder view of the encoder's state, which corresponds to a synchronized state between the encoder and decoder.
    * 
    * Synchronization of the states is shown in another theorem.
    *
    * @return
    */
  @ghost @inlineOnce @opaque
  def mainRoundTripTheorem(encoderState: EncoderState, it: List[Boolean], pt: Boolean, ft: Boolean, rt: Boolean, robustnessT: BigInt): Unit = {
    require(encoderState.f == it.size)
    require(0 <= robustnessT && robustnessT <= MAX_R) 
    require(encoderState.t > robustnessT || (ft && rt))
    val (ot, nextCs) = Encoder.step(encoderState, it, pt, ft, rt, robustnessT)
    val decoderState = DecoderState.decoderView(encoderState)
    val (decodedItOpt, nextDecoderState) = Decoder.step(decoderState, Some(ot))

    lemmaDecodeOutputVector(encoderState, it, pt, ft, rt, robustnessT)
    assert(Decoder.decodeOutputVector(decoderState, ot).isDefined)
    val (encodedIt, encodedBt, encodedMt, encodedDt) = Encoder.outputVector(encoderState, it, pt, ft, rt, robustnessT)
    assert(Decoder.decodeOutputVector(decoderState, ot).get._1 == it)
    assert(Decoder.decodeOutputVector(decoderState, ot).get._2 == encodedMt)
    assert(Decoder.decodeOutputVector(decoderState, ot).get._1.size == encoderState.f)

    assert(decodedItOpt.isDefined)
    assert(decodedItOpt.get == it)
    assert(nextDecoderState.t == nextCs.t && nextDecoderState.f == nextCs.f && nextDecoderState.itMinusOne == it && nextDecoderState.mtMinusOne == nextCs.mtMinusOne)
  }.ensuring(_ => {
    val (ot, nextCs) = Encoder.step(encoderState, it, pt, ft, rt, robustnessT)
    val decoded = Decoder.step(DecoderState.decoderView(encoderState), Some(ot)) 
    decoded._1.isDefined && decoded._1.get == it
  })


  @ghost @inlineOnce @opaque
  def mainStateSynchronizationTheorem(encoderState: EncoderState, it: List[Boolean], pt: Boolean, ft: Boolean, rt: Boolean, robustnessT: BigInt): Unit = {
    require(encoderState.f == it.size)
    require(0 <= robustnessT && robustnessT <= MAX_R) 
    require(encoderState.t > robustnessT || (ft && rt))
    val (ot, nextCs) = Encoder.step(encoderState, it, pt, ft, rt, robustnessT)
    val decoderState = DecoderState.decoderView(encoderState)
    val (decodedItOpt, nextDecoderState) = Decoder.step(decoderState, Some(ot))

    lemmaDecodeOutputVector(encoderState, it, pt, ft, rt, robustnessT)

    assert(nextDecoderState.t == nextCs.t)
    assert(nextDecoderState.f == nextCs.f)
    assert(nextDecoderState.itMinusOne == it)
    assert(nextDecoderState.mtMinusOne == nextCs.mtMinusOne)
  }.ensuring(_ => {
    val (ot, nextCs) = Encoder.step(encoderState, it, pt, ft, rt, robustnessT)
    val (decodedItOpt, decoderStateAfter) = Decoder.step(DecoderState.decoderView(encoderState), Some(ot)) 
    decoderStateAfter == DecoderState.decoderView(nextCs)
  })

  @ghost @inlineOnce @opaque
  def traceRoundTripEncodingWithNoLossTheorem(encoderState: EncoderState, inputTrace: List[List[Boolean]], ptTrace: List[Boolean], ftTrace: List[Boolean], rtTrace: List[Boolean], robustnessTTrace: List[BigInt]): Unit = {
    require(inputTrace.size == ptTrace.size && inputTrace.size == ftTrace.size && inputTrace.size == rtTrace.size && inputTrace.size == robustnessTTrace.size)
    require(inputTrace.forall(it => it.size == encoderState.f))
    require(Encoder.paramsTraceValid(encoderState.t, ftTrace, rtTrace, robustnessTTrace))
    decreases(inputTrace)
    inputTrace match {
      case Nil() => ()
      case Cons(it, t) =>
        val pt = ptTrace.head
        val ft = ftTrace.head
        val rt = rtTrace.head
        val robustnessT = robustnessTTrace.head
        mainRoundTripTheorem(encoderState, it, pt, ft, rt, robustnessT)
        mainStateSynchronizationTheorem(encoderState, it, pt, ft, rt, robustnessT)
        val (ot, nextCs) = Encoder.step(encoderState, it, pt, ft, rt, robustnessT)
        traceRoundTripEncodingWithNoLossTheorem(nextCs, t, ptTrace.tail, ftTrace.tail, rtTrace.tail, robustnessTTrace.tail)
    }
  }.ensuring(_ => {
    val (packets, finalCs) = Encoder.encodeTrace(encoderState, inputTrace, ptTrace, ftTrace, rtTrace, robustnessTTrace)
    val (decoded, finalDs) = Decoder.decodeTrace(DecoderState.decoderView(encoderState), packets.map(ot => Some(ot)))
    decoded == inputTrace.map(it => Some(it)) && finalDs == DecoderState.decoderView(finalCs)
  })

  
  // --------------------------------------------------------------- BIT VECTOR LEMMAS ---------------------------------------------------------------

  @ghost @inlineOnce @opaque
  def lemmaEqualWhereSelectIsZeroXor(a: List[Boolean], b: List[Boolean]): Unit = {
    require(a.size == b.size)
    decreases(a)
    a match {
      case Nil() => ()
      case Cons(h, t) => lemmaEqualWhereSelectIsZeroXor(t, b.tail)
    }
  }.ensuring(_ => equalWhereSelectIsZero(a, b, xor(a, b)))

  /** Widening the selector preserves equalWhereSelectIsZero. */
  @ghost @inlineOnce @opaque
  def lemmaEqualWhereSelectIsZeroOr(a: List[Boolean], b: List[Boolean], x: List[Boolean], selector: List[Boolean]): Unit = {
    require(a.size == selector.size && b.size == selector.size && x.size == selector.size)
    require(equalWhereSelectIsZero(a, b, selector))
    decreases(selector)
    selector match {
      case Nil() => ()
      case Cons(sh, stl) => lemmaEqualWhereSelectIsZeroOr(a.tail, b.tail, x.tail, stl)
    }
  }.ensuring(_ => equalWhereSelectIsZero(a, b, or(x, selector)) && equalWhereSelectIsZero(a, b, or(selector, x)))

  @ghost @inlineOnce @opaque
  def lemmaEqualWhereSelectIsZeroOrList(a: List[Boolean], b: List[Boolean], f: BigInt, ds: List[List[Boolean]], selector: List[Boolean]): Unit = {
    require(f >= 1 && a.size == f && b.size == f && selector.size == f)
    require((ds ++ List(selector)).forall(l => l.size == f))
    require(equalWhereSelectIsZero(a, b, selector))
    decreases(ds)
    ds match {
      case Nil() => ()
      case Cons(h, tl) =>
        lemmaEqualWhereSelectIsZeroOrList(a, b, f, tl, selector)
        lemmaEqualWhereSelectIsZeroOr(a, b, h, or(f, tl ++ List(selector)))
    }
  }.ensuring(_ => equalWhereSelectIsZero(a, b, or(f, ds ++ List(selector))))

  @ghost @inlineOnce @opaque
  def lemmaEqualWhereSelectIsZeroNot(a: List[Boolean], b: List[Boolean], selector: List[Boolean]): Unit = {
    require(a.size == selector.size && b.size == selector.size)
    require(equalWhereSelectIsZero(a, b, selector))
    decreases(selector)
    selector match {
      case Nil() => ()
      case Cons(sh, stl) => lemmaEqualWhereSelectIsZeroNot(a.tail, b.tail, stl)
    }
  }.ensuring(_ => equalWhereSelectIsZero(not(a), not(b), selector))

  @ghost @inlineOnce @opaque
  def lemmaEqualWhereSelectIsZeroAppend(a: List[Boolean], b: List[Boolean], selector: List[Boolean], aLast: Boolean, bLast: Boolean, selectorLast: Boolean): Unit = {
    require(a.size == selector.size && b.size == selector.size)
    require(equalWhereSelectIsZero(a, b, selector) && (selectorLast || aLast == bLast))
    decreases(selector)
    selector match {
      case Nil() => ()
      case Cons(sh, stl) => lemmaEqualWhereSelectIsZeroAppend(a.tail, b.tail, stl, aLast, bLast, selectorLast)
    }
  }.ensuring(_ => equalWhereSelectIsZero(a :+ aLast, b :+ bLast, selector :+ selectorLast))

  @ghost @inlineOnce @opaque
  def lemmaEqualWhereSelectIsZeroReverse(a: List[Boolean], b: List[Boolean], selector: List[Boolean]): Unit = {
    require(a.size == selector.size && b.size == selector.size)
    require(equalWhereSelectIsZero(a, b, selector))
    decreases(selector)
    selector match {
      case Nil() => ()
      case Cons(sh, stl) =>
        lemmaEqualWhereSelectIsZeroReverse(a.tail, b.tail, stl)
        lemmaEqualWhereSelectIsZeroAppend(a.tail.reverse, b.tail.reverse, stl.reverse, a.head, b.head, sh)
    }
  }.ensuring(_ => equalWhereSelectIsZero(a.reverse, b.reverse, selector.reverse))

  @ghost @inlineOnce @opaque
  def lemmaEqualWhereSelectAllZeroThenEqual(a: List[Boolean], b: List[Boolean], selector: List[Boolean]): Unit = {
    require(a.size == selector.size && b.size == selector.size)
    require(equalWhereSelectIsZero(a, b, selector) && isAllZero(selector))
    decreases(selector)
    selector match {
      case Nil() => ()
      case Cons(sh, stl) => lemmaEqualWhereSelectAllZeroThenEqual(a.tail, b.tail, stl)
    }
  }.ensuring(_ => a == b)

  @ghost @inlineOnce @opaque
  def lemmaIsAllZeroAppend(l: List[Boolean]): Unit = {
    require(isAllZero(l))
    decreases(l)
    l match {
      case Nil() => ()
      case Cons(h, t) => lemmaIsAllZeroAppend(t)
    }
  }.ensuring(_ => isAllZero(l :+ false))

  @ghost @inlineOnce @opaque
  def lemmaIsAllZeroReverse(l: List[Boolean]): Unit = {
    require(isAllZero(l))
    decreases(l)
    l match {
      case Nil() => ()
      case Cons(h, t) =>
        lemmaIsAllZeroReverse(t)
        lemmaIsAllZeroAppend(t.reverse)
    }
  }.ensuring(_ => isAllZero(l.reverse))

  @ghost @inlineOnce @opaque
  def lemmaListFillFalseIsAllZero(l: List[Boolean]): Unit = {
    require(isAllZero(l))
    decreases(l)
    l match {
      case Nil() => ()
      case Cons(h, t) => lemmaListFillFalseIsAllZero(t)
    }
  }.ensuring(_ => l == List.fill(l.size)(false))

  @ghost @inlineOnce @opaque
  def lemmaXorPreservesAllZero(a: List[Boolean], b: List[Boolean]): Unit = {
    require(a.size == b.size && isAllZero(b))
    decreases(a)
    a match {
      case Nil() => ()
      case Cons(h, t) => lemmaXorPreservesAllZero(t, b.tail)
    }
  }.ensuring(_ => xor(a, b) == a)

  @ghost @inlineOnce @opaque
  def lemmaXorCancel(a: List[Boolean], c: List[Boolean]): Unit = {
    require(a.size == c.size)
    decreases(a)
    a match {
      case Nil() => ()
      case Cons(h, t) => lemmaXorCancel(t, c.tail)
    }
  }.ensuring(_ => xor(c, xor(a, c)) == a)

  @ghost @inlineOnce @opaque
  def lemmaNotNot(l: List[Boolean]): Unit = {
    decreases(l)
    l match {
      case Nil() => ()
      case Cons(h, t) => lemmaNotNot(t)
    }
  }.ensuring(_ => not(not(l)) == l)

  @ghost @inlineOnce @opaque
  def lemmaNotSnoc(l: List[Boolean], x: Boolean): Unit = {
    decreases(l)
    l match {
      case Nil() => ()
      case Cons(h, t) => lemmaNotSnoc(t, x)
    }
  }.ensuring(_ => not(l :+ x) == (not(l) :+ !x))

  @ghost @inlineOnce @opaque
  def lemmaNotReverse(l: List[Boolean]): Unit = {
    decreases(l)
    l match {
      case Nil() => ()
      case Cons(h, t) =>
        lemmaNotReverse(t)
        lemmaNotSnoc(t.reverse, h)
    }
  }.ensuring(_ => not(l.reverse) == not(l).reverse)

  /** not(not(m).reverse).reverse == m: the shape the decoder undoes when it recovers M_t from Y_t. */
  @ghost @inlineOnce @opaque
  def lemmaNotReverseNotReverse(m: List[Boolean]): Unit = {
    lemmaNotReverse(not(m))
    lemmaNotNot(m)
    ListSpecs.reverseReverse(m)
    ()
  }.ensuring(_ => not(not(m).reverse).reverse == m)

  /** maskFromDiff inverts `xor(m, leftShift(m))`. */
  @ghost @inlineOnce @opaque
  def lemmaMaskFromDiff(m: List[Boolean]): Unit = {
    decreases(m)
    m match {
      case Nil() => ()
      case Cons(h, Nil()) => ()
      case Cons(h, tl) =>
        lemmaMaskFromDiff(tl)
        assert(leftShift(m) == tl.head :: leftShift(tl))
        assert(xor(m, leftShift(m)) == xor(h, tl.head) :: xor(tl, leftShift(tl)))
    }
  }.ensuring(_ => maskFromDiff(xor(m, leftShift(m))) == m)

  // --------------------------------------------------------------- DECODER UNROLLING ---------------------------------------------------------------

  /**
    * One step of Decoder.decodeOutputVector over abstract lists: each require is the value of one of its vals.
    * The packet's concatenations are kept out of this lemma on purpose.
    */
  @ghost @inlineOnce @opaque
  def lemmaDecodeChain(st: DecoderState, ot: List[Boolean], it: List[Boolean], mt: List[Boolean], mtFromHt: List[Boolean],
    xtSize: BigInt, xtEncoded: List[Boolean], afterXt: List[Boolean], xt: List[Boolean],
    vtBits: List[Boolean], afterVt: List[Boolean], vt: BigInt,
    et: List[Boolean], afterEt: List[Boolean], kt: List[Boolean], afterKt: List[Boolean], ct: List[Boolean], afterCt: List[Boolean],
    dt: Boolean, afterHt: List[Boolean], ft: Boolean, diffSize: BigInt, diffEncoded: List[Boolean], afterQt: List[Boolean], ut: List[Boolean], selector: List[Boolean]): Unit = {
    require(xtSize == RunLengthEncDec.runLengthEncodingSize(ot, st.f) && xtSize != -1)
    require(ot.splitAtIndex(xtSize) == (xtEncoded, afterXt))
    require(xt == RunLengthEncDec.runLengthDecode(xtEncoded, st.f))
    require(afterXt.size >= 4 && afterXt.splitAtIndex(4) == (vtBits, afterVt) && vtBits.size == 4)
    require(vt == RunLengthEncDec.decodeNBits(vtBits))
    require({
      val etSize: BigInt = if vt == 0 || isAllZero(xt) then 0 else 1
      afterVt.size >= etSize && afterVt.splitAtIndex(etSize) == (et, afterEt)
    })
    require({
      val ktSize: BigInt = if et == List(true) then hammingWeight(xt) else 0
      afterEt.size >= ktSize && afterEt.splitAtIndex(ktSize) == (kt, afterKt)
    })
    require({
      val ctSize: BigInt = if kt.isEmpty then 0 else 1
      afterKt.size >= ctSize + 1 && afterKt.splitAtIndex(ctSize) == (ct, afterCt)
    })
    require(afterCt.size >= 1 && dt == afterCt.head && afterHt == afterCt.tail)
    require(mtFromHt == (
      if vt == 0 || isAllZero(xt) then
        xor(st.mtMinusOne, xt.reverse)
      else {
        val yt: List[Boolean] = if et == List(true) then kt else List.fill(hammingWeight(xt))(false)
        not(RunLengthEncDec.bitInsertionFunction(not(st.mtMinusOne).reverse, xt, yt)).reverse
      }
    ))
    require(
      if dt then !ft && mt == mtFromHt && afterQt == afterHt
      else !afterHt.isEmpty && (
        if afterHt.head == false then !ft && mt == mtFromHt && afterQt == afterHt.tail
        else ft
          && diffSize == RunLengthEncDec.runLengthEncodingSize(afterHt.tail, st.f) && diffSize != -1
          && afterHt.tail.splitAtIndex(diffSize) == (diffEncoded, afterQt)
          && mt == maskFromDiff(RunLengthEncDec.runLengthDecode(diffEncoded, st.f).reverse)
      )
    )
    require(dt || !afterQt.isEmpty)
    require(ut == (if dt then afterQt else afterQt.tail))
    require(
      if !dt && afterQt.head then !ut.isEmpty && RunLengthEncDec.countDecodePrefix(ut) == (st.f, it) && it.size == st.f
      else selector == (if (dt || ft) && ct == List(true) then or(xt.reverse, mt) else mt)
        && ut.size == hammingWeight(selector)
        && RunLengthEncDec.bitInsertionFunction(st.itMinusOne, selector, ut) == it
    )
    // Witness: the first packet of a stream of 1-bit vectors, with the mask and the input sent in full (f_t = r_t = 1),
    // cut as the decoder cuts it: o_t = RLE(X_t) v_t d_t q_t u_t = 10 0000 0 110 100.
    requireWitness({
      val st = DecoderState(0, 1, List(false), List(false))
      val zero = List(false)                            // I_t, M_t and X_t
      val rle = List(true, false)                       // RLE of a vector of zeros: the terminator alone
      val vtBits = List(false, false, false, false)     // v_t = 0
      val afterQt = List(true, false, false)            // u_t = 1, COUNT(1), I_t
      val afterHt = List(true, true, false) ++ afterQt  // q_t = 1, RLE of the mask changes; then u_t
      val afterCt = List(false) ++ afterHt              // d_t = 0
      val afterXt = vtBits ++ afterCt
      lemmaDecodeChain(st, rle ++ afterXt, zero, zero, zero,
        2, rle, afterXt, zero,
        vtBits, afterCt, 0,
        Nil[Boolean](), afterCt, Nil[Boolean](), afterCt, Nil[Boolean](), afterCt,
        false, afterHt, true, 2, rle, afterQt, afterQt.tail, zero)
    })
    if dt then ()
    else if afterHt.head == false then {
      if afterQt.head then () else ()
    } else {
      if afterQt.head then () else ()
    }
  }.ensuring(_ => Decoder.decodeOutputVector(st, ot) == Some((it, mt)))

  /** q_t, as lemmaDecodeChain consumes it: `afterHt` is q_t ++ u_t. */
  @ghost @inlineOnce @opaque
  def lemmaDecodeQt(st: DecoderState, mt: List[Boolean], mtFromHt: List[Boolean], dt: Boolean, ft: Boolean, qt: List[Boolean], ut: List[Boolean]): Unit = {
    require(mt.size == st.f)
    require(dt ==> !ft)
    require(ft || mtFromHt == mt)
    require(qt == (if dt then List[Boolean]() else if ft then List(true) ++ RunLengthEncDec.runLengthEncode(xor(mt, leftShift(mt)).reverse) else List(false)))
    if !dt && ft then {
      val diff = xor(mt, leftShift(mt))
      val diffEncoded = RunLengthEncDec.runLengthEncode(diff.reverse)
      assert((qt ++ ut).tail == diffEncoded ++ ut)
      RunLengthEncDec.lemmaRunLengthEncodingSizeCorrectWithSuffix(diff.reverse, ut)
      ListUtils.lemmaSplitAtIndexConcatSize(diffEncoded, ut, diffEncoded.size)
      RunLengthEncDec.lemmarunLengthEncodeRoundTrip(diff.reverse)
      ListSpecs.reverseReverse(diff)
      lemmaMaskFromDiff(mt)
    }
  }.ensuring(_ => {
    val afterHt = qt ++ ut
    val diffEncoded = RunLengthEncDec.runLengthEncode(xor(mt, leftShift(mt)).reverse)
    if dt then mt == mtFromHt
    else !afterHt.isEmpty && (
      if afterHt.head == false then !ft && mt == mtFromHt && ut == afterHt.tail
      else ft
        && diffEncoded.size == RunLengthEncDec.runLengthEncodingSize(afterHt.tail, st.f) && diffEncoded.size != -1
        && afterHt.tail.splitAtIndex(diffEncoded.size) == (diffEncoded, ut)
        && mt == maskFromDiff(RunLengthEncDec.runLengthDecode(diffEncoded, st.f).reverse)
    )
  })

  /**
    * Decoder side of the round trip: discharges lemmaDecodeChain on a packet made of fields having the shape
    * produced by Encoder.outputVector (written right-associated, i.e., as the decoder peels them off). Each field
    * is consumed in turn, using the invertibility of the sub functions (RLE, BIT_4, COUNT, BE).
    *
    * What links the fields to the encoder's state is abstracted in the last two requires:
    * M_t is recoverable from h_t when f_t = 0, and I_t and I_{t-1} coincide outside of the selector when r_t = 0.
    */
  @ghost @inlineOnce @opaque
  def lemmaDecodeFields(st: DecoderState, it: List[Boolean], mt: List[Boolean], xt: List[Boolean], yt: List[Boolean], vt: BigInt, et: List[Boolean], kt: List[Boolean], ct: List[Boolean], dt: Boolean, ft: Boolean, rt: Boolean, qt: List[Boolean], ut: List[Boolean], selector: List[Boolean]): Unit = {
    require(it.size == st.f && mt.size == st.f && xt.size == st.f && selector.size == st.f)
    require(0 <= vt && vt < 16)
    require(yt.size == hammingWeight(xt))
    require(et == (if vt == 0 || isAllZero(xt) then List[Boolean]() else if isAllZero(yt) then List(false) else List(true)))
    require(kt == (if vt == 0 || isAllZero(xt) || isAllZero(yt) then List[Boolean]() else yt))
    require(kt.isEmpty == ct.isEmpty && (ct.isEmpty || ct.size == 1))
    require(dt == (!ft && !rt))
    require(qt == (if dt then List[Boolean]() else if ft then List(true) ++ RunLengthEncDec.runLengthEncode(xor(mt, leftShift(mt)).reverse) else List(false)))
    require(selector == (if (dt || ft) && ct == List(true) then or(xt.reverse, mt) else mt))
    require(
      if rt then ut == List(true) ++ RunLengthEncDec.countEncode(st.f) ++ it
      else if dt then ut == RunLengthEncDec.bitExtractionFunction(it, selector)
      else ut == List(false) ++ RunLengthEncDec.bitExtractionFunction(it, selector)
    )
    require(ft || (
      if vt == 0 || isAllZero(xt) then xor(st.mtMinusOne, xt.reverse) == mt
      else not(RunLengthEncDec.bitInsertionFunction(not(st.mtMinusOne).reverse, xt, yt)).reverse == mt
    ))
    require(rt || equalWhereSelectIsZero(it, st.itMinusOne, selector))
    // Witness: the first packet of a stream of 1-bit vectors, with the mask and the input sent in full (f_t = r_t = 1).
    requireWitness({
      val st = DecoderState(0, 1, List(false), List(false))
      val it = List(false)
      val mt = List(false)
      val qt = List(true) ++ RunLengthEncDec.runLengthEncode(xor(mt, leftShift(mt)).reverse)
      val ut = List(true) ++ RunLengthEncDec.countEncode(st.f) ++ it
      lemmaDecodeFields(st, it, mt, List(false), Nil[Boolean](), 0, Nil[Boolean](), Nil[Boolean](), Nil[Boolean](), false, true, true, qt, ut, mt)
    })

    val vtBits = RunLengthEncDec.encodeNBits(vt, 4, RunLengthEncDec.pow2Fast(4))
    val rle = RunLengthEncDec.runLengthEncode(xt)
    val afterHt = qt ++ ut
    val afterCt = List(dt) ++ afterHt
    val afterKt = ct ++ afterCt
    val afterEt = kt ++ afterKt
    val afterVt = et ++ afterEt
    val afterXt = vtBits ++ afterVt
    val ot = rle ++ afterXt

    // h_t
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

    // mask recovered from h_t: the decoder's Y_t is the encoder's one
    val ytDecoded: List[Boolean] = if et == List(true) then kt else List.fill(hammingWeight(xt))(false)
    if vt != 0 && !isAllZero(xt) && isAllZero(yt) then
      lemmaListFillFalseIsAllZero(yt)
    assert(vt == 0 || isAllZero(xt) || ytDecoded == yt)
    val mtFromHt: List[Boolean] =
      if vt == 0 || isAllZero(xt) then
        xor(st.mtMinusOne, xt.reverse)
      else
        not(RunLengthEncDec.bitInsertionFunction(not(st.mtMinusOne).reverse, xt, ytDecoded)).reverse
    assert(ft || mtFromHt == mt)

    // q_t
    val diffEncoded = RunLengthEncDec.runLengthEncode(xor(mt, leftShift(mt)).reverse)
    val afterQt: List[Boolean] = ut
    lemmaDecodeQt(st, mt, mtFromHt, dt, ft, qt, ut)

    // u_t
    val utBody: List[Boolean] = if dt then ut else ut.tail
    if rt then {
      assert(utBody == RunLengthEncDec.countEncode(st.f) ++ it)
      RunLengthEncDec.lemmaCountEncodeDecodeRoundTripWithSuffix(st.f, it)
    } else {
      RunLengthEncDec.lemmaBitExtractionSize(it, selector)
      RunLengthEncDec.lemmaBitInsertionExtraction(it, st.itMinusOne, selector)
    }

    lemmaDecodeChain(st, ot, it, mt, mtFromHt,
      rle.size, rle, afterXt, xt,
      vtBits, afterVt, vt,
      et, afterEt, kt, afterKt, ct, afterCt,
      dt, afterHt, ft, diffEncoded.size, diffEncoded, afterQt, utBody, selector)
  }.ensuring(_ => {
    val rle = RunLengthEncDec.runLengthEncode(xt)
    val vtBits = RunLengthEncDec.encodeNBits(vt, 4, RunLengthEncDec.pow2Fast(4))
    Decoder.decodeOutputVector(st, rle ++ (vtBits ++ (et ++ (kt ++ (ct ++ (List(dt) ++ (qt ++ ut))))))) == Some((it, mt))
  })

  // --------------------------------------------------------------- ENCODER UNROLLING ---------------------------------------------------------------

  /**
    * M_t can be recovered from h_t and M_{t-1}: D_t is one of the vectors OR-ed into X_t, so M_t and M_{t-1} coincide outside of X_t.
    * The first part of the result is for the case where the decoder does not read k_t: X_t = D_t (no older D's, V_t = 0) or X_t = 0.
    *
    * @param mt M_t
    * @param mtMinusOne M_{t-1}
    * @param f
    * @param ds the older D's that are OR-ed into X_t
    * @param xt X_t
    */
  @ghost @inlineOnce @opaque
  def lemmaMaskFromHt(mt: List[Boolean], mtMinusOne: List[Boolean], f: BigInt, ds: List[List[Boolean]], xt: List[Boolean]): Unit = {
    require(f >= 1 && mt.size == f && mtMinusOne.size == f)
    require((ds ++ List(xor(mt, mtMinusOne))).forall(l => l.size == f))
    require(xt == or(f, ds ++ List(xor(mt, mtMinusOne))).reverse)
    val dvect = xor(mt, mtMinusOne)
    val orX = or(f, ds ++ List(dvect))
    ListSpecs.reverseReverse(orX)
    lemmaEqualWhereSelectIsZeroXor(mt, mtMinusOne)
    lemmaEqualWhereSelectIsZeroOrList(mt, mtMinusOne, f, ds, dvect)
    lemmaEqualWhereSelectIsZeroNot(mt, mtMinusOne, orX)
    lemmaEqualWhereSelectIsZeroReverse(not(mt), not(mtMinusOne), orX)
    RunLengthEncDec.lemmaBitExtractionSize(not(mt).reverse, xt)
    RunLengthEncDec.lemmaBitInsertionExtraction(not(mt).reverse, not(mtMinusOne).reverse, xt)
    lemmaNotReverseNotReverse(mt)
    if ds.isEmpty then {
      assert(orX == dvect)
      lemmaXorCancel(mt, mtMinusOne)
    }
    if isAllZero(xt) then {
      lemmaEqualWhereSelectIsZeroReverse(mt, mtMinusOne, orX)
      lemmaEqualWhereSelectAllZeroThenEqual(mt.reverse, mtMinusOne.reverse, xt)
      ListSpecs.reverseReverse(mt)
      ListSpecs.reverseReverse(mtMinusOne)
      lemmaIsAllZeroReverse(xt)
      lemmaXorPreservesAllZero(mtMinusOne, xt.reverse)
    }
  }.ensuring(_ => {
    RunLengthEncDec.lemmaBitExtractionSize(not(mt).reverse, xt)
    ((ds.isEmpty || isAllZero(xt)) ==> (xor(mtMinusOne, xt.reverse) == mt)) &&
    not(RunLengthEncDec.bitInsertionFunction(not(mtMinusOne).reverse, xt, RunLengthEncDec.bitExtractionFunction(not(mt).reverse, xt))).reverse == mt
  })

  /** For t > 0, the mask covers every bit that changed since I_{t-1} (bluebook section 4.2), so the bits outside of it can be copied from I_{t-1}. */
  @ghost @inlineOnce @opaque
  def lemmaInputChangesInsideMask(params: EncoderState, it: List[Boolean], pt: Boolean): Unit = {
    require(params.f == it.size && params.t > 0)
    params.lemmaInvariant()
    val mt = Encoder.updateMaskAndBuild(params, it, pt)._2
    lemmaEqualWhereSelectIsZeroXor(it, params.itMinusOne)
    lemmaEqualWhereSelectIsZeroOr(it, params.itMinusOne, params.btMinusOne, xor(it, params.itMinusOne))
    lemmaEqualWhereSelectIsZeroOr(it, params.itMinusOne, params.mtMinusOne, xor(it, params.itMinusOne))
  }.ensuring(_ => equalWhereSelectIsZero(it, params.itMinusOne, Encoder.updateMaskAndBuild(params, it, pt)._2))

  /**
    * The decoder inverts Encoder.outputVector: unrolls the encoder down to the fields of the packet, and hands them to lemmaDecodeFields.
    */
  @ghost @inlineOnce @opaque
  def lemmaDecodeOutputVector(params: EncoderState, it: List[Boolean], pt: Boolean, ft: Boolean, rt: Boolean, robustnessT: BigInt): Unit = {
    require(params.f == it.size)
    require(0 <= robustnessT && robustnessT <= MAX_R)
    require(params.t > robustnessT || (ft && rt))
    params.lemmaInvariant()
    val st = decoderView(params)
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
    val qt: List[Boolean] =
      if dt then
        List[Boolean]()
      else if ft then
        List(true) ++ RunLengthEncDec.runLengthEncode(xor(mt, leftShift(mt)).reverse)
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

    val selector: List[Boolean] = if (dt || ft) && ct == List(true) then or(xt.reverse, mt) else mt
    RunLengthEncDec.lemmaBitExtractionSize(not(mt).reverse, xt)

    // M_t recovered from h_t: f_t = 0 implies t > R_t >= 0, so D_t = M_t XOR M_{t-1}
    if !ft then {
      assert(params.t > 0)
      assert(dvect == xor(mt, params.mtMinusOne))
      lemmaMaskFromHt(mt, params.mtMinusOne, f, ds, xt)
      if vt == 0 then {
        assert(robustnessT == 0)
        assert(ds.isEmpty)
      }
    }
    // I_t recovered from u_t: r_t = 0 implies t > 0 too
    if !rt then {
      lemmaInputChangesInsideMask(params, it, pt)
      lemmaEqualWhereSelectIsZeroOr(it, params.itMinusOne, xt.reverse, mt)
    }

    lemmaDecodeFields(st, it, mt, xt, yt, vt, et, kt, ct, dt, ft, rt, qt, ut, selector)
    ListUtils.lemmaPacketAssoc(rle, vtBits, et, kt, ct, List(dt), qt, ut)
    ()
  }.ensuring(_ => {
    val res = Encoder.outputVector(params, it, pt, ft, rt, robustnessT)
    Decoder.decodeOutputVector(decoderView(params), res._1) == Some((it, res._3))
  })


  // --------------------------------------------------------------- ROBUSTNESS THEOREMS ---------------------------------------------------------------
  /**
    * Given a trace of input vectors and the corresponding trace of packets received by the decoder, this predicate checks whether the trace is 
    * valid in the sense that it can be decoded by the decoder. The trace is only the portion around a loss that happened right before the last packet in the trace (which was not lost).
    * This is sufficient to show that the decoder can recover from a loss, the rest follows by induction.
    * @param encoderStateBefore
    * @param trace the input trace of vectors sent to the encoder
    * @param encodedTrace the trace of packets produced by the encoder
    * @param traceWithLoss the trace of packets received by the decoder, with the lost packet replaced by None
    * @param ptTrace 
    * @param ftTrace
    * @param rtTrace
    * @param robustnessTTrace
    * @return
    */
  def validTraceAroundLoss(encoderStateBefore: EncoderState, trace: List[List[Boolean]], encodedTrace: List[List[Boolean]], traceWithLoss: List[Option[List[Boolean]]], ptTrace: List[Boolean], ftTrace: List[Boolean], rtTrace: List[Boolean], robustnessTTrace: List[BigInt]): Boolean= {
    require(trace.size == ptTrace.size && trace.size == ftTrace.size && trace.size == rtTrace.size && trace.size == robustnessTTrace.size)
    require(Encoder.paramsTraceValid(encoderStateBefore.t, ftTrace, rtTrace, robustnessTTrace))
    require(trace.forall(it => it.size == encoderStateBefore.f))
    require(encodedTrace == Encoder.encodeTrace(encoderStateBefore, trace, ptTrace, ftTrace, rtTrace, robustnessTTrace)._1)
    require(traceWithLoss.size == trace.size)
    trace.size >= 1 &&
    allUndefinedExceptLast(traceWithLoss) &&
    traceWithLoss.last.get == encodedTrace.last &&
    trace.size <= 1 + robustnessTTrace.last 
  }

  inline def allUndefinedExceptLast(traceWithLoss: List[Option[List[Boolean]]]): Boolean = {
    traceWithLoss.size >= 1 &&
    traceWithLoss.last.isDefined &&
    traceWithLoss.init.forall(_.isEmpty)
  }

  // def validTraceWithLoss(encoderStateBefore: EncoderState, trace: List[List[Boolean]], encodedTrace: List[List[Boolean]], traceWithLoss: List[Option[List[Boolean]]], ptTrace: List[Boolean], ftTrace: List[Boolean], rtTrace: List[Boolean], robustnessTTrace: List[BigInt]): Boolean = {
  //   require(trace.size == ptTrace.size && trace.size == ftTrace.size && trace.size == rtTrace.size && trace.size == robustnessTTrace.size)
  //   require(Encoder.paramsTraceValid(encoderStateBefore.t, ftTrace, rtTrace, robustnessTTrace))
  //   require(trace.forall(it => it.size == encoderStateBefore.f))
  //   require(encodedTrace == Encoder.encodeTrace(encoderStateBefore, trace, ptTrace, ftTrace, rtTrace, robustnessTTrace)._1)
  //   require(traceWithLoss.size == trace.size)

  //   traceWithLoss match {
  //     case Nil() => true
  //     case Cons(None(), tl) => 
  //       // We are at the beginning of the trace.
  //       val aroundLoss = traceWithLoss.take(1 + robustnessTTrace.head)
  //       validTraceWithLoss(encoderStateBefore, trace.tail, encodedTrace.tail, tl, ptTrace.tail, ftTrace.tail, rtTrace.tail, robustnessTTrace.tail)
  //     case Cons(Some(packet), tl) =>
  //       val (nextCs, _) = Encoder.step(encoderStateBefore, trace.head, ptTrace.head, ftTrace.head, rtTrace.head, robustnessTTrace.head)
  //       packet == encodedTrace.head && validTraceWithLoss(nextCs, trace.tail, encodedTrace.tail, tl, ptTrace.tail, ftTrace.tail, rtTrace.tail, robustnessTTrace.tail)
  //   }
  // }

  // --------------------------------------------------------------- ROBUSTNESS PROOF ---------------------------------------------------------------

  /** OR of the vectors of size f in ds, all zeros if there is none. */
  @ghost
  def orAll(f: BigInt, ds: List[List[Boolean]]): List[Boolean] = {
    require(f >= 0)
    decreases(ds)
    ds match {
      case Nil() => List.fill(f)(false)
      case Cons(h, tl) => if h.size == f then or(h, orAll(f, tl)) else orAll(f, tl)
    }
  }.ensuring(res => res.size == f)

  /**
    * Per bit: if the encoder's I_{t-1} (it) differs from the decoder's stale input (sI), the bit is in the mask M_{t-1} (m) and,
    * unless a new mask was set (p >= 1, p counting the new-mask flags since the decoder's last packet), in the build vector B_{t-1} (b);
    * or a new mask was set twice and the mask changed at this bit (a, the OR of the D's since the decoder's last packet).
    */
  @ghost
  def invBits(it: List[Boolean], sI: List[Boolean], m: List[Boolean], b: List[Boolean], a: List[Boolean], p: BigInt): Boolean = {
    require(sI.size == it.size && m.size == it.size && b.size == it.size && a.size == it.size)
    decreases(it)
    it match {
      case Nil() => true
      case Cons(h, tl) =>
        (h == sI.head || (m.head && (b.head || p >= 1)) || (a.head && p >= 2)) &&
        invBits(tl, sI.tail, m.tail, b.tail, a.tail, p)
    }
  }

  @ghost @inlineOnce @opaque
  def lemmaFillFalseIsAllZero(n: BigInt): Unit = {
    decreases(if n <= 0 then BigInt(0) else n)
    if n > 0 then lemmaFillFalseIsAllZero(n - 1)
  }.ensuring(_ => isAllZero(List.fill(n)(false)))

  @ghost @inlineOnce @opaque
  def lemmaEqualWhereSelectIsZeroRefl(a: List[Boolean], s: List[Boolean]): Unit = {
    require(a.size == s.size)
    decreases(a)
    a match {
      case Nil() => ()
      case Cons(_, tl) => lemmaEqualWhereSelectIsZeroRefl(tl, s.tail)
    }
  }.ensuring(_ => equalWhereSelectIsZero(a, a, s))

  @ghost @inlineOnce @opaque
  def lemmaEqualWhereSelectIsZeroWiden(a: List[Boolean], b: List[Boolean], s: List[Boolean], s2: List[Boolean]): Unit = {
    require(a.size == s.size && b.size == s.size && s2.size == s.size)
    require(equalWhereSelectIsZero(a, b, s) && subBits(s, s2))
    decreases(s)
    s match {
      case Nil() => ()
      case Cons(_, tl) => lemmaEqualWhereSelectIsZeroWiden(a.tail, b.tail, tl, s2.tail)
    }
  }.ensuring(_ => equalWhereSelectIsZero(a, b, s2))

  @ghost @inlineOnce @opaque
  def lemmaSubRefl(a: List[Boolean]): Unit = {
    decreases(a)
    a match {
      case Nil() => ()
      case Cons(_, tl) => lemmaSubRefl(tl)
    }
  }.ensuring(_ => subBits(a, a))

  @ghost @inlineOnce @opaque
  def lemmaSubTrans(a: List[Boolean], b: List[Boolean], c: List[Boolean]): Unit = {
    require(a.size == b.size && b.size == c.size && subBits(a, b) && subBits(b, c))
    decreases(a)
    a match {
      case Nil() => ()
      case Cons(_, tl) => lemmaSubTrans(tl, b.tail, c.tail)
    }
  }.ensuring(_ => subBits(a, c))

  /** A zero vector is below anything, and anything below a zero vector is below anything. */
  @ghost @inlineOnce @opaque
  def lemmaSubZero(a: List[Boolean], z: List[Boolean], c: List[Boolean]): Unit = {
    require(a.size == z.size && z.size == c.size && isAllZero(z))
    require(isAllZero(a) || subBits(a, z))
    decreases(a)
    a match {
      case Nil() => ()
      case Cons(_, tl) => lemmaSubZero(tl, z.tail, c.tail)
    }
  }.ensuring(_ => subBits(a, c) && subBits(z, c))

  @ghost @inlineOnce @opaque
  def lemmaSubOrMono(a: List[Boolean], b: List[Boolean], c: List[Boolean]): Unit = {
    require(a.size == b.size && b.size == c.size && subBits(a, b))
    decreases(a)
    a match {
      case Nil() => ()
      case Cons(_, tl) => lemmaSubOrMono(tl, b.tail, c.tail)
    }
  }.ensuring(_ => subBits(or(a, c), or(b, c)) && subBits(or(c, a), or(c, b)) && subBits(or(c, a), or(b, c)))

  @ghost @inlineOnce @opaque
  def lemmaSubOrLub(a: List[Boolean], b: List[Boolean], c: List[Boolean]): Unit = {
    require(a.size == b.size && b.size == c.size && subBits(a, c) && subBits(b, c))
    decreases(a)
    a match {
      case Nil() => ()
      case Cons(_, tl) => lemmaSubOrLub(tl, b.tail, c.tail)
    }
  }.ensuring(_ => subBits(or(a, b), c))

  @ghost @inlineOnce @opaque
  def lemmaSubSnoc(a: List[Boolean], b: List[Boolean], x: Boolean, y: Boolean): Unit = {
    require(a.size == b.size && subBits(a, b) && (!x || y))
    decreases(a)
    a match {
      case Nil() => ()
      case Cons(_, tl) => lemmaSubSnoc(tl, b.tail, x, y)
    }
  }.ensuring(_ => subBits(a :+ x, b :+ y))

  @ghost @inlineOnce @opaque
  def lemmaSubReverse(a: List[Boolean], b: List[Boolean]): Unit = {
    require(a.size == b.size && subBits(a, b))
    decreases(a)
    a match {
      case Nil() => ()
      case Cons(h, tl) =>
        lemmaSubReverse(tl, b.tail)
        lemmaSubSnoc(tl.reverse, b.tail.reverse, h, b.head)
    }
  }.ensuring(_ => subBits(a.reverse, b.reverse))

  @ghost @inlineOnce @opaque
  def lemmaOrZeroLeft(z: List[Boolean], d: List[Boolean]): Unit = {
    require(z.size == d.size && isAllZero(z))
    decreases(z)
    z match {
      case Nil() => ()
      case Cons(_, tl) => lemmaOrZeroLeft(tl, d.tail)
    }
  }.ensuring(_ => or(z, d) == d)

  @ghost @inlineOnce @opaque
  def lemmaOrAssoc(a: List[Boolean], b: List[Boolean], c: List[Boolean]): Unit = {
    require(a.size == b.size && b.size == c.size)
    decreases(a)
    a match {
      case Nil() => ()
      case Cons(_, tl) => lemmaOrAssoc(tl, b.tail, c.tail)
    }
  }.ensuring(_ => or(a, or(b, c)) == or(or(a, b), c))

  /** The X_t of Encoder.outputVector, as an orAll. */
  @ghost @inlineOnce @opaque
  def lemmaOrListAppend(f: BigInt, l: List[List[Boolean]], d: List[Boolean]): Unit = {
    require(f >= 1 && (l ++ List(d)).forall(v => v.size == f))
    decreases(l)
    l match {
      case Nil() =>
        lemmaFillFalseIsAllZero(f)
        lemmaOrZeroLeft(List.fill(f)(false), d)
      case Cons(h, tl) =>
        lemmaOrListAppend(f, tl, d)
        lemmaOrAssoc(h, orAll(f, tl), d)
    }
  }.ensuring(_ => or(f, l ++ List(d)) == or(orAll(f, l), d))

  @ghost @inlineOnce @opaque
  def lemmaSubOrAllTake(f: BigInt, l: List[List[Boolean]], k: BigInt, r: BigInt): Unit = {
    require(f >= 1 && 0 <= k && k <= r)
    decreases(l)
    if k == 0 then {
      lemmaFillFalseIsAllZero(f)
      lemmaSubZero(List.fill(f)(false), List.fill(f)(false), orAll(f, l.take(r)))
    } else l match {
      case Nil() => lemmaSubRefl(orAll(f, l))
      case Cons(h, tl) =>
        lemmaSubOrAllTake(f, tl, k - 1, r - 1)
        if h.size == f then lemmaSubOrMono(orAll(f, tl.take(k - 1)), orAll(f, tl.take(r - 1)), h)
    }
  }.ensuring(_ => subBits(orAll(f, l.take(k)), orAll(f, l.take(r))))

  @ghost @inlineOnce @opaque
  def lemmaTakeTake[T](l: List[T], n: BigInt, k: BigInt): Unit = {
    require(0 <= k && k <= n)
    decreases(l)
    l match {
      case Nil() => ()
      case Cons(_, tl) => if k > 0 then lemmaTakeTake(tl, n - 1, k - 1)
    }
  }.ensuring(_ => l.take(n).take(k) == l.take(k))

  @ghost @inlineOnce @opaque
  def lemmaCountTakeMono[T](l: List[T], k: BigInt, r: BigInt, p: T => Boolean): Unit = {
    require(0 <= k && k <= r)
    decreases(l)
    l match {
      case Nil() => ()
      case Cons(_, tl) => if k > 0 then lemmaCountTakeMono(tl, k - 1, r - 1, p)
    }
  }.ensuring(_ => l.take(k).count(p) <= l.take(r).count(p))

  @ghost @inlineOnce @opaque
  def lemmaParamsTraceValidLast(t: BigInt, ftTrace: List[Boolean], rtTrace: List[Boolean], robustnessTTrace: List[BigInt]): Unit = {
    require(ftTrace.size == rtTrace.size && ftTrace.size == robustnessTTrace.size && !robustnessTTrace.isEmpty)
    require(Encoder.paramsTraceValid(t, ftTrace, rtTrace, robustnessTTrace))
    decreases(ftTrace)
    if robustnessTTrace.size > 1 then lemmaParamsTraceValidLast(t + 1, ftTrace.tail, rtTrace.tail, robustnessTTrace.tail)
  }.ensuring(_ => robustnessTTrace.last <= MAX_R)

  @ghost @inlineOnce @opaque
  def lemmaInvBitsInit(it: List[Boolean], m: List[Boolean], b: List[Boolean], a: List[Boolean], p: BigInt): Unit = {
    require(m.size == it.size && b.size == it.size && a.size == it.size)
    decreases(it)
    it match {
      case Nil() => ()
      case Cons(_, tl) => lemmaInvBitsInit(tl, m.tail, b.tail, a.tail, p)
    }
  }.ensuring(_ => invBits(it, it, m, b, a, p))

  /** One encoder step (t > 0, bluebook 4.2) preserves invBits. */
  @ghost @inlineOnce @opaque
  def lemmaInvBitsStep(it: List[Boolean], it2: List[Boolean], sI: List[Boolean], m: List[Boolean], b: List[Boolean], a: List[Boolean], p: BigInt, pt: Boolean, z: List[Boolean]): Unit = {
    require(it2.size == it.size && sI.size == it.size && m.size == it.size && b.size == it.size && a.size == it.size && z.size == it.size)
    require(isAllZero(z) && p >= 0)
    require(invBits(it, sI, m, b, a, p))
    decreases(it)
    it match {
      case Nil() => ()
      case Cons(_, tl) => lemmaInvBitsStep(tl, it2.tail, sI.tail, m.tail, b.tail, a.tail, p, pt, z.tail)
    }
  }.ensuring(_ => {
    val x = xor(it2, it)
    val m2 = if pt then or(x, b) else or(x, m)
    val b2 = if pt then z else or(x, b)
    invBits(it2, sI, m2, b2, or(xor(m2, m), a), if pt then p + 1 else p)
  })

  /** The mask only changes where D_t is set. */
  @ghost @inlineOnce @opaque
  def lemmaMaskStep(m: List[Boolean], m2: List[Boolean], sM: List[Boolean], a: List[Boolean]): Unit = {
    require(m2.size == m.size && sM.size == m.size && a.size == m.size)
    require(equalWhereSelectIsZero(m, sM, a))
    decreases(m)
    m match {
      case Nil() => ()
      case Cons(_, tl) => lemmaMaskStep(tl, m2.tail, sM.tail, a.tail)
    }
  }.ensuring(_ => equalWhereSelectIsZero(m2, sM, or(xor(m2, m), a)))

  @ghost @inlineOnce @opaque
  def lemmaInvBitsToEqual(it: List[Boolean], sI: List[Boolean], m: List[Boolean], b: List[Boolean], a: List[Boolean], p: BigInt): Unit = {
    require(sI.size == it.size && m.size == it.size && b.size == it.size && a.size == it.size)
    require(invBits(it, sI, m, b, a, p))
    decreases(it)
    it match {
      case Nil() => ()
      case Cons(_, tl) => lemmaInvBitsToEqual(tl, sI.tail, m.tail, b.tail, a.tail, p)
    }
  }.ensuring(_ => equalWhereSelectIsZero(it, sI, or(a, m)) && (p < 2 ==> equalWhereSelectIsZero(it, sI, m)))

  /** Variant of lemmaMaskFromHt where the decoder's mask is stale: it only agrees with M_t outside of X_t. */
  @ghost @inlineOnce @opaque
  def lemmaMaskFromHtStale(mt: List[Boolean], stale: List[Boolean], xt: List[Boolean]): Unit = {
    require(mt.size == xt.size && stale.size == xt.size)
    require(equalWhereSelectIsZero(mt, stale, xt.reverse))
    val orX = xt.reverse
    ListSpecs.reverseReverse(xt)
    lemmaEqualWhereSelectIsZeroNot(mt, stale, orX)
    lemmaEqualWhereSelectIsZeroReverse(not(mt), not(stale), orX)
    RunLengthEncDec.lemmaBitExtractionSize(not(mt).reverse, xt)
    RunLengthEncDec.lemmaBitInsertionExtraction(not(mt).reverse, not(stale).reverse, xt)
    lemmaNotReverseNotReverse(mt)
    if isAllZero(xt) then {
      lemmaEqualWhereSelectIsZeroReverse(mt, stale, orX)
      lemmaEqualWhereSelectAllZeroThenEqual(mt.reverse, stale.reverse, xt)
      ListSpecs.reverseReverse(mt)
      ListSpecs.reverseReverse(stale)
      lemmaIsAllZeroReverse(xt)
      lemmaXorPreservesAllZero(stale, xt.reverse)
    }
  }.ensuring(_ => {
    RunLengthEncDec.lemmaBitExtractionSize(not(mt).reverse, xt)
    (isAllZero(xt) ==> (xor(stale, xt.reverse) == mt)) &&
    not(RunLengthEncDec.bitInsertionFunction(not(stale).reverse, xt, RunLengthEncDec.bitExtractionFunction(not(mt).reverse, xt))).reverse == mt
  })

  /**
    * Invariant between the encoder state cs, k steps after the decoder's last decoded packet, and the decoder's stale I and M
    * (those of that packet): outside of the D's of these k steps the masks agree, and invBits holds.
    */
  @ghost
  def lossInvariant(cs: EncoderState, sI: List[Boolean], sM: List[Boolean], k: BigInt): Boolean = {
    cs.lemmaInvariant()
    sI.size == cs.f && sM.size == cs.f && 0 <= k && k <= MAX_R && k <= cs.t && {
      val a = orAll(cs.f, cs.dts.take(k))
      equalWhereSelectIsZero(cs.mtMinusOne, sM, a) &&
      invBits(cs.itMinusOne, sI, cs.mtMinusOne, cs.btMinusOne, a, cs.pts.take(k).count(EncDecUtils.isTrue))
    }
  }

  /** A lost step (t > 0) preserves the invariant. */
  @ghost @inlineOnce @opaque
  def lemmaLossInvariantStep(cs: EncoderState, sI: List[Boolean], sM: List[Boolean], k: BigInt, it: List[Boolean], pt: Boolean, ft: Boolean, rt: Boolean, robustnessT: BigInt): Unit = {
    require(cs.f == it.size && 0 <= robustnessT && robustnessT <= MAX_R && (cs.t > robustnessT || (ft && rt)))
    require(cs.t > 0 && k < MAX_R)
    require(lossInvariant(cs, sI, sM, k))
    cs.lemmaInvariant()
    val f = cs.f
    val (_, cs2) = Encoder.step(cs, it, pt, ft, rt, robustnessT)
    val (bt, mt) = Encoder.updateMaskAndBuild(cs, it, pt)
    val dvect = Encoder.updateChangeVector(cs, mt)
    assert(cs2.itMinusOne == it && cs2.mtMinusOne == mt && cs2.btMinusOne == bt)
    assert(dvect == xor(mt, cs.mtMinusOne))
    val n = min(cs.t + 1, 15)
    assert(k + 1 <= n)
    lemmaTakeTake(Cons(dvect, cs.dts), n, k + 1)
    lemmaTakeTake(Cons(pt, cs.pts), n, k + 1)
    assert(cs2.dts.take(k + 1) == Cons(dvect, cs.dts.take(k)))
    assert(cs2.pts.take(k + 1) == Cons(pt, cs.pts.take(k)))
    val a = orAll(f, cs.dts.take(k))
    val p = cs.pts.take(k).count(EncDecUtils.isTrue)
    assert(orAll(f, cs2.dts.take(k + 1)) == or(dvect, a))
    assert(cs2.pts.take(k + 1).count(EncDecUtils.isTrue) == (if pt then p + 1 else p))
    lemmaMaskStep(cs.mtMinusOne, mt, sM, a)
    lemmaFillFalseIsAllZero(f)
    lemmaInvBitsStep(cs.itMinusOne, it, sI, cs.mtMinusOne, cs.btMinusOne, a, p, pt, EncoderState.build0(f))
  }.ensuring(_ => lossInvariant(Encoder.step(cs, it, pt, ft, rt, robustnessT)._2, sI, sM, k + 1))

  /**
    * Variant of lemmaDecodeOutputVector where the decoder holds the I and M of a packet k steps back: either the packet
    * is sent uncompressed with its mask, or the invariant holds and k is between 1 and R_t.
    */
  @ghost @inlineOnce @opaque
  def lemmaDecodeOutputVectorStale(params: EncoderState, sI: List[Boolean], sM: List[Boolean], k: BigInt, it: List[Boolean], pt: Boolean, ft: Boolean, rt: Boolean, robustnessT: BigInt): Unit = {
    require(params.f == it.size && sI.size == params.f && sM.size == params.f)
    require(0 <= robustnessT && robustnessT <= MAX_R)
    require(params.t > robustnessT || (ft && rt))
    require((ft && rt) || (1 <= k && k <= robustnessT && lossInvariant(params, sI, sM, k)))
    params.lemmaInvariant()
    val st = DecoderState(params.t, params.f, sI, sM)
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
    val qt: List[Boolean] =
      if dt then
        List[Boolean]()
      else if ft then
        List(true) ++ RunLengthEncDec.runLengthEncode(xor(mt, leftShift(mt)).reverse)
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

    val selector: List[Boolean] = if (dt || ft) && ct == List(true) then or(xt.reverse, mt) else mt
    RunLengthEncDec.lemmaBitExtractionSize(not(mt).reverse, xt)

    if !(ft && rt) then {
      // the state after this step agrees with the stale one outside of aFin, which X_t covers
      assert(params.t > 0 && vt >= robustnessT && vt != 0)
      val a = orAll(f, params.dts.take(k))
      val p = params.pts.take(k).count(EncDecUtils.isTrue)
      assert(dvect == xor(mt, params.mtMinusOne))
      val aFin = or(dvect, a)
      val pFin = if pt then p + 1 else p
      lemmaMaskStep(params.mtMinusOne, mt, sM, a)
      lemmaFillFalseIsAllZero(f)
      lemmaInvBitsStep(params.itMinusOne, it, sI, params.mtMinusOne, params.btMinusOne, a, p, pt, EncoderState.build0(f))
      ListSpecs.reverseReverse(or(f, ds ++ List(dvect)))
      lemmaOrListAppend(f, ds, dvect)
      lemmaSubOrAllTake(f, params.dts, k, robustnessT)
      lemmaSubOrMono(a, orAll(f, ds), dvect)
      assert(subBits(aFin, xt.reverse))
      lemmaEqualWhereSelectIsZeroWiden(mt, sM, aFin, xt.reverse)

      // M_t recovered from h_t
      if !ft then lemmaMaskFromHtStale(mt, sM, xt)

      // I_t recovered from u_t
      if !rt then {
        lemmaInvBitsToEqual(it, sI, mt, bt, aFin, pFin)
        if ct == List(true) then {
          lemmaSubOrMono(aFin, xt.reverse, mt)
          lemmaEqualWhereSelectIsZeroWiden(it, sI, or(aFin, mt), selector)
        } else if pFin >= 2 then {
          // two new masks since the decoder's packet: c_t would be set unless k_t is empty, and then X_t is inside M_t
          lemmaCountTakeMono(Cons(pt, params.pts), k + 1, vt + 1, EncDecUtils.isTrue)
          assert(Cons(pt, params.pts).take(k + 1).count(EncDecUtils.isTrue) == pFin)
          assert(params.ptSetMoreThanOnceInHistory(pt, vt + 1))
          assert(isAllZero(xt) || isAllZero(yt))
          if isAllZero(xt) then {
            lemmaIsAllZeroReverse(xt)
            lemmaSubZero(aFin, xt.reverse, mt)
          } else {
            RunLengthEncDec.lemmaExtractionAllZero(not(mt).reverse, xt)
            lemmaNotReverse(not(mt))
            lemmaNotNot(mt)
            lemmaSubReverse(xt, mt.reverse)
            ListSpecs.reverseReverse(mt)
            lemmaSubTrans(aFin, xt.reverse, mt)
          }
          lemmaSubRefl(mt)
          lemmaSubOrLub(aFin, mt, mt)
          lemmaEqualWhereSelectIsZeroWiden(it, sI, or(aFin, mt), mt)
        }
      }
    }

    lemmaDecodeFields(st, it, mt, xt, yt, vt, et, kt, ct, dt, ft, rt, qt, ut, selector)
    ListUtils.lemmaPacketAssoc(rle, vtBits, et, kt, ct, List(dt), qt, ut)
  }.ensuring(_ => {
    val res = Encoder.outputVector(params, it, pt, ft, rt, robustnessT)
    Decoder.decodeOutputVector(DecoderState(params.t, params.f, sI, sM), res._1) == Some((it, res._3))
  })

  /**
    * Induction over the trace: the decoder holds the stale (sI, sM) of a packet k steps back, t0 being the time step of
    * the first lost one; every packet of the trace but the last one is lost.
    */
  @ghost @inlineOnce @opaque
  def lemmaRoundTripAfterLosses(cs: EncoderState, sI: List[Boolean], sM: List[Boolean], k: BigInt, t0: BigInt, trace: List[List[Boolean]], traceWithLoss: List[Option[List[Boolean]]], ptTrace: List[Boolean], ftTrace: List[Boolean], rtTrace: List[Boolean], robustnessTTrace: List[BigInt]): Unit = {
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
    require(t0 > 0 ==> lossInvariant(cs, sI, sM, k))
    // Witness: the first packet of a stream of 1-bit vectors (f_t = r_t = 1), which is not lost.
    requireWitness({
      val cs = EncoderState(0, 1, List(false), Nil[Boolean](), List(false), List(false), List(false), Nil[List[Boolean]]())
      val trace = List(List(false))
      val ones = List(true)
      val rs = List(BigInt(0))
      val encoded = Encoder.encodeTrace(cs, trace, ones, ones, ones, rs)._1
      lemmaRoundTripAfterLosses(cs, cs.itMinusOne, cs.mtMinusOne, 0, 0, trace, List(Some(encoded.last)), ones, ones, ones, rs)
    })
    decreases(trace)
    cs.lemmaInvariant()
    val st = DecoderState(cs.t, cs.f, sI, sM)
    val it = trace.head
    val (pt, ft, rt, r) = (ptTrace.head, ftTrace.head, rtTrace.head, robustnessTTrace.head)
    val (ot, cs2) = Encoder.step(cs, it, pt, ft, rt, r)
    trace match {
      case Cons(_, Nil()) =>
        if k == 0 then {
          assert(st == decoderView(cs))
          lemmaDecodeOutputVector(cs, it, pt, ft, rt, r)
        } else {
          assert(t0 > 0 || (ft && rt))
          lemmaDecodeOutputVectorStale(cs, sI, sM, k, it, pt, ft, rt, r)
        }
        assert(Decoder.step(st, Some(ot)) == (Some(it), decoderView(cs2)))
      case Cons(_, tl) =>
        lemmaParamsTraceValidLast(cs.t, ftTrace, rtTrace, robustnessTTrace)
        if t0 > 0 then lemmaLossInvariantStep(cs, sI, sM, k, it, pt, ft, rt, r)
        assert(Decoder.step(st, None()) == (None[List[Boolean]](), DecoderState(cs2.t, cs2.f, sI, sM)))
        lemmaRoundTripAfterLosses(cs2, sI, sM, k + 1, t0, tl, traceWithLoss.tail, ptTrace.tail, ftTrace.tail, rtTrace.tail, robustnessTTrace.tail)
    }
  }.ensuring(_ => {
    val (_, finalCs) = Encoder.encodeTrace(cs, trace, ptTrace, ftTrace, rtTrace, robustnessTTrace)
    val (decoded, finalDs) = Decoder.decodeTrace(DecoderState(cs.t, cs.f, sI, sM), traceWithLoss)
    decoded.init.forall(_.isEmpty) && decoded.last == Some(trace.last) && finalDs == decoderView(finalCs)
  })

  /**
    * Round trip across a loss: the decoder is in sync with the encoder before the trace, every packet of the trace
    * but the last one is lost, and the number of lost packets is at most the robustness level R_t of the last one.
    * Then the decoder reconstructs the last input vector and is back in sync with the encoder.
    */
  @ghost @inlineOnce @opaque
  def theoremRoundTripWithLosses(encoderStateBefore: EncoderState, trace: List[List[Boolean]], encodedTrace: List[List[Boolean]], traceWithLoss: List[Option[List[Boolean]]], ptTrace: List[Boolean], ftTrace: List[Boolean], rtTrace: List[Boolean], robustnessTTrace: List[BigInt]): Unit = {
    require(trace.size == ptTrace.size && trace.size == ftTrace.size && trace.size == rtTrace.size && trace.size == robustnessTTrace.size)
    require(Encoder.paramsTraceValid(encoderStateBefore.t, ftTrace, rtTrace, robustnessTTrace))
    require(trace.forall(it => it.size == encoderStateBefore.f))
    require(encodedTrace == Encoder.encodeTrace(encoderStateBefore, trace, ptTrace, ftTrace, rtTrace, robustnessTTrace)._1)
    require(traceWithLoss.size == trace.size)
    require(validTraceAroundLoss(encoderStateBefore, trace, encodedTrace, traceWithLoss, ptTrace, ftTrace, rtTrace, robustnessTTrace))
    // Witness: the first packet of a stream of 1-bit vectors (f_t = r_t = 1), which is not lost.
    requireWitness({
      val cs = EncoderState(0, 1, List(false), Nil[Boolean](), List(false), List(false), List(false), Nil[List[Boolean]]())
      val trace = List(List(false))
      val ones = List(true)
      val rs = List(BigInt(0))
      val encoded = Encoder.encodeTrace(cs, trace, ones, ones, ones, rs)._1
      theoremRoundTripWithLosses(cs, trace, encoded, List(Some(encoded.last)), ones, ones, ones, rs)
    })
    val cs = encoderStateBefore
    cs.lemmaInvariant()
    if cs.t > 0 then {
      lemmaFillFalseIsAllZero(cs.f)
      lemmaEqualWhereSelectIsZeroRefl(cs.mtMinusOne, orAll(cs.f, cs.dts.take(0)))
      lemmaInvBitsInit(cs.itMinusOne, cs.mtMinusOne, cs.btMinusOne, orAll(cs.f, cs.dts.take(0)), cs.pts.take(0).count(EncDecUtils.isTrue))
      assert(lossInvariant(cs, cs.itMinusOne, cs.mtMinusOne, 0))
    }
    lemmaRoundTripAfterLosses(cs, cs.itMinusOne, cs.mtMinusOne, 0, cs.t, trace, traceWithLoss, ptTrace, ftTrace, rtTrace, robustnessTTrace)
  }.ensuring(_ => {
    val (_, finalCs) = Encoder.encodeTrace(encoderStateBefore, trace, ptTrace, ftTrace, rtTrace, robustnessTTrace)
    val (decoded, finalDs) = Decoder.decodeTrace(DecoderState.decoderView(encoderStateBefore), traceWithLoss)
    decoded.size == trace.size &&
    decoded.init.forall(_.isEmpty) &&
    decoded.last == Some(trace.last) &&
    finalDs == DecoderState.decoderView(finalCs)
  })
}
