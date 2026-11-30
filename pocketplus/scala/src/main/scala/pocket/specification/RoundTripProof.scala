package pocket.specification

import stainless.lang.{ghost => ghostExpr, Option, None, Some, *}
import stainless.annotation.*
import stainless.collection.*
import stainless.lang.StaticChecks.*
import Utils.*

object EncodeDecodeRoundTripProof {
  import PocketExecSpec.{CompressionState, DecompressionState, decoderView, isAllZero, MAX_R}

    // --------------------------------------------------------------------- MAIN ROUND TRIP THEOREMS --------------------------------------------------------------------------------
  /**
    * This theorem states that for any valid compression state and input vector, if we encode the input vector using the encoder and then decode the resulting output vector
    * using the decoder, we will recover the original input vector. This is a fundamental property of the encoding and decoding process, 
    * ensuring that no information is lost during compression and decompression.
    * The state the decoder uses is the decoder view of the compressor's state, which corresponds to a synchronized state between the encoder and decoder.
    * 
    * Synchronization of the states is shown in another theorem.
    *
    * @return
    */
  @ghost @inlineOnce @opaque
  def mainRoundTripTheorem(compressionParams: CompressionState, it: List[Boolean], pt: Boolean, ft: Boolean, rt: Boolean, robustnessT: BigInt): Unit = {
    require(compressionParams.f == it.size)
    require(0 <= robustnessT && robustnessT <= MAX_R) 
    require(compressionParams.t > robustnessT || (ft && rt))
    val (ot, nextCs) = Encoder.step(compressionParams, it, pt, ft, rt, robustnessT)
    val decoderState = PocketExecSpec.decoderView(compressionParams)
    val (decodedItOpt, nextDecoderState) = Decoder.step(decoderState, ot)

    lemmaDecodeOutputVector(compressionParams, it, pt, ft, rt, robustnessT)
    assert(Decoder.decodeOutputVector(decoderState, ot).isDefined)
    val (encodedIt, encodedBt, encodedMt, encodedDt) = Encoder.outputVector(compressionParams, it, pt, ft, rt, robustnessT)
    assert(Decoder.decodeOutputVector(decoderState, ot).get._1 == it)
    assert(Decoder.decodeOutputVector(decoderState, ot).get._2 == encodedMt)
    assert(Decoder.decodeOutputVector(decoderState, ot).get._1.size == compressionParams.f)

    assert(decodedItOpt.isDefined)
    assert(decodedItOpt.get == it)
    assert(nextDecoderState.t == nextCs.t && nextDecoderState.f == nextCs.f && nextDecoderState.itMinusOne == it && nextDecoderState.mtMinusOne == nextCs.mtMinusOne)
  }.ensuring(_ => {
    val (ot, nextCs) = Encoder.step(compressionParams, it, pt, ft, rt, robustnessT)
    val decoded = Decoder.step(PocketExecSpec.decoderView(compressionParams), ot) 
    decoded._1.isDefined && decoded._1.get == it
  })


  @ghost @inlineOnce @opaque
  def mainStateSynchronizationTheorem(compressionParams: CompressionState, it: List[Boolean], pt: Boolean, ft: Boolean, rt: Boolean, robustnessT: BigInt): Unit = {
    require(compressionParams.f == it.size)
    require(0 <= robustnessT && robustnessT <= MAX_R) 
    require(compressionParams.t > robustnessT || (ft && rt))
    val (ot, nextCs) = Encoder.step(compressionParams, it, pt, ft, rt, robustnessT)
    val decoderState = PocketExecSpec.decoderView(compressionParams)
    val (decodedItOpt, nextDecoderState) = Decoder.step(decoderState, ot)

    lemmaDecodeOutputVector(compressionParams, it, pt, ft, rt, robustnessT)

    assert(nextDecoderState.t == nextCs.t)
    assert(nextDecoderState.f == nextCs.f)
    assert(nextDecoderState.itMinusOne == it)
    assert(nextDecoderState.mtMinusOne == nextCs.mtMinusOne)
  }.ensuring(_ => {
    val (ot, nextCs) = Encoder.step(compressionParams, it, pt, ft, rt, robustnessT)
    val (decodedItOpt, decoderStateAfter) = Decoder.step(PocketExecSpec.decoderView(compressionParams), ot) 
    decoderStateAfter == PocketExecSpec.decoderView(nextCs)
  })

  @ghost @inlineOnce @opaque
  def traceRoundTripEncodingWithNoLossTheorem(compressionParams: CompressionState, inputTrace: List[List[Boolean]], ptTrace: List[Boolean], ftTrace: List[Boolean], rtTrace: List[Boolean], robustnessTTrace: List[BigInt]): Unit = {
    require(inputTrace.size == ptTrace.size && inputTrace.size == ftTrace.size && inputTrace.size == rtTrace.size && inputTrace.size == robustnessTTrace.size)
    require(inputTrace.forall(it => it.size == compressionParams.f))
    require(Encoder.paramsTraceValid(compressionParams.t, ftTrace, rtTrace, robustnessTTrace))
    decreases(inputTrace)
    inputTrace match {
      case Nil() => ()
      case Cons(it, t) =>
        val pt = ptTrace.head
        val ft = ftTrace.head
        val rt = rtTrace.head
        val robustnessT = robustnessTTrace.head
        mainRoundTripTheorem(compressionParams, it, pt, ft, rt, robustnessT)
        mainStateSynchronizationTheorem(compressionParams, it, pt, ft, rt, robustnessT)
        val (ot, nextCs) = Encoder.step(compressionParams, it, pt, ft, rt, robustnessT)
        traceRoundTripEncodingWithNoLossTheorem(nextCs, t, ptTrace.tail, ftTrace.tail, rtTrace.tail, robustnessTTrace.tail)
    }
  }.ensuring(_ => {
    val (packets, finalCs) = Encoder.encodeTrace(compressionParams, inputTrace, ptTrace, ftTrace, rtTrace, robustnessTTrace)
    val (decoded, finalDs) = Decoder.decodeTrace(PocketExecSpec.decoderView(compressionParams), packets)
    decoded == inputTrace.map(it => Some(it)) && finalDs == PocketExecSpec.decoderView(finalCs)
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
  def lemmaDecodeChain(st: DecompressionState, ot: List[Boolean], it: List[Boolean], mt: List[Boolean], mtFromHt: List[Boolean],
    xtSize: BigInt, xtEncoded: List[Boolean], afterXt: List[Boolean], xt: List[Boolean],
    vtBits: List[Boolean], afterVt: List[Boolean], vt: BigInt,
    et: List[Boolean], afterEt: List[Boolean], kt: List[Boolean], afterKt: List[Boolean], ct: List[Boolean], afterCt: List[Boolean],
    dt: Boolean, afterHt: List[Boolean], ft: Boolean, diffSize: BigInt, diffEncoded: List[Boolean], afterQt: List[Boolean], ut: List[Boolean], selector: List[Boolean]): Unit = {
    require(xtSize == BasicEncodingFunctions.runLengthEncodingSize(ot, st.f) && xtSize != -1)
    require(ot.splitAtIndex(xtSize) == (xtEncoded, afterXt))
    require(xt == BasicEncodingFunctions.runLengthDecode(xtEncoded, st.f))
    require(afterXt.size >= 4 && afterXt.splitAtIndex(4) == (vtBits, afterVt) && vtBits.size == 4)
    require(vt == BasicEncodingFunctions.decodeNBits(vtBits))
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
        not(BasicEncodingFunctions.bitInsertionFunction(not(st.mtMinusOne).reverse, xt, yt)).reverse
      }
    ))
    require(
      if dt then !ft && mt == mtFromHt && afterQt == afterHt
      else !afterHt.isEmpty && (
        if afterHt.head == false then !ft && mt == mtFromHt && afterQt == afterHt.tail
        else ft
          && diffSize == BasicEncodingFunctions.runLengthEncodingSize(afterHt.tail, st.f) && diffSize != -1
          && afterHt.tail.splitAtIndex(diffSize) == (diffEncoded, afterQt)
          && mt == maskFromDiff(BasicEncodingFunctions.runLengthDecode(diffEncoded, st.f).reverse)
      )
    )
    require(dt || !afterQt.isEmpty)
    require(ut == (if dt then afterQt else afterQt.tail))
    require(
      if !dt && afterQt.head then !ut.isEmpty && BasicEncodingFunctions.countDecodePrefix(ut) == (st.f, it) && it.size == st.f
      else selector == (if (dt || ft) && ct == List(true) then or(xt.reverse, mt) else mt)
        && ut.size == hammingWeight(selector)
        && BasicEncodingFunctions.bitInsertionFunction(st.itMinusOne, selector, ut) == it
    )
    // Witness: the first packet of a stream of 1-bit vectors, with the mask and the input sent in full (f_t = r_t = 1),
    // cut as the decoder cuts it: o_t = RLE(X_t) v_t d_t q_t u_t = 10 0000 0 110 100.
    requireWitness({
      val st = DecompressionState(0, 1, List(false), List(false))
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
  def lemmaDecodeQt(st: DecompressionState, mt: List[Boolean], mtFromHt: List[Boolean], dt: Boolean, ft: Boolean, qt: List[Boolean], ut: List[Boolean]): Unit = {
    require(mt.size == st.f)
    require(dt ==> !ft)
    require(ft || mtFromHt == mt)
    require(qt == (if dt then List[Boolean]() else if ft then List(true) ++ BasicEncodingFunctions.runLengthEncode(xor(mt, leftShift(mt)).reverse) else List(false)))
    if !dt && ft then {
      val diff = xor(mt, leftShift(mt))
      val diffEncoded = BasicEncodingFunctions.runLengthEncode(diff.reverse)
      assert((qt ++ ut).tail == diffEncoded ++ ut)
      BasicEncodingFunctions.lemmaRunLengthEncodingSizeCorrectWithSuffix(diff.reverse, ut)
      ListUtils.lemmaSplitAtIndexConcatSize(diffEncoded, ut, diffEncoded.size)
      BasicEncodingFunctions.lemmarunLengthEncodeRoundTrip(diff.reverse)
      ListSpecs.reverseReverse(diff)
      lemmaMaskFromDiff(mt)
    }
  }.ensuring(_ => {
    val afterHt = qt ++ ut
    val diffEncoded = BasicEncodingFunctions.runLengthEncode(xor(mt, leftShift(mt)).reverse)
    if dt then mt == mtFromHt
    else !afterHt.isEmpty && (
      if afterHt.head == false then !ft && mt == mtFromHt && ut == afterHt.tail
      else ft
        && diffEncoded.size == BasicEncodingFunctions.runLengthEncodingSize(afterHt.tail, st.f) && diffEncoded.size != -1
        && afterHt.tail.splitAtIndex(diffEncoded.size) == (diffEncoded, ut)
        && mt == maskFromDiff(BasicEncodingFunctions.runLengthDecode(diffEncoded, st.f).reverse)
    )
  })

  /**
    * Decoder side of the round trip: discharges lemmaDecodeChain on a packet made of fields having the shape
    * produced by Encoder.outputVector (written right-associated, i.e., as the decoder peels them off). Each field
    * is consumed in turn, using the invertibility of the sub functions (RLE, BIT_4, COUNT, BE).
    *
    * What links the fields to the compressor's state is abstracted in the last two requires:
    * M_t is recoverable from h_t when f_t = 0, and I_t and I_{t-1} coincide outside of the selector when r_t = 0.
    */
  @ghost @inlineOnce @opaque
  def lemmaDecodeFields(st: DecompressionState, it: List[Boolean], mt: List[Boolean], xt: List[Boolean], yt: List[Boolean], vt: BigInt, et: List[Boolean], kt: List[Boolean], ct: List[Boolean], dt: Boolean, ft: Boolean, rt: Boolean, qt: List[Boolean], ut: List[Boolean], selector: List[Boolean]): Unit = {
    require(it.size == st.f && mt.size == st.f && xt.size == st.f && selector.size == st.f)
    require(0 <= vt && vt < 16)
    require(yt.size == hammingWeight(xt))
    require(et == (if vt == 0 || isAllZero(xt) then List[Boolean]() else if isAllZero(yt) then List(false) else List(true)))
    require(kt == (if vt == 0 || isAllZero(xt) || isAllZero(yt) then List[Boolean]() else yt))
    require(kt.isEmpty == ct.isEmpty && (ct.isEmpty || ct.size == 1))
    require(dt == (!ft && !rt))
    require(qt == (if dt then List[Boolean]() else if ft then List(true) ++ BasicEncodingFunctions.runLengthEncode(xor(mt, leftShift(mt)).reverse) else List(false)))
    require(selector == (if (dt || ft) && ct == List(true) then or(xt.reverse, mt) else mt))
    require(
      if rt then ut == List(true) ++ BasicEncodingFunctions.countEncode(st.f) ++ it
      else if dt then ut == BasicEncodingFunctions.bitExtractionFunction(it, selector)
      else ut == List(false) ++ BasicEncodingFunctions.bitExtractionFunction(it, selector)
    )
    require(ft || (
      if vt == 0 || isAllZero(xt) then xor(st.mtMinusOne, xt.reverse) == mt
      else not(BasicEncodingFunctions.bitInsertionFunction(not(st.mtMinusOne).reverse, xt, yt)).reverse == mt
    ))
    require(rt || equalWhereSelectIsZero(it, st.itMinusOne, selector))
    // Witness: the first packet of a stream of 1-bit vectors, with the mask and the input sent in full (f_t = r_t = 1).
    requireWitness({
      val st = DecompressionState(0, 1, List(false), List(false))
      val it = List(false)
      val mt = List(false)
      val qt = List(true) ++ BasicEncodingFunctions.runLengthEncode(xor(mt, leftShift(mt)).reverse)
      val ut = List(true) ++ BasicEncodingFunctions.countEncode(st.f) ++ it
      lemmaDecodeFields(st, it, mt, List(false), Nil[Boolean](), 0, Nil[Boolean](), Nil[Boolean](), Nil[Boolean](), false, true, true, qt, ut, mt)
    })

    val vtBits = BasicEncodingFunctions.encodeNBits(vt, 4, BasicEncodingFunctions.pow2Fast(4))
    val rle = BasicEncodingFunctions.runLengthEncode(xt)
    val afterHt = qt ++ ut
    val afterCt = List(dt) ++ afterHt
    val afterKt = ct ++ afterCt
    val afterEt = kt ++ afterKt
    val afterVt = et ++ afterEt
    val afterXt = vtBits ++ afterVt
    val ot = rle ++ afterXt

    // h_t
    BasicEncodingFunctions.lemmaRunLengthEncodingSizeCorrectWithSuffix(xt, afterXt)
    ListUtils.lemmaSplitAtIndexConcatSize(rle, afterXt, rle.size)
    BasicEncodingFunctions.lemmarunLengthEncodeRoundTrip(xt)

    assert(vtBits.size == 4)
    ListUtils.lemmaSplitAtIndexConcatSize(vtBits, afterVt, 4)
    BasicEncodingFunctions.lemmaEncodeNBitsDecodeNBitsRoundTrip(vt, 4, BasicEncodingFunctions.pow2Fast(4), vtBits)
    assert(BasicEncodingFunctions.decodeNBits(vtBits) == vt)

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
        not(BasicEncodingFunctions.bitInsertionFunction(not(st.mtMinusOne).reverse, xt, ytDecoded)).reverse
    assert(ft || mtFromHt == mt)

    // q_t
    val diffEncoded = BasicEncodingFunctions.runLengthEncode(xor(mt, leftShift(mt)).reverse)
    val afterQt: List[Boolean] = ut
    lemmaDecodeQt(st, mt, mtFromHt, dt, ft, qt, ut)

    // u_t
    val utBody: List[Boolean] = if dt then ut else ut.tail
    if rt then {
      assert(utBody == BasicEncodingFunctions.countEncode(st.f) ++ it)
      BasicEncodingFunctions.lemmaCountEncodeDecodeRoundTripWithSuffix(st.f, it)
    } else {
      BasicEncodingFunctions.lemmaBitExtractionSize(it, selector)
      BasicEncodingFunctions.lemmaBitInsertionExtraction(it, st.itMinusOne, selector)
    }

    lemmaDecodeChain(st, ot, it, mt, mtFromHt,
      rle.size, rle, afterXt, xt,
      vtBits, afterVt, vt,
      et, afterEt, kt, afterKt, ct, afterCt,
      dt, afterHt, ft, diffEncoded.size, diffEncoded, afterQt, utBody, selector)
  }.ensuring(_ => {
    val rle = BasicEncodingFunctions.runLengthEncode(xt)
    val vtBits = BasicEncodingFunctions.encodeNBits(vt, 4, BasicEncodingFunctions.pow2Fast(4))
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
    BasicEncodingFunctions.lemmaBitExtractionSize(not(mt).reverse, xt)
    BasicEncodingFunctions.lemmaBitInsertionExtraction(not(mt).reverse, not(mtMinusOne).reverse, xt)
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
    BasicEncodingFunctions.lemmaBitExtractionSize(not(mt).reverse, xt)
    ((ds.isEmpty || isAllZero(xt)) ==> (xor(mtMinusOne, xt.reverse) == mt)) &&
    not(BasicEncodingFunctions.bitInsertionFunction(not(mtMinusOne).reverse, xt, BasicEncodingFunctions.bitExtractionFunction(not(mt).reverse, xt))).reverse == mt
  })

  /** For t > 0, the mask covers every bit that changed since I_{t-1} (bluebook section 4.2), so the bits outside of it can be copied from I_{t-1}. */
  @ghost @inlineOnce @opaque
  def lemmaInputChangesInsideMask(params: CompressionState, it: List[Boolean], pt: Boolean): Unit = {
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
  def lemmaDecodeOutputVector(params: CompressionState, it: List[Boolean], pt: Boolean, ft: Boolean, rt: Boolean, robustnessT: BigInt): Unit = {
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
    val yt: List[Boolean] = BasicEncodingFunctions.bitExtractionFunction(not(mt).reverse, xt)
    val vt: BigInt = Encoder.compVt(params, robustnessT)
    assert(vt + 1 <= params.pts.size + 1 || params.pts.size == params.t)
    val et: List[Boolean] = if vt == 0 || isAllZero(xt) then List[Boolean]() else if isAllZero(yt) && vt > 0 && !isAllZero(xt) then List(false) else List(true)
    val kt: List[Boolean] = if vt == 0 || isAllZero(xt) || isAllZero(yt) then List[Boolean]() else yt
    val ct: List[Boolean] = if kt.isEmpty then List[Boolean]() else if !kt.isEmpty && !params.ptSetMoreThanOnceInHistory(pt, vt + 1) then List(false) else List(true)
    val dt: Boolean = Encoder.compDt(ft, rt)
    val rle = BasicEncodingFunctions.runLengthEncode(xt)
    val vtBits = BasicEncodingFunctions.encodeNBits(vt, 4, BasicEncodingFunctions.pow2Fast(4))
    val ht: List[Boolean] = rle ++ vtBits ++ et ++ kt ++ ct ++ List(dt)
    val qt: List[Boolean] =
      if dt then
        List[Boolean]()
      else if ft then
        List(true) ++ BasicEncodingFunctions.runLengthEncode(xor(mt, leftShift(mt)).reverse)
      else
        List(false)
    val ut: List[Boolean] =
      if dt && ct == List(true) then
        BasicEncodingFunctions.bitExtractionFunction(it, or(xt.reverse, mt))
      else if dt && ct != List(true) then
        BasicEncodingFunctions.bitExtractionFunction(it, mt)
      else if rt then
        List(true) ++ BasicEncodingFunctions.countEncode(f) ++ it
      else if !rt && ft && ct == List(true) then
        List(false) ++ BasicEncodingFunctions.bitExtractionFunction(it, or(xt.reverse, mt))
      else
        List(false) ++ BasicEncodingFunctions.bitExtractionFunction(it, mt)
    assert(Encoder.outputVector(params, it, pt, ft, rt, robustnessT) == (ht ++ qt ++ ut, bt, mt, dvect))

    val selector: List[Boolean] = if (dt || ft) && ct == List(true) then or(xt.reverse, mt) else mt
    BasicEncodingFunctions.lemmaBitExtractionSize(not(mt).reverse, xt)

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

}
