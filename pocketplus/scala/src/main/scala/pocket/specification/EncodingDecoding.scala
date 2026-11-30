package pocket.specification

import stainless.lang.{ghost => ghostExpr, Option, None, Some, *}
import stainless.annotation.*
import stainless.collection.*
import stainless.lang.StaticChecks.*
import Utils.*

object PocketExecSpec {

  /** Whether a D_t vector represents "no change" (all bits zero). Named (rather than an inline
    * lambda) so every `takeWhile(isAllZero)` call site refers to the exact same function value for easier 
    * verification. */
  def isAllZero(dv: List[Boolean]): Boolean = dv.forall(b => b == false)

  /** Maximum robustness level R_t (bluebook 3.3.2). */
  val MAX_R: BigInt = 7

  def paramsInvariant(t: BigInt, f: BigInt, m0: List[Boolean], pts: List[Boolean], itMinusOne: List[Boolean], btMinusOne: List[Boolean], mtMinusOne: List[Boolean], dts: List[List[Boolean]]): Boolean = {
      (t >= 0)
      && (1 <= f && f <= BasicEncodingFunctions.MAX_F)
      && (m0.size == f)
      && (pts.size == min(t, 15)) // pts is the history of the previous new-mask flags p_{t-1}, p_{t-2}, ..., newest first (the current p_t is an input of the step): V_t <= 15, so the last min(t,15) are enough for eq. 20 for any R_t.
      && (itMinusOne.size == f)
      && (btMinusOne.size == f && (if t == 0 then btMinusOne == build0(f) else true))
      && (mtMinusOne.size == f && (if t == 0 then mtMinusOne == m0 else true))
      && (dts.forall(dv => dv.size == f) && dts.size == min(t, 15)) // last min(t,15) D_t's, newest first: enough history to compute both X_t (first R_t of them) and C_t (5.3.2.2, eq. 14) for any R_t

    }
  /**
    * Compression parameters as defined in the blue book (Section 3.3.2, page 3-4).
    * 
    * Note from the bluebook:
    *  The values of user-specified parameters Mo, Rt, ft, Pt, and it need not be known
    *  in advance, or communicated via means external to the compressor, for successful decompression.
    *
    * @param t current time step, starting from 0
    * @param f size of the vectors, in bits
    * @param m0 initial mask, a bit sequence of length f
    * @param pts history of the previous "new mask" flags p_{t-1}, p_{t-2}, ... (the last min(t, 15) of them), needed to compute c_t in the encoding step (eq 20 in bluebook section 5.3.3.1). Head is p_{t-1}; the current p_t is an input of the step.
    *           The unpredictable bits in the mask cannot be classified as predictable unless this flag is set by the user to true (bluebook section 2.1)
    * @param itMinusOne input vector at time step t-1
    * @param btMinusOne build vector at time step t-1
    * @param mtMinusOne mask vector at time step t-1
    * @param dts last min(t, 15) D_t's (used to compute X_t and C_t during encoding). The head is them most recent element, and at most D_{t-1}. This is NOT a parameter but some state.
    */
  case class CompressionState(t: BigInt, f: BigInt, m0: List[Boolean], pts: List[Boolean], itMinusOne: List[Boolean], btMinusOne: List[Boolean], mtMinusOne: List[Boolean], dts: List[List[Boolean]]) {
    require(paramsInvariant(t, f, m0, pts, itMinusOne, btMinusOne, mtMinusOne, dts))

    /** Whether the new-mask flag was set to one more than once over the current step (flag `pt`) and the
      * previous historyLength - 1 steps (bluebook eq. 20). If the window is longer than elapsed time, pts must
      * hold the whole history (pts.size == t). */
    def ptSetMoreThanOnceInHistory(pt: Boolean, historyLength: BigInt): Boolean = {
      require(historyLength >= 1 && (historyLength <= pts.size + 1 || pts.size == t))
      Cons(pt, pts).take(historyLength).count(b => b == true) > 1
    }

    @ghost
    @inlineOnce
    def lemmaInvariant(): Unit = {}.ensuring(_ => paramsInvariant(t, f, m0, pts, itMinusOne, btMinusOne, mtMinusOne, dts))
  }

  /**
  * Decompressor state at time step t. Unlike CompressionState it carries no user-specified
  * parameter (M_0, R_t, p_t, f_t, r_t): the blue book guarantees they are all recoverable from the
  * output vectors (section 3.1 and note of 3.3.2). Given F, the decompressor only needs the last
  * reconstructed vector and a mask synchronized with the compressor's (section 2.1, a and b).
  *
  * @param t current time step, starting from 0
  * @param f size of the vectors, in bits
  * @param itMinusOne last reconstructed input vector, I_{t-1}
  * @param mtMinusOne mask vector at time step t-1, M_{t-1}
  */
  case class DecompressionState(t: BigInt, f: BigInt, itMinusOne: List[Boolean], mtMinusOne: List[Boolean]) {
    require(t >= 0 && 1 <= f && f <= BasicEncodingFunctions.MAX_F && itMinusOne.size == f && mtMinusOne.size == f)
  }

  /**
    * Initial Build (B_0) vector, as defined in bluebook section 4.1 page 4-1.
    * 
    * f is the length of the vector, which is the length of compressed vectors.
    *
    * @param f
    */
  def build0(f: BigInt): List[Boolean] = {
    require(1 <= f && f <= BasicEncodingFunctions.MAX_F)
    List.fill(f)(false)
  }


  /**
    * The part of the compressor's state that the decompressor can track from the output vectors alone.
    * The remaining fields cannot be recovered: p_t and B_{t-1} never reach the output (different
    * histories can yield identical output vectors), and f_{t+1}, r_{t+1} are only known once o_{t+1}
    * arrives.
    */
  def decoderView(params: CompressionState): DecompressionState = {
    ghostExpr(params.lemmaInvariant())
    DecompressionState(params.t, params.f, params.itMinusOne, params.mtMinusOne)
  }

  /**
    * The decompressor is synchronized with the compressor when it holds the compressor's decoder view.
    * At t = 0 only t and f must match: f_0 = r_0 = 1 (section 3.3.2), so the first output vector
    * carries both the full mask and the uncompressed input.
    */
  def inSync(params: CompressionState, st: DecompressionState): Boolean = {
    params.t == st.t && params.f == st.f && (params.t == 0 || decoderView(params) == st)
  }
}

/**
  * Compressor: mask update (bluebook section 4) and encoding (bluebook section 5.3).
  */
object Encoder {
  import PocketExecSpec.{CompressionState, build0, isAllZero, MAX_R}

  /**
    * Compute the new mask and the new build vector for the given time step t, based on the previous build and mask vectors, and the current input vector.
    * The procedure is defined in the blue book (Section 4.2, page 4-1).
    *
    * @param t
    * @param params
    * @param itMinusOne
    * @param it
    * @param btMinusOne
    * @param mtMinusOne
    * @return
    */
  def updateMaskAndBuild(params: CompressionState, it: List[Boolean], pt: Boolean): (List[Boolean], List[Boolean]) = {
    require(params.f == it.size)
    if (pt == false) {
      val newBuild: List[Boolean] with newBuild.size == params.f = if params.t > 0 then or(xor(it, params.itMinusOne), params.btMinusOne) else build0(params.f)
      val newMask: List[Boolean] with newMask.size == params.f = if params.t > 0 then or(xor(it, params.itMinusOne), params.mtMinusOne) else params.m0
      (newBuild, newMask)
    } else {
      val newBuild: List[Boolean] with newBuild.size == params.f = build0(params.f)
      val newMask: List[Boolean] with newMask.size == params.f = if params.t > 0 then or(xor(it, params.itMinusOne), params.btMinusOne) else params.m0
      (newBuild, newMask)
    }: (List[Boolean], List[Boolean])
  }.ensuring(res => res._1.size == params.f && res._2.size == params.f)

  /**
    * Change vector update computation, defined in bluebook section 4.2.3.
    * 
    * This is the D_t vector.
    *
    * @param params
    * @param mt
    */
  def updateChangeVector(params: CompressionState, mt: List[Boolean]): List[Boolean] = {
    require(params.f == mt.size)
    if params.t > 0 then xor(mt, params.mtMinusOne) else build0(params.f)
  }.ensuring(res => res.size == params.f)


  /**
    * The user-specified parameters of a trace are valid for Encoder.step at every step: the trace starts at
    * time step t, and the i-th step (time t + i) uses the i-th element of each list.
    */
  def paramsTraceValid(t: BigInt, ftTrace: List[Boolean], rtTrace: List[Boolean], robustnessTTrace: List[BigInt]): Boolean = {
    require(ftTrace.size == rtTrace.size && ftTrace.size == robustnessTTrace.size)
    decreases(ftTrace)
    ftTrace match {
      case Nil() => true
      case Cons(ft, ftTail) =>
        val rt = rtTrace.head
        val robustnessT = robustnessTTrace.head
        0 <= robustnessT && robustnessT <= MAX_R
        && (t > robustnessT || (ft && rt)) // Encoder.step's precondition (bluebook 3.3.2 c) and d))
        && paramsTraceValid(t + 1, ftTail, rtTrace.tail, robustnessTTrace.tail)
    }
  }

  /**
    * Encodes a trace of input vectors, one Encoder.step per vector, threading the compression state. The i-th
    * step uses the i-th element of each parameter list. Returns the packets, in order, and the final state.
    */
  def encodeTrace(startParams: CompressionState, inputVectors: List[List[Boolean]], ptTrace: List[Boolean], ftTrace: List[Boolean], rtTrace: List[Boolean], robustnessTTrace: List[BigInt]): (List[List[Boolean]], CompressionState) = {
    require(inputVectors.size == ptTrace.size && inputVectors.size == ftTrace.size && inputVectors.size == rtTrace.size && inputVectors.size == robustnessTTrace.size)
    require(inputVectors.forall(it => it.size == startParams.f))
    require(paramsTraceValid(startParams.t, ftTrace, rtTrace, robustnessTTrace))
    decreases(inputVectors)
    inputVectors match {
      case Nil() => (List[List[Boolean]](), startParams)
      case Cons(it, tail) =>
        val (packet, nextParams) = step(startParams, it, ptTrace.head, ftTrace.head, rtTrace.head, robustnessTTrace.head)
        val (restPackets, finalParams) = encodeTrace(nextParams, tail, ptTrace.tail, ftTrace.tail, rtTrace.tail, robustnessTTrace.tail)
        (Cons(packet, restPackets), finalParams)
    }
  }.ensuring(res => res._1.size == inputVectors.size)

  /**
    * Advances one step: encodes `it` under `params` with the user-specified parameters of this step
    * (robustness level `robustnessT`, new-mask flag `pt`, send-mask flag `ft`, uncompressed flag `rt`,
    * bluebook section 3.3.2), and derives the CompressionState for step t+1 from the resulting
    * mask/build/change state. For t <= R_t the blue book requires ft = rt = 1. The state keeps the
    * last min(t, 15) D_t's and p_t's, which is enough for any R_t (C_t is computed from `dts`, see compVt).
    * 
    * @param params CompressionState at time step t
    * @param it input vector to compress at time step t
    * @param pt new-mask flag for this step (bluebook section 3.3.2) indicating whether the mask should be updated according to new predictable bits
    * @param ft send-mask flag for this step (bluebook section 3.3.2) indicating whether the mask should be sent in the output vector (must be true if t <= R_t)
    * @param rt uncompressed flag for this step (bluebook section 3.3.2) indicating whether the input vector should be sent uncompressed in the output vector (must be true if t <= R_t)
    * @param robustnessT robustness level for this step (also called R_t) (bluebook section 3.3.2), which is the number of previous steps to consider when computing the X_t vector
    */
  def step(params: CompressionState, it: List[Boolean], pt: Boolean, ft: Boolean, rt: Boolean, robustnessT: BigInt): (List[Boolean], CompressionState) = {
    require(params.f == it.size)
    require(0 <= robustnessT && robustnessT <= MAX_R)
    require(params.t > robustnessT || (ft && rt)) // bluebook 3.3.2 c) and d)
    val (packet, bt, mt, dvect) = outputVector(params, it, pt, ft, rt, robustnessT)
    val tNext = params.t + 1
    val consDts = Cons(dvect, params.dts)
    val newDts = consDts.take(min(tNext, 15))
    assert(newDts.size <= min(tNext, 15))
    assert(newDts.size <= 15)
    val newPts = Cons(pt, params.pts).take(min(tNext, 15))

    ghostExpr({
      params.lemmaInvariant()
      assert(tNext >= 0)
      assert(1 <= params.f && params.f <= BasicEncodingFunctions.MAX_F)
      assert(params.m0.size == params.f)
      assert(newPts.size == min(tNext, 15))
      assert(it.size == params.f)
      assert(bt.size == params.f && (if tNext == 0 then bt == build0(params.f) else true))
      assert(mt.size == params.f && (if tNext == 0 then mt == params.m0 else true))
      assert(dvect.size == params.f)
      assert(consDts.forall(dv => dv.size == params.f))
      ListSpecs.contentSubsetPreservesForall(consDts, newDts, (dv: List[Boolean]) => dv.size == params.f)
      assert(newDts.forall(dv => dv.size == params.f) && newDts.size == min(tNext, 15))
    })
    val nextParams = CompressionState(
      t = tNext, f = params.f, m0 = params.m0,
      pts = newPts,
      itMinusOne = it, btMinusOne = bt, mtMinusOne = mt, dts = newDts
    )
    (packet, nextParams)
  }.ensuring(res => 
    res._2.t == params.t + 1 && 
    res._2.itMinusOne == it
  )

  /**
    * Computes the output vector for the given time step, along with the resulting build (B_t),
    * mask (M_t) and change (D_t) vectors, so the caller can advance to time step t+1 without
    * recomputing them.
    *
    * @param params
    * @param it
    * @return (output vector, bt, mt, dvect)
    */
  def outputVector(params: CompressionState, it: List[Boolean], pt: Boolean, ft: Boolean, rt: Boolean, robustnessT: BigInt): (List[Boolean], List[Boolean], List[Boolean], List[Boolean]) = {
    require(params.f == it.size)
    require(0 <= robustnessT && robustnessT <= MAX_R)
    val (bt, mt) = updateMaskAndBuild(params, it, pt)
    val dvect = updateChangeVector(params, mt)
    // ht computation
    // X_T represents all the bit positions that became "unpredictable" during the last R_t + 1 cycles, i.e., if R_t = 0 then X_t = D_t so the changes between t-1 and t, and otherwise, betwee t-R_t and t.
    ghostExpr({
      params.lemmaInvariant()
      assert(params.dts.forall(dv => dv.size == params.f))
      ListSpecs.contentSubsetPreservesForall(params.dts, params.dts.take(robustnessT), (dv: List[Boolean]) => dv.size == params.f)
      assert(params.dts.take(robustnessT).forall(dv => dv.size == params.f))
      assert(dvect.size == params.f)
      ListSpecs.listAppendValidProp(List(dvect), params.dts.take(robustnessT), (dv: List[Boolean]) => dv.size == params.f)
      assert((params.dts.take(robustnessT) ++ List(dvect)).forall(dv => dv.size == params.f))
    })
    val xt: List[Boolean] with xt.size == params.f = or(params.f, (params.dts.take(robustnessT) ++ List(dvect))).reverse.asInstanceOf[{r: List[Boolean] with r.size == params.f }] // X_t = OR of the last robustnessT D_t's plus the current one; dts may hold more (up to 15) for C_t's benefit, so take only what X_t needs.
    val yt: List[Boolean] = BasicEncodingFunctions.bitExtractionFunction(not(mt).reverse, xt)
    val vt: BigInt = compVt(params, robustnessT)
    assert(0 <= vt && vt < 16)
    ghostExpr(params.lemmaInvariant())
    assert(vt + 1 <= params.pts.size + 1 || params.pts.size == params.t)
    val et: List[Boolean] with et.isEmpty || et.size == 1 = if vt == 0 || isAllZero(xt) then List[Boolean]() else if isAllZero(yt) && vt > 0 && !isAllZero(xt) then List(false) else List(true)
    val kt: List[Boolean] with kt.isEmpty || kt == yt = if vt == 0 || isAllZero(xt) || isAllZero(yt) then List[Boolean]() else yt
    val ct: List[Boolean] with ct.isEmpty || ct.size == 1 = if kt.isEmpty then List[Boolean]() else if !kt.isEmpty && !params.ptSetMoreThanOnceInHistory(pt, vt + 1) then List(false) else List(true)
    val dt: Boolean = compDt(ft, rt)
    val ht: List[Boolean] = BasicEncodingFunctions.runLengthEncode(xt) ++ BasicEncodingFunctions.encodeNBits(vt, 4, BasicEncodingFunctions.pow2Fast(4)) ++ et ++ kt ++ ct ++ List(dt)

    // qt computation
    val qt: List[Boolean] = 
      if dt then 
        List[Boolean]() 
      else if ft then
        List(true) ++ BasicEncodingFunctions.runLengthEncode(xor(mt, leftShift(mt)).reverse)
      else 
        List(false) 

    // ut computation
    val ut: List[Boolean] = 
      if dt && ct == List(true) then
        BasicEncodingFunctions.bitExtractionFunction(it, or(xt.reverse, mt))
      else if dt && ct != List(true) then
        BasicEncodingFunctions.bitExtractionFunction(it, mt)
      else if rt then
        List(true) ++ BasicEncodingFunctions.countEncode(params.f) ++ it
      else if !rt && ft && ct == List(true) then
        List(false) ++ BasicEncodingFunctions.bitExtractionFunction(it, or(xt.reverse, mt))
      else
        List(false) ++ BasicEncodingFunctions.bitExtractionFunction(it, mt)

    // final output vector
    (ht ++ qt ++ ut, bt, mt, dvect)
  }
  // --------------------------------------------------------------- INTERMEDIATE CALCULATIONS SECTION 5.3.2 ---------------------------------------------------------------

  /**
    * For t >= 0, d_t is defined in bluebook section 5.3.2.1, page 5-3 as
    * if ft == false and rt == false, then d_t = 1, else d_t = 0.
    *
    * @param params
    */
  def compDt(ft: Boolean, rt: Boolean): Boolean = !ft && !rt

  /**
    * Bluebook section 5.3.2.2, eq. 14: V_t = R_t if t - R_t <= 0, R_t + C_t otherwise, where C_t is the
    * maximum integer <= min(t, 15) - R_t such that D_t' = 0 for t' in {t - R_t - 1, ..., t - R_t - C_t}.
    * dts holds D_{t-1}, D_{t-2}, ... (min(t, 15) of them), so dts.drop(R_t) starts at D_{t-R_t-1} and has
    * min(t, 15) - R_t elements: C_t is the length of its leading all-zero run.
    *
    * @param params
    * @param robustnessT R_t
    */
  def compVt(params: CompressionState, robustnessT: BigInt): BigInt = {
    require(0 <= robustnessT && robustnessT <= MAX_R)
    ghostExpr(params.lemmaInvariant())
    if params.t - robustnessT <= 0 then robustnessT else robustnessT + params.dts.drop(robustnessT).takeWhile(isAllZero).size
  }.ensuring(res => 0 <= res && res <= 15)
}

/**
  * Decompressor: inverts Encoder.step using only the output vectors (bluebook section 2.1).
  */
object Decoder {
  import PocketExecSpec.{DecompressionState, isAllZero}
  /**
    * Mirror of Encoder.step: consumes one output vector o_t of the given length, and returns
    * the reconstructed input vector I_t, the state for step t+1. If the vector o_t is not a well formed packet
    * for the given state, returns None and leaves the state unchanged.
    * IMPORTANT: /!\ This function assumes that the received o_t is the whole packet to decode.
    */
  def step(st: DecompressionState, ot: List[Boolean]): (Option[List[Boolean]], DecompressionState) = {
    decodeOutputVector(st, ot) match {
      case Some((it, mt)) => (Some(it), DecompressionState(st.t + 1, st.f, it, mt))
      case None() => (None(), st)
    }: (Option[List[Boolean]], DecompressionState)
  }.ensuring(res => res match {
    case (Some(it), nextSt) => nextSt.t == st.t + 1 && nextSt.f == st.f && nextSt.itMinusOne == it && it.size == st.f
    case (None(), nextSt) => nextSt == st
  })

  /**
    * Counterpart of Encoder.encodeTrace: decodes the packets one after the other with Decoder.step, threading
    * the decompression state. Returns one result per packet, in order: Some(I_t) if the packet decoded, None if
    * it is not well formed. A malformed packet leaves the state unchanged (as in Decoder.step) and decoding goes
    * on with the next packet, so the packets that decode successfully are still returned.
    *
    * @param startState decompression state before the first packet
    * @param packets output vectors o_t, o_{t+1}, ..., each one a whole packet
    */
  def decodeTrace(startState: DecompressionState, packets: List[List[Boolean]]): (List[Option[List[Boolean]]], DecompressionState) = {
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
  def decodeOutputVector(st: DecompressionState, ot: List[Boolean]): Option[(List[Boolean], List[Boolean])] = {
    // ht decoding
    val xtSize = BasicEncodingFunctions.runLengthEncodingSize(ot, st.f)
    if xtSize == -1 then None()
    else {
      val (xtEncoded, afterXt) = ot.splitAtIndex(xtSize)
      val xt: List[Boolean] = BasicEncodingFunctions.runLengthDecode(xtEncoded, st.f)
      if afterXt.size < 4 then None()
      else {
        val (vtBits, afterVt) = afterXt.splitAtIndex(4)
        val vt: BigInt = BasicEncodingFunctions.decodeNBits(vtBits)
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
                  xor(st.mtMinusOne, xt.reverse)
                else {
                  val yt: List[Boolean] = if et == List(true) then kt else List.fill(hammingWeight(xt))(false)
                  // Y_t = BE(NOT(M_t).reverse, X_t) (see Encoder.outputVector), so insert it back into NOT(M_{t-1}).reverse
                  not(BasicEncodingFunctions.bitInsertionFunction(not(st.mtMinusOne).reverse, xt, yt)).reverse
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
                  val mtDiffSize = BasicEncodingFunctions.runLengthEncodingSize(afterHt.tail, st.f)
                  if mtDiffSize == -1 then None()
                  else {
                    val (mtDiffEncoded, afterQt) = afterHt.tail.splitAtIndex(mtDiffSize)
                    Some((true, maskFromDiff(BasicEncodingFunctions.runLengthDecode(mtDiffEncoded, st.f).reverse), afterQt))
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
                        val (count, it) = BasicEncodingFunctions.countDecodePrefix(ut)
                        if count == st.f && it.size == st.f then Some((it, mt)) else None()
                      }
                    } else {
                      val selector: List[Boolean] = if (dt || ft) && ct == List(true) then or(xt.reverse, mt) else mt
                      if ut.size == hammingWeight(selector) then
                        Some((BasicEncodingFunctions.bitInsertionFunction(st.itMinusOne, selector, ut), mt))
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
