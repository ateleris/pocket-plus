package pocket.specification

import stainless.lang.{ghost => ghostExpr, Option, None, Some, *}
import stainless.annotation.*
import stainless.collection.*
import stainless.lang.StaticChecks.*
import BitVectors.*

/**
  * Encoder: mask update (bluebook section 4) and encoding (bluebook section 5.3).
  */
object Encoder {
  import EncoderState.build0
  import EncDecUtils.{isAllZero, MAX_R}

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
  def updateMaskAndBuild(params: EncoderState, it: List[Boolean], pt: Boolean): (List[Boolean], List[Boolean]) = {
    require(params.f == it.size)
    ghostExpr(params.lemmaInvariant())
    updateVectors(params.f, params.t > 0, params.itMinusOne, params.btMinusOne, params.mtMinusOne, it, pt)
  }.ensuring(res => res._1.size == params.f && res._2.size == params.f)

  /** At t = 0 the previous mask already holds M_0. */
  def updateVectors(f: BigInt, started: Boolean, previousInput: List[Boolean], previousBuild: List[Boolean],
                    previousMask: List[Boolean], it: List[Boolean], pt: Boolean): (List[Boolean], List[Boolean]) = {
    require(f >= 1 && f <= RunLengthEncDec.MAX_F && it.size == f && previousInput.size == f && previousBuild.size == f && previousMask.size == f)
    if (pt == false) {
      val newBuild: List[Boolean] with newBuild.size == f = if started then or(xor(it, previousInput), previousBuild) else build0(f)
      val newMask: List[Boolean] with newMask.size == f = if started then or(xor(it, previousInput), previousMask) else previousMask
      (newBuild, newMask)
    } else {
      val newBuild: List[Boolean] with newBuild.size == f = build0(f)
      val newMask: List[Boolean] with newMask.size == f = if started then or(xor(it, previousInput), previousBuild) else previousMask
      (newBuild, newMask)
    }: (List[Boolean], List[Boolean])
  }.ensuring(res => res._1.size == f && res._2.size == f)

  /** D_t is zero at startup. Later it marks the positions where the mask changed
    * since the previous step (blue book section 4.2.3).
    */
  def changeVector(started: Boolean, previousMask: List[Boolean], mt: List[Boolean]): List[Boolean] = {
    require(1 <= mt.size && mt.size <= RunLengthEncDec.MAX_F && previousMask.size == mt.size)
    if started then xor(mt, previousMask) else build0(mt.size)
  }.ensuring(res => res.size == mt.size)

  def updateChangeVector(params: EncoderState, mt: List[Boolean]): List[Boolean] = {
    require(params.f == mt.size)
    ghostExpr(params.lemmaInvariant())
    changeVector(params.t > 0, params.mtMinusOne, mt)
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
    * Encodes a trace of input vectors, one Encoder.step per vector, threading the encoder state. The i-th
    * step uses the i-th element of each parameter list. Returns the packets, in order, and the final state.
    */
  def encodeTrace(startParams: EncoderState, inputVectors: List[List[Boolean]], ptTrace: List[Boolean], ftTrace: List[Boolean], rtTrace: List[Boolean], robustnessTTrace: List[BigInt]): (List[List[Boolean]], EncoderState) = {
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
    * bluebook section 3.3.2), and derives the EncoderState for step t+1 from the resulting
    * mask/build/change state. For t <= R_t the blue book requires ft = rt = 1. The state keeps the
    * last min(t, 15) D_t's and p_t's, which is enough for any R_t (C_t is computed from `dts`, see compVt).
    * 
    * @param params EncoderState at time step t
    * @param it input vector to compress at time step t
    * @param pt new-mask flag for this step (bluebook section 3.3.2) indicating whether the mask should be updated according to new predictable bits
    * @param ft send-mask flag for this step (bluebook section 3.3.2) indicating whether the mask should be sent in the output vector (must be true if t <= R_t)
    * @param rt uncompressed flag for this step (bluebook section 3.3.2) indicating whether the input vector should be sent uncompressed in the output vector (must be true if t <= R_t)
    * @param robustnessT robustness level for this step (also called R_t) (bluebook section 3.3.2), which is the number of previous steps to consider when computing the X_t vector
    */
  def step(params: EncoderState, it: List[Boolean], pt: Boolean, ft: Boolean, rt: Boolean, robustnessT: BigInt): (List[Boolean], EncoderState) = {
    require(params.f == it.size)
    require(0 <= robustnessT && robustnessT <= MAX_R)
    require(params.t > robustnessT || (ft && rt)) // bluebook 3.3.2 c) and d)
    // The initial state (t = 0) with R_t = 1: the preconditions and the invariant of the state are
    // satisfiable when t < R_t (issue #15).
    requireWitness(step(
      EncoderState(t = 0, f = 1, m0 = List(false), pts = Nil[Boolean](), itMinusOne = List(false), btMinusOne = List(false), mtMinusOne = List(false), dts = Nil[List[Boolean]]()),
      List(false), false, true, true, 1))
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
      assert(1 <= params.f && params.f <= RunLengthEncDec.MAX_F)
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
    val nextParams = EncoderState(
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
  def outputVector(params: EncoderState, it: List[Boolean], pt: Boolean, ft: Boolean, rt: Boolean, robustnessT: BigInt): (List[Boolean], List[Boolean], List[Boolean], List[Boolean]) = {
    require(params.f == it.size)
    require(0 <= robustnessT && robustnessT <= MAX_R)
    val (bt, mt) = updateMaskAndBuild(params, it, pt)
    val dvect = updateChangeVector(params, mt)
    ghostExpr(params.lemmaInvariant())
    val recent = params.dts.take(robustnessT)
    ghostExpr(ListSpecs.contentSubsetPreservesForall(params.dts, recent, (dv: List[Boolean]) => dv.size == params.f))
    val packet = assemblePacket(params.f, it, pt, ft, rt, mt, dvect, recent, compVt(params, robustnessT), params.pts)
    (packet, bt, mt, dvect)
  }

  /** Both encoders supply exactly the previous R_t changes available for X_t and the value of V_t. */
  def assemblePacket(f: BigInt, it: List[Boolean], pt: Boolean, ft: Boolean, rt: Boolean,
                     mt: List[Boolean], dvect: List[Boolean], recent: List[List[Boolean]],
                     vt: BigInt, pts: List[Boolean]): List[Boolean] = {
    require(1 <= f && f <= RunLengthEncDec.MAX_F && it.size == f && mt.size == f && dvect.size == f)
    require(recent.forall(dv => dv.size == f) && 0 <= vt && vt < 16)
    ghostExpr(ListSpecs.listAppendValidProp(List(dvect), recent, (dv: List[Boolean]) => dv.size == f))
    val xt = ListUtils.reverse(or(f, recent ++ List(dvect)))
    val yt = RunLengthEncDec.bitExtractionFunction(ListUtils.reverse(not(mt)), xt)
    val et: List[Boolean] with et.isEmpty || et.size == 1 = if vt == 0 || isAllZero(xt) then List[Boolean]() else if isAllZero(yt) && vt > 0 && !isAllZero(xt) then List(false) else List(true)
    val kt: List[Boolean] with kt.isEmpty || kt == yt = if vt == 0 || isAllZero(xt) || isAllZero(yt) then List[Boolean]() else yt
    val ct: List[Boolean] with ct.isEmpty || ct.size == 1 = if kt.isEmpty then List[Boolean]() else if !kt.isEmpty && !EncoderState.ptSetMoreThanOnce(pts, pt, vt + 1) then List(false) else List(true)
    val dt: Boolean = compDt(ft, rt)
    val ht: List[Boolean] = RunLengthEncDec.runLengthEncode(xt) ++ RunLengthEncDec.encodeNBits(vt, 4, RunLengthEncDec.pow2Fast(4)) ++ et ++ kt ++ ct ++ List(dt)

    // qt computation
    val qt: List[Boolean] = 
      if dt then 
        List[Boolean]() 
      else if ft then
        List(true) ++ RunLengthEncDec.runLengthEncode(ListUtils.reverse(xor(mt, leftShift(mt))))
      else 
        List(false) 

    // ut computation
    val ut: List[Boolean] = 
      if dt && ct == List(true) then
        RunLengthEncDec.bitExtractionFunction(it, or(ListUtils.reverse(xt), mt))
      else if dt && ct != List(true) then
        RunLengthEncDec.bitExtractionFunction(it, mt)
      else if rt then
        List(true) ++ RunLengthEncDec.countEncode(f) ++ it
      else if !rt && ft && ct == List(true) then
        List(false) ++ RunLengthEncDec.bitExtractionFunction(it, or(ListUtils.reverse(xt), mt))
      else
        List(false) ++ RunLengthEncDec.bitExtractionFunction(it, mt)

    ht ++ qt ++ ut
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
  def compVt(params: EncoderState, robustnessT: BigInt): BigInt = {
    require(0 <= robustnessT && robustnessT <= MAX_R)
    ghostExpr(params.lemmaInvariant())
    if params.t - robustnessT <= 0 then robustnessT else robustnessT + params.dts.drop(robustnessT).takeWhile(isAllZero).size
  }.ensuring(res => 0 <= res && res <= 15)
}
