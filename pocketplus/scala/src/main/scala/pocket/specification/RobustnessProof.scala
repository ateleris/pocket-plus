package pocket.specification

import stainless.lang.{ghost => ghostExpr, Option, None, Some, *}
import stainless.annotation.*
import stainless.collection.*
import stainless.lang.StaticChecks.*
import BitVectors.*

/**
  * Robustness of the round trip: after a loss of at most V_t packets (the effective robustness level, V_t >= R_t), the decoder reconstructs the next input
  * vector and is back in sync with the encoder (bluebook 3.3.2).
  */
object RobustnessProof {
  import EncDecUtils.{isAllZero, MAX_R}
  import DecoderState.decoderView
  import RoundTripProof.*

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
    // From a state that comes from a decoded vector (t > 0), the loss can be as long as V_t of the last vector.
    // From the state before the first vector (t = 0), only R_t: the decoder has no I_{-1}, and V_t counts D_0,
    // which is zero by definition, so it does not tell that the bits of I_0 are known.
    trace.size <= 1 + (
      if encoderStateBefore.t > 0 then effectiveRobustnessOfLast(encoderStateBefore, trace, ptTrace, ftTrace, rtTrace, robustnessTTrace)
      else robustnessTTrace.last)
  }

  /**
    * V_t of the last vector of the trace: the effective robustness level (bluebook 5.3.2.2) that the encoder
    * computes for it, from its state after the vectors before it. It is at least the R_t of that vector.
    */
  def effectiveRobustnessOfLast(cs: EncoderState, trace: List[List[Boolean]], ptTrace: List[Boolean], ftTrace: List[Boolean], rtTrace: List[Boolean], robustnessTTrace: List[BigInt]): BigInt = {
    require(trace.size == ptTrace.size && trace.size == ftTrace.size && trace.size == rtTrace.size && trace.size == robustnessTTrace.size)
    require(Encoder.paramsTraceValid(cs.t, ftTrace, rtTrace, robustnessTTrace))
    require(trace.forall(it => it.size == cs.f))
    require(trace.size >= 1)
    decreases(trace)
    trace match {
      case Cons(_, Nil()) => Encoder.compVt(cs, robustnessTTrace.head)
      case Cons(it, tl) =>
        val nextCs = Encoder.step(cs, it, ptTrace.head, ftTrace.head, rtTrace.head, robustnessTTrace.head)._2
        effectiveRobustnessOfLast(nextCs, tl, ptTrace.tail, ftTrace.tail, rtTrace.tail, robustnessTTrace.tail)
    }
  }.ensuring(res => 0 <= res && res <= 15)

  inline def allUndefinedExceptLast(traceWithLoss: List[Option[List[Boolean]]]): Boolean = {
    traceWithLoss.size >= 1 &&
    traceWithLoss.last.isDefined &&
    traceWithLoss.init.forall(_.isEmpty)
  }

  def validTraceWithLoss(encoderStateBefore: EncoderState, trace: List[List[Boolean]], encodedTrace: List[List[Boolean]], traceWithLoss: List[Option[List[Boolean]]], ptTrace: List[Boolean], ftTrace: List[Boolean], rtTrace: List[Boolean], robustnessTTrace: List[BigInt]): Boolean = {
    require(trace.size == ptTrace.size && trace.size == ftTrace.size && trace.size == rtTrace.size && trace.size == robustnessTTrace.size)
    require(Encoder.paramsTraceValid(encoderStateBefore.t, ftTrace, rtTrace, robustnessTTrace))
    require(trace.forall(it => it.size == encoderStateBefore.f))
    require(encodedTrace == Encoder.encodeTrace(encoderStateBefore, trace, ptTrace, ftTrace, rtTrace, robustnessTTrace)._1)
    require(traceWithLoss.size == trace.size)
    decreases(trace.size)

    (trace, encodedTrace, traceWithLoss) match {
      case (Nil(), Nil(), Nil()) => true
      case (Cons(hd, tl), Cons(encodedHd, encodedTl), Cons(Some(packet), packetTl)) =>
        val encoderStateAfter = Encoder.step(encoderStateBefore, hd, ptTrace.head, ftTrace.head, rtTrace.head, robustnessTTrace.head)._2
        packet == encodedHd && validTraceWithLoss(encoderStateAfter, tl, encodedTl, packetTl, ptTrace.tail, ftTrace.tail, rtTrace.tail, robustnessTTrace.tail)

      case (Cons(_, _), Cons(_, _), Cons(None(), _)) =>
        // We are at the beginning of a loss: the section made of the lost packets and of the first packet received
        // after them is a valid trace around a loss, and the rest of the trace is checked from the encoder state
        // after this section.
        val lost = leadingLosses(traceWithLoss)
        if lost == traceWithLoss.size then false // The trace has to end with a packet that is received
        else {
          val n = lost + 1
          ghostExpr(lemmaEncodeTraceSplit(encoderStateBefore, trace, ptTrace, ftTrace, rtTrace, robustnessTTrace, n))
          val encoderStateAfter = Encoder.encodeTrace(encoderStateBefore, trace.take(n), ptTrace.take(n), ftTrace.take(n), rtTrace.take(n), robustnessTTrace.take(n))._2
          validTraceAroundLoss(encoderStateBefore, trace.take(n), encodedTrace.take(n), traceWithLoss.take(n), ptTrace.take(n), ftTrace.take(n), rtTrace.take(n), robustnessTTrace.take(n)) &&
          validTraceWithLoss(encoderStateAfter, trace.drop(n), encodedTrace.drop(n), traceWithLoss.drop(n), ptTrace.drop(n), ftTrace.drop(n), rtTrace.drop(n), robustnessTTrace.drop(n))
        }
    }
  }

  /** Number of packets lost at the beginning of the trace, before the first packet received. */
  def leadingLosses(traceWithLoss: List[Option[List[Boolean]]]): BigInt = {
    decreases(traceWithLoss)
    traceWithLoss match {
      case Cons(None(), tl) => 1 + leadingLosses(tl)
      case _ => BigInt(0)
    }
  }.ensuring(res => 0 <= res && res <= traceWithLoss.size)

  /**
    * Encoding a trace is encoding its first n vectors, then the others from the encoder state reached after them.
    * The two parts satisfy the preconditions of Encoder.encodeTrace.
    */
  @ghost @inlineOnce @opaque
  def lemmaEncodeTraceSplit(cs: EncoderState, trace: List[List[Boolean]], ptTrace: List[Boolean], ftTrace: List[Boolean], rtTrace: List[Boolean], robustnessTTrace: List[BigInt], n: BigInt): Unit = {
    require(trace.size == ptTrace.size && trace.size == ftTrace.size && trace.size == rtTrace.size && trace.size == robustnessTTrace.size)
    require(trace.forall(it => it.size == cs.f))
    require(Encoder.paramsTraceValid(cs.t, ftTrace, rtTrace, robustnessTTrace))
    require(0 <= n && n <= trace.size)
    decreases(n)
    if n > 0 then {
      val nextCs = Encoder.step(cs, trace.head, ptTrace.head, ftTrace.head, rtTrace.head, robustnessTTrace.head)._2
      lemmaEncodeTraceSplit(nextCs, trace.tail, ptTrace.tail, ftTrace.tail, rtTrace.tail, robustnessTTrace.tail, n - 1)
    }
  }.ensuring(_ =>
    trace.take(n).forall(it => it.size == cs.f) &&
    Encoder.paramsTraceValid(cs.t, ftTrace.take(n), rtTrace.take(n), robustnessTTrace.take(n)) && {
      val (prefix, mid) = Encoder.encodeTrace(cs, trace.take(n), ptTrace.take(n), ftTrace.take(n), rtTrace.take(n), robustnessTTrace.take(n))
      val (all, last) = Encoder.encodeTrace(cs, trace, ptTrace, ftTrace, rtTrace, robustnessTTrace)
      mid.f == cs.f && mid.t == cs.t + n &&
      trace.drop(n).forall(it => it.size == mid.f) &&
      Encoder.paramsTraceValid(mid.t, ftTrace.drop(n), rtTrace.drop(n), robustnessTTrace.drop(n)) &&
      all.take(n) == prefix && {
        val (suffix, lastOfSuffix) = Encoder.encodeTrace(mid, trace.drop(n), ptTrace.drop(n), ftTrace.drop(n), rtTrace.drop(n), robustnessTTrace.drop(n))
        all.drop(n) == suffix && last == lastOfSuffix
      }
    }
  )

   /**
    * Round trip across a loss: the decoder is in sync with the encoder before the trace, every packet of the trace
    * but the last one is lost, and the number of lost packets is at most the effective robustness level V_t of the last one
    * (bluebook 5.3.2.2; V_t >= R_t, see effectiveRobustnessOfLast), or at most its R_t if the trace starts at t = 0
    * (see validTraceAroundLoss).
    * Then the decoder, which decides by itself from V_t and the number of vectors it missed whether to keep what it
    * decodes (Decoder.stepWithLoss), accepts the last vector, reconstructs its input vector and is back in sync with
    * the encoder, with no vector counted as missed.
    *
    * The vectors are given alone, with nothing after them, and decoded with the yellow book rule on trailing bits
    * (Decoder.decodePrefix). The bound V_t is the one that Decoder.stepWithLoss applies.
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
    lemmaEqualWhereSelectIsZeroRefl(cs.mtMinusOne, orAll(cs.f, cs.dts.take(0)))
    if cs.t > 0 then {
      lemmaFillFalseIsAllZero(cs.f)
      lemmaInvBitsInit(cs.itMinusOne, cs.mtMinusOne, cs.btMinusOne, orAll(cs.f, cs.dts.take(0)), cs.pts.take(0).count(EncDecUtils.isTrue))
      assert(lossInvariant(cs, cs.itMinusOne, cs.mtMinusOne, 0))
    }
    lemmaRoundTripAfterLosses(cs, cs.itMinusOne, cs.mtMinusOne, 0, cs.t, trace, traceWithLoss, ptTrace, ftTrace, rtTrace, robustnessTTrace)
  }.ensuring(_ => {
    val (_, finalCs) = Encoder.encodeTrace(encoderStateBefore, trace, ptTrace, ftTrace, rtTrace, robustnessTTrace)
    val (decoded, finalDs) = Decoder.decodeTraceWithLoss(Decoder.DecoderStateWithLoss(DecoderState.decoderView(encoderStateBefore), 0), traceWithLoss, true)
    decoded.size == trace.size &&
    decoded.init.forall(_.isEmpty) &&
    decoded.last == Some(trace.last) &&
    finalDs == Decoder.DecoderStateWithLoss(DecoderState.decoderView(finalCs), 0)
  })

  /**
    * The decoder reconstructed every input vector whose packet was received, and nothing for the lost ones.
    */
  def decodedExceptLost(trace: List[List[Boolean]], traceWithLoss: List[Option[List[Boolean]]], decoded: List[Option[List[Boolean]]]): Boolean = {
    decreases(trace)
    (trace, traceWithLoss, decoded) match {
      case (Nil(), Nil(), Nil()) => true
      case (Cons(it, tl), Cons(packet, packetTl), Cons(decodedIt, decodedTl)) =>
        (if packet.isDefined then decodedIt == Some(it) else decodedIt.isEmpty) &&
        decodedExceptLost(tl, packetTl, decodedTl)
      case _ => false
    }
  }

  /**
    * Round trip of a trace with losses: the decoder is in sync with the encoder before the trace, and every loss
    * section of the trace is a valid trace around a loss (see validTraceWithLoss). Then the decoder reconstructs the
    * input vector of every packet it receives, and is in sync with the encoder after the trace.
    *
    * By induction on the trace, with the round trip of one packet when the first packet is received, and the round
    * trip across a loss when it is lost.
    */
  @ghost @inlineOnce @opaque
  def theoremRoundTripTraceWithLosses(encoderStateBefore: EncoderState, trace: List[List[Boolean]], encodedTrace: List[List[Boolean]], traceWithLoss: List[Option[List[Boolean]]], ptTrace: List[Boolean], ftTrace: List[Boolean], rtTrace: List[Boolean], robustnessTTrace: List[BigInt]): Unit = {
    require(trace.size == ptTrace.size && trace.size == ftTrace.size && trace.size == rtTrace.size && trace.size == robustnessTTrace.size)
    require(Encoder.paramsTraceValid(encoderStateBefore.t, ftTrace, rtTrace, robustnessTTrace))
    require(trace.forall(it => it.size == encoderStateBefore.f))
    require(encodedTrace == Encoder.encodeTrace(encoderStateBefore, trace, ptTrace, ftTrace, rtTrace, robustnessTTrace)._1)
    require(traceWithLoss.size == trace.size)
    require(validTraceWithLoss(encoderStateBefore, trace, encodedTrace, traceWithLoss, ptTrace, ftTrace, rtTrace, robustnessTTrace))
    // Witness: the first packet of a stream of 1-bit vectors (f_t = r_t = 1), which is not lost.
    requireWitness({
      val cs = EncoderState(0, 1, List(false), Nil[Boolean](), List(false), List(false), List(false), Nil[List[Boolean]]())
      val trace = List(List(false))
      val ones = List(true)
      val rs = List(BigInt(0))
      val encoded = Encoder.encodeTrace(cs, trace, ones, ones, ones, rs)._1
      theoremRoundTripTraceWithLosses(cs, trace, encoded, List(Some(encoded.head)), ones, ones, ones, rs)
    })
    decreases(trace.size)
    val cs = encoderStateBefore
    (trace, encodedTrace, traceWithLoss) match {
      case (Nil(), _, _) => ()
      case (Cons(hd, tl), Cons(encodedHd, encodedTl), Cons(Some(packet), packetTl)) =>
        // The packet is received: round trip across a loss of no packet
        val nextCs = Encoder.step(cs, hd, ptTrace.head, ftTrace.head, rtTrace.head, robustnessTTrace.head)._2
        theoremRoundTripWithLosses(cs, List(hd), List(encodedHd), List[Option[List[Boolean]]](Some(packet)), List(ptTrace.head), List(ftTrace.head), List(rtTrace.head), List(robustnessTTrace.head))
        assert(Decoder.stepWithLoss(Decoder.DecoderStateWithLoss(DecoderState.decoderView(cs), 0), Some(packet), true) == (Some[List[Boolean]](hd), Decoder.DecoderStateWithLoss(DecoderState.decoderView(nextCs), 0)))
        theoremRoundTripTraceWithLosses(nextCs, tl, encodedTl, packetTl, ptTrace.tail, ftTrace.tail, rtTrace.tail, robustnessTTrace.tail)
      case _ =>
        // The packet is lost: round trip across the loss, up to the first packet received
        val n = leadingLosses(traceWithLoss) + 1
        lemmaEncodeTraceSplit(cs, trace, ptTrace, ftTrace, rtTrace, robustnessTTrace, n)
        val midCs = Encoder.encodeTrace(cs, trace.take(n), ptTrace.take(n), ftTrace.take(n), rtTrace.take(n), robustnessTTrace.take(n))._2
        theoremRoundTripWithLosses(cs, trace.take(n), encodedTrace.take(n), traceWithLoss.take(n), ptTrace.take(n), ftTrace.take(n), rtTrace.take(n), robustnessTTrace.take(n))
        theoremRoundTripTraceWithLosses(midCs, trace.drop(n), encodedTrace.drop(n), traceWithLoss.drop(n), ptTrace.drop(n), ftTrace.drop(n), rtTrace.drop(n), robustnessTTrace.drop(n))

        val start = Decoder.DecoderStateWithLoss(DecoderState.decoderView(cs), 0)
        val decoded = Decoder.decodeTraceWithLoss(start, traceWithLoss, true)._1
        lemmaDecodeTraceSplit(start, traceWithLoss, n)
        lemmaDecodedAroundLoss(trace.take(n), traceWithLoss.take(n), decoded.take(n))
        lemmaDecodedExceptLostSplit(trace, traceWithLoss, decoded, n)
    }
  }.ensuring(_ => {
    val (_, finalCs) = Encoder.encodeTrace(encoderStateBefore, trace, ptTrace, ftTrace, rtTrace, robustnessTTrace)
    val (decoded, finalDs) = Decoder.decodeTraceWithLoss(Decoder.DecoderStateWithLoss(DecoderState.decoderView(encoderStateBefore), 0), traceWithLoss, true)
    decodedExceptLost(trace, traceWithLoss, decoded) &&
    finalDs == Decoder.DecoderStateWithLoss(DecoderState.decoderView(finalCs), 0)
  })

  /** Decoding a trace is decoding its first n packets, then the others from the decoder state reached after them. */
  @ghost @inlineOnce @opaque
  def lemmaDecodeTraceSplit(ds: Decoder.DecoderStateWithLoss, packets: List[Option[List[Boolean]]], n: BigInt): Unit = {
    require(0 <= n && n <= packets.size)
    decreases(n)
    if n > 0 then lemmaDecodeTraceSplit(Decoder.stepWithLoss(ds, packets.head, true)._2, packets.tail, n - 1)
  }.ensuring(_ => {
    val (prefix, mid) = Decoder.decodeTraceWithLoss(ds, packets.take(n), true)
    val (all, last) = Decoder.decodeTraceWithLoss(ds, packets, true)
    val (suffix, lastOfSuffix) = Decoder.decodeTraceWithLoss(mid, packets.drop(n), true)
    all.take(n) == prefix && all.drop(n) == suffix && last == lastOfSuffix
  })

  /** Around a loss, where only the last packet is received, only the last input vector is reconstructed. */
  @ghost @inlineOnce @opaque
  def lemmaDecodedAroundLoss(trace: List[List[Boolean]], traceWithLoss: List[Option[List[Boolean]]], decoded: List[Option[List[Boolean]]]): Unit = {
    require(trace.size >= 1 && traceWithLoss.size == trace.size && decoded.size == trace.size)
    require(allUndefinedExceptLast(traceWithLoss))
    require(decoded.init.forall(_.isEmpty) && decoded.last == Some(trace.last))
    decreases(trace)
    trace match {
      case Cons(_, Nil()) => ()
      case Cons(_, tl) => lemmaDecodedAroundLoss(tl, traceWithLoss.tail, decoded.tail)
    }
  }.ensuring(_ => decodedExceptLost(trace, traceWithLoss, decoded))

  @ghost @inlineOnce @opaque
  def lemmaDecodedExceptLostSplit(trace: List[List[Boolean]], traceWithLoss: List[Option[List[Boolean]]], decoded: List[Option[List[Boolean]]], n: BigInt): Unit = {
    require(traceWithLoss.size == trace.size && decoded.size == trace.size)
    require(0 <= n && n <= trace.size)
    require(decodedExceptLost(trace.take(n), traceWithLoss.take(n), decoded.take(n)))
    require(decodedExceptLost(trace.drop(n), traceWithLoss.drop(n), decoded.drop(n)))
    decreases(n)
    if n > 0 then lemmaDecodedExceptLostSplit(trace.tail, traceWithLoss.tail, decoded.tail, n - 1)
  }.ensuring(_ => decodedExceptLost(trace, traceWithLoss, decoded))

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

  /** The OR of the first k vectors of a list that starts with at least k zero vectors is zero. */
  @ghost @inlineOnce @opaque
  def lemmaOrAllZeroRun(f: BigInt, l: List[List[Boolean]], k: BigInt): Unit = {
    require(f >= 1 && 0 <= k && k <= l.takeWhile(isAllZero).size)
    decreases(l)
    if k == 0 then lemmaFillFalseIsAllZero(f)
    else l match {
      case Nil() => ()
      case Cons(h, tl) =>
        lemmaOrAllZeroRun(f, tl, k - 1)
        if h.size == f then lemmaOrZeroLeft(h, orAll(f, tl.take(k - 1)))
    }
  }.ensuring(_ => isAllZero(orAll(f, l.take(k))))

  /**
    * lemmaSubOrAllTake beyond r: if the vectors that follow the first r ones are zero up to the k-th, the OR of the
    * first k vectors is still inside the OR of the first r. With l the D's of the encoder, newest first, and r = R_t,
    * the bound on k is V_t = R_t + C_t (bluebook 5.3.2.2).
    */
  @ghost @inlineOnce @opaque
  def lemmaSubOrAllTakeZeroRun(f: BigInt, l: List[List[Boolean]], k: BigInt, r: BigInt): Unit = {
    require(f >= 1 && 0 <= r && 0 <= k && k <= r + l.drop(r).takeWhile(isAllZero).size)
    decreases(l)
    if k <= r then lemmaSubOrAllTake(f, l, k, r)
    else if r == 0 then {
      lemmaOrAllZeroRun(f, l, k)
      lemmaFillFalseIsAllZero(f)
      lemmaSubZero(orAll(f, l.take(k)), List.fill(f)(false), orAll(f, l.take(0)))
    } else l match {
      case Nil() => lemmaSubRefl(orAll(f, l))
      case Cons(h, tl) =>
        lemmaSubOrAllTakeZeroRun(f, tl, k - 1, r - 1)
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
    sI.size == cs.f && sM.size == cs.f && 0 <= k && k <= 15 && k <= cs.t && {
      val a = orAll(cs.f, cs.dts.take(k))
      equalWhereSelectIsZero(cs.mtMinusOne, sM, a) &&
      invBits(cs.itMinusOne, sI, cs.mtMinusOne, cs.btMinusOne, a, cs.pts.take(k).count(EncDecUtils.isTrue))
    }
  }

  /** A lost step (t > 0) preserves the invariant. */
  @ghost @inlineOnce @opaque
  def lemmaLossInvariantStep(cs: EncoderState, sI: List[Boolean], sM: List[Boolean], k: BigInt, it: List[Boolean], pt: Boolean, ft: Boolean, rt: Boolean, robustnessT: BigInt): Unit = {
    require(cs.f == it.size && 0 <= robustnessT && robustnessT <= MAX_R && (cs.t > robustnessT || (ft && rt)))
    require(cs.t > 0 && k < 15)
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
    * is sent uncompressed with its mask, or the invariant holds and k is between 1 and V_t.
    */
  @ghost @inlineOnce @opaque
  def lemmaDecodeOutputVectorStale(params: EncoderState, sI: List[Boolean], sM: List[Boolean], k: BigInt, it: List[Boolean], pt: Boolean, ft: Boolean, rt: Boolean, robustnessT: BigInt): Unit = {
    require(params.f == it.size && sI.size == params.f && sM.size == params.f)
    require(0 <= robustnessT && robustnessT <= MAX_R)
    require(params.t > robustnessT || (ft && rt))
    require((ft && rt) || (1 <= k && k <= Encoder.compVt(params, robustnessT) && lossInvariant(params, sI, sM, k)))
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

    val selector: List[Boolean] = if ct == List(true) then or(xt.reverse, mt) else mt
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
      // the D's between the R_t-th and the V_t-th are zero: the last k <= V_t D's add nothing to the last R_t
      lemmaSubOrAllTakeZeroRun(f, params.dts, k, robustnessT)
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
    * readHeader on the fields of an output vector, as Encoder.assemblePacket lays them out, gives V_t, f_t and r_t.
    * `diff` is the vector whose RLE q_t carries when f_t = 1.
    */
  @ghost @inlineOnce @opaque
  def lemmaReadHeader(f: BigInt, mtMinusOne: List[Boolean], xt: List[Boolean], yt: List[Boolean], vt: BigInt, et: List[Boolean], kt: List[Boolean], ct: List[Boolean], dt: Boolean, ft: Boolean, rt: Boolean, diff: List[Boolean], qt: List[Boolean], ut: List[Boolean]): Unit = {
    require(1 <= f && f <= RunLengthEncDec.MAX_F && xt.size == f && diff.size == f && mtMinusOne.size == f)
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

    // the mask recovered from h_t: the decoder's Y_t is the encoder's one
    val ytDecoded: List[Boolean] = if et == List(true) then kt else List.fill(hammingWeight(xt))(false)
    if vt != 0 && !isAllZero(xt) && isAllZero(yt) then
      lemmaListFillFalseIsAllZero(yt)
    assert(vt == 0 || isAllZero(xt) || ytDecoded == yt)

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
    Decoder.readHeader(f, mtMinusOne, rle ++ (vtBits ++ (et ++ (kt ++ (ct ++ (List(dt) ++ (qt ++ ut))))))) match {
      case Some(header) =>
        header.vt == vt && header.ft == ft && header.rt == rt && header.changed == xt.reverse &&
        header.maskFromHt == (
          if vt == 0 || isAllZero(xt) then xor(mtMinusOne, xt.reverse)
          else not(RunLengthEncDec.bitInsertionFunction(not(mtMinusOne).reverse, xt, yt)).reverse)
      case None() => false
    }
  })

  /**
    * The decoder's mask sM agrees with the M_t of this step outside of X_t (not reversed): what h_t needs to give M_t
    * from sM.
    */
  @ghost
  def maskCoveredByXt(params: EncoderState, sM: List[Boolean], it: List[Boolean], pt: Boolean, robustnessT: BigInt): Boolean = {
    require(params.f == it.size && sM.size == params.f && 0 <= robustnessT && robustnessT <= MAX_R)
    params.lemmaInvariant()
    val f = params.f
    val (_, mt) = Encoder.updateMaskAndBuild(params, it, pt)
    val dvect = Encoder.updateChangeVector(params, mt)
    val ds = params.dts.take(robustnessT)
    ListSpecs.contentSubsetPreservesForall(params.dts, ds, (dv: List[Boolean]) => dv.size == f)
    ListSpecs.listAppendValidProp(List(dvect), ds, (dv: List[Boolean]) => dv.size == f)
    equalWhereSelectIsZero(mt, sM, or(f, ds ++ List(dvect)))
  }

  /**
    * The decoder holds the mask sM of a vector k steps back, with k at most V_t: sM agrees with the M_t of this step
    * outside of X_t. With k = 0 it is the mask of the encoder.
    */
  @ghost @inlineOnce @opaque
  def lemmaStaleMaskCoveredByXt(params: EncoderState, sM: List[Boolean], k: BigInt, it: List[Boolean], pt: Boolean, robustnessT: BigInt): Unit = {
    require(params.f == it.size && sM.size == params.f && 0 <= robustnessT && robustnessT <= MAX_R)
    require(0 <= k && k <= 15 && k <= params.t && k <= Encoder.compVt(params, robustnessT))
    require(k == 0 ==> (sM == params.mtMinusOne))
    require(equalWhereSelectIsZero(params.mtMinusOne, sM, orAll(params.f, params.dts.take(k))))
    params.lemmaInvariant()
    val f = params.f
    val (_, mt) = Encoder.updateMaskAndBuild(params, it, pt)
    val dvect = Encoder.updateChangeVector(params, mt)
    val ds = params.dts.take(robustnessT)
    ListSpecs.contentSubsetPreservesForall(params.dts, ds, (dv: List[Boolean]) => dv.size == f)
    ListSpecs.listAppendValidProp(List(dvect), ds, (dv: List[Boolean]) => dv.size == f)
    val xt = or(f, ds ++ List(dvect))
    if params.t == 0 then {
      // the first step does not change the mask, and nothing was lost before it
      assert(mt == params.mtMinusOne && sM == params.mtMinusOne)
      lemmaEqualWhereSelectIsZeroRefl(mt, xt)
    } else {
      assert(dvect == xor(mt, params.mtMinusOne))
      val a = orAll(f, params.dts.take(k))
      val aFin = or(dvect, a)
      lemmaMaskStep(params.mtMinusOne, mt, sM, a)
      lemmaOrListAppend(f, ds, dvect)
      lemmaSubOrAllTakeZeroRun(f, params.dts, k, robustnessT)
      lemmaSubOrMono(a, orAll(f, ds), dvect)
      assert(subBits(aFin, xt))
      lemmaEqualWhereSelectIsZeroWiden(mt, sM, aFin, xt)
    }
  }.ensuring(_ => maskCoveredByXt(params, sM, it, pt, robustnessT))

  /** A lost step preserves the part of lossInvariant that is on the mask, from t = 0 on. */
  @ghost @inlineOnce @opaque
  def lemmaMaskInvariantStep(cs: EncoderState, sM: List[Boolean], k: BigInt, it: List[Boolean], pt: Boolean, ft: Boolean, rt: Boolean, robustnessT: BigInt): Unit = {
    require(cs.f == it.size && sM.size == cs.f && 0 <= robustnessT && robustnessT <= MAX_R && (cs.t > robustnessT || (ft && rt)))
    require(0 <= k && k < 15 && k <= cs.t)
    require(k == 0 ==> (sM == cs.mtMinusOne))
    require(equalWhereSelectIsZero(cs.mtMinusOne, sM, orAll(cs.f, cs.dts.take(k))))
    cs.lemmaInvariant()
    val f = cs.f
    val (_, cs2) = Encoder.step(cs, it, pt, ft, rt, robustnessT)
    val (bt, mt) = Encoder.updateMaskAndBuild(cs, it, pt)
    val dvect = Encoder.updateChangeVector(cs, mt)
    assert(cs2.mtMinusOne == mt)
    val n = min(cs.t + 1, 15)
    assert(k + 1 <= n)
    lemmaTakeTake(Cons(dvect, cs.dts), n, k + 1)
    assert(cs2.dts.take(k + 1) == Cons(dvect, cs.dts.take(k)))
    val a = orAll(f, cs.dts.take(k))
    assert(orAll(f, cs2.dts.take(k + 1)) == or(dvect, a))
    if cs.t == 0 then {
      assert(mt == cs.mtMinusOne && sM == cs.mtMinusOne)
      lemmaEqualWhereSelectIsZeroRefl(mt, or(dvect, a))
    } else {
      assert(dvect == xor(mt, cs.mtMinusOne))
      lemmaMaskStep(cs.mtMinusOne, mt, sM, a)
    }
  }.ensuring(_ => {
    val cs2 = Encoder.step(cs, it, pt, ft, rt, robustnessT)._2
    equalWhereSelectIsZero(cs2.mtMinusOne, sM, orAll(cs2.f, cs2.dts.take(k + 1)))
  })

  /**
    * readHeader on an output vector of the encoder, from a decoder mask sM that agrees with M_t outside of X_t, gives
    * its V_t, f_t and r_t, and M_t as the mask that h_t gives from sM. When V_t = 0 the decoder flips the bits of
    * X_t, so sM must be the mask of the encoder.
    */
  @ghost @inlineOnce @opaque
  def lemmaReadHeaderOfOutputVector(params: EncoderState, sM: List[Boolean], it: List[Boolean], pt: Boolean, ft: Boolean, rt: Boolean, robustnessT: BigInt): Unit = {
    require(params.f == it.size && sM.size == params.f)
    require(0 <= robustnessT && robustnessT <= MAX_R)
    require(maskCoveredByXt(params, sM, it, pt, robustnessT))
    require(Encoder.compVt(params, robustnessT) == 0 ==> (sM == params.mtMinusOne))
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
    lemmaReadHeader(f, sM, xt, yt, vt, et, kt, ct, dt, ft, rt, diff, qt, ut)

    // the mask that h_t gives from sM is M_t
    ListSpecs.reverseReverse(or(f, ds ++ List(dvect)))
    lemmaMaskFromHtStale(mt, sM, xt)
    if vt == 0 && !isAllZero(xt) then {
      // V_t = 0: R_t = 0, X_t = D_t, and the decoder flips the bits of D_t in the mask of the encoder
      assert(robustnessT == 0 && ds.isEmpty && sM == params.mtMinusOne)
      if params.t == 0 then {
        lemmaFillFalseIsAllZero(f)
        lemmaIsAllZeroReverse(List.fill(f)(false))
        assert(isAllZero(xt))
      } else {
        assert(dvect == xor(mt, params.mtMinusOne))
        lemmaMaskFromHt(mt, params.mtMinusOne, f, ds, xt)
      }
    }
    ListUtils.lemmaPacketAssoc(rle, vtBits, et, kt, ct, List(dt), qt, ut)
  }.ensuring(_ => {
    val res = Encoder.outputVector(params, it, pt, ft, rt, robustnessT)
    Decoder.readHeader(params.f, sM, res._1) match {
      case Some(header) =>
        header.vt == Encoder.compVt(params, robustnessT) && header.ft == ft && header.rt == rt && header.maskFromHt == res._3
      case None() => false
    }
  })

  /**
    * Induction over the trace: the decoder holds the stale (sI, sM) of a vector k steps back, and has counted k
    * missed vectors, t0 being the time step of the first lost one; every vector of the trace but the last one is lost.
    */
  @ghost @inlineOnce @opaque
  def lemmaRoundTripAfterLosses(cs: EncoderState, sI: List[Boolean], sM: List[Boolean], k: BigInt, t0: BigInt, trace: List[List[Boolean]], traceWithLoss: List[Option[List[Boolean]]], ptTrace: List[Boolean], ftTrace: List[Boolean], rtTrace: List[Boolean], robustnessTTrace: List[BigInt]): Unit = {
    require(trace.size == ptTrace.size && trace.size == ftTrace.size && trace.size == rtTrace.size && trace.size == robustnessTTrace.size)
    require(trace.forall(it => it.size == cs.f))
    require(Encoder.paramsTraceValid(cs.t, ftTrace, rtTrace, robustnessTTrace))
    require(trace.size >= 1 && traceWithLoss.size == trace.size)
    require(traceWithLoss.init.forall(_.isEmpty))
    require(traceWithLoss.last == Some(Encoder.encodeTrace(cs, trace, ptTrace, ftTrace, rtTrace, robustnessTTrace)._1.last))
    require(sI.size == cs.f && sM.size == cs.f)
    require(k == 0 ==> (sI == cs.itMinusOne && sM == cs.mtMinusOne))
    require(t0 == cs.t - k && t0 >= 0)
    // the part of lossInvariant that is on the mask, which also holds from t0 = 0
    require(0 <= k && k <= 15 && equalWhereSelectIsZero(cs.mtMinusOne, sM, orAll(cs.f, cs.dts.take(k))))
    require(0 <= k && k + trace.size - 1 <= (
      if t0 > 0 then effectiveRobustnessOfLast(cs, trace, ptTrace, ftTrace, rtTrace, robustnessTTrace)
      else robustnessTTrace.last))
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
    // k is at most the V_t of the last vector, which is at most 15, or its R_t, which is at most MAX_R
    lemmaParamsTraceValidLast(cs.t, ftTrace, rtTrace, robustnessTTrace)
    assert(k <= 15)
    val st = DecoderState(cs.t, cs.f, sI, sM)
    val s = Decoder.DecoderStateWithLoss(st, k)
    val it = trace.head
    val (pt, ft, rt, r) = (ptTrace.head, ftTrace.head, rtTrace.head, robustnessTTrace.head)
    val (ot, cs2) = Encoder.step(cs, it, pt, ft, rt, r)
    trace match {
      case Cons(_, Nil()) =>
        if k == 0 then {
          assert(st == DecoderState.decoderView(cs))
          lemmaDecodeOutputVector(cs, it, pt, ft, rt, r)
        } else {
          assert(t0 > 0 || (ft && rt))
          lemmaDecodeOutputVectorStale(cs, sI, sM, k, it, pt, ft, rt, r)
        }
        val next = DecoderState.decoderView(cs2)
        assert(Decoder.step(st, ot) == (Some[List[Boolean]](it), next))
        // decodePrefix on the vector alone is Decoder.step
        Decoder.theoremDecodePrefixEquivalent(st, ot, Nil[Boolean](), it, next)
        ListSpecs.rightUnitAppend(ot)
        assert(Decoder.decodePrefix(st, ot) == Some((it, next, Nil[Boolean]())))
        // the vector announces its V_t, with k <= V_t, and its h_t gives M_t from the mask of the decoder
        assert(k <= Encoder.compVt(cs, r))
        lemmaStaleMaskCoveredByXt(cs, sM, k, it, pt, r)
        lemmaReadHeaderOfOutputVector(cs, sM, it, pt, ft, rt, r)
        assert(k <= Encoder.compVt(cs, r))
        assert(Decoder.stepWithLoss(s, Some(ot), true) == (Some[List[Boolean]](it), Decoder.DecoderStateWithLoss(next, 0)))
      case Cons(_, tl) =>
        if t0 > 0 then lemmaLossInvariantStep(cs, sI, sM, k, it, pt, ft, rt, r)
        lemmaMaskInvariantStep(cs, sM, k, it, pt, ft, rt, r)
        assert(Decoder.stepWithLoss(s, None[List[Boolean]](), true) == (None[List[Boolean]](), Decoder.DecoderStateWithLoss(DecoderState(cs2.t, cs2.f, sI, sM), k + 1)))
        lemmaRoundTripAfterLosses(cs2, sI, sM, k + 1, t0, tl, traceWithLoss.tail, ptTrace.tail, ftTrace.tail, rtTrace.tail, robustnessTTrace.tail)
    }
  }.ensuring(_ => {
    val (_, finalCs) = Encoder.encodeTrace(cs, trace, ptTrace, ftTrace, rtTrace, robustnessTTrace)
    val (decoded, last) = Decoder.decodeTraceWithLoss(Decoder.DecoderStateWithLoss(DecoderState(cs.t, cs.f, sI, sM), k), traceWithLoss, true)
    decoded.init.forall(_.isEmpty) && decoded.last == Some(trace.last) && last == Decoder.DecoderStateWithLoss(DecoderState.decoderView(finalCs), 0)
  })

}
