package pocket.refinement1

import stainless.lang.{BigInt, Option, Some, requireWitness}
import stainless.annotation.{ghost, inlineOnce, opaque}
import stainless.collection.{List, Nil}
import stainless.lang.StaticChecks.{Ensuring, require}
import pocket.specification.{Decoder, DecoderState, Encoder, EncoderState, RobustnessProof, RoundTripProof, SynchronizationProof}
import pocket.specification.EncDecUtils.MAX_R
import R1EncoderState.compact
import R1DecoderState.decoderView

/** The full state is a ghost witness for a projected R1 state. It never enters the R1 codec. */
object R1RoundTripProof {
  @ghost @opaque @inlineOnce
  def mainRoundTripTheorem(s: EncoderState, it: List[Boolean], pt: Boolean, ft: Boolean, rt: Boolean, r: BigInt): Unit = {
    require(it.size == s.f && 0 <= r && r <= MAX_R)
    require(s.t > r || (ft && rt))
    R1EncoderProof.lemmaR1StepEquivalent(s, it, pt, ft, rt, r)
    val (packet, _) = Encoder.step(s, it, pt, ft, rt, r)
    RoundTripProof.mainRoundTripTheorem(s, it, pt, ft, rt, r)
    RoundTripProof.mainStateSynchronizationTheorem(s, it, pt, ft, rt, r)
    R1DecoderProof.lemmaR1StepEquivalent(DecoderState.decoderView(s), packet)
  }.ensuring { _ =>
    val (packet, next) = R1Encoder.step(compact(s), it, pt, ft, rt, r)
    R1Decoder.step(decoderView(compact(s)), packet) == (Some(it), decoderView(next))
  }

  @ghost @opaque @inlineOnce
  def traceRoundTripEncodingWithNoLossTheorem(s: EncoderState, inputs: List[List[Boolean]], pt: List[Boolean],
                                             ft: List[Boolean], rt: List[Boolean], rs: List[BigInt]): Unit = {
    require(inputs.size == pt.size && inputs.size == ft.size && inputs.size == rt.size && inputs.size == rs.size)
    require(inputs.forall(it => it.size == s.f) && Encoder.paramsTraceValid(s.t, ft, rt, rs))
    R1EncoderProof.lemmaR1EncodeTraceEquivalent(s, inputs, pt, ft, rt, rs)
    val (packets, _) = Encoder.encodeTrace(s, inputs, pt, ft, rt, rs)
    R1DecoderProof.lemmaR1DecodeTraceEquivalent(DecoderState.decoderView(s), packets)
    RoundTripProof.traceRoundTripEncodingWithNoLossTheorem(s, inputs, pt, ft, rt, rs)
  }.ensuring { _ =>
    val (packets, last) = R1Encoder.encodeTrace(compact(s), inputs, pt, ft, rt, rs)
    val (decoded, finalState) = R1Decoder.decodeTrace(decoderView(compact(s)), packets)
    decoded == inputs.map(it => Some(it)) && finalState == decoderView(last)
  }

  /** Every loss is within the robustness: R1 decodes every packet it receives and ends in sync. The packets that
    * RobustnessProof.validTraceWithLoss compares with `received` are those of R1Encoder.encodeTrace, by
    * lemmaR1EncodeTraceEquivalent. */
  @ghost @opaque @inlineOnce
  def traceRoundTripWithLossesTheorem(s: EncoderState, inputs: List[List[Boolean]], received: List[Option[List[Boolean]]],
                                      pt: List[Boolean], ft: List[Boolean], rt: List[Boolean], rs: List[BigInt]): Unit = {
    require(inputs.size == pt.size && inputs.size == ft.size && inputs.size == rt.size && inputs.size == rs.size)
    require(inputs.forall(it => it.size == s.f) && Encoder.paramsTraceValid(s.t, ft, rt, rs))
    require(received.size == inputs.size)
    require(RobustnessProof.validTraceWithLoss(s, inputs, Encoder.encodeTrace(s, inputs, pt, ft, rt, rs)._1, received, pt, ft, rt, rs))
    requireWitness({
      val ones = List(true)
      val rs = List(BigInt(0))
      val packet = Encoder.encodeTrace(witnessStart, List(List(false)), ones, ones, ones, rs)._1.head
      traceRoundTripWithLossesTheorem(witnessStart, List(List(false)), List(Some(packet)), ones, ones, ones, rs)
    })
    R1EncoderProof.lemmaR1EncodeTraceEquivalent(s, inputs, pt, ft, rt, rs)
    val (packets, _) = Encoder.encodeTrace(s, inputs, pt, ft, rt, rs)
    R1DecoderProof.lemmaR1DecodeTraceWithLossEquivalent(Decoder.DecoderStateWithLoss(DecoderState.decoderView(s), 0), received, true)
    RobustnessProof.theoremRoundTripTraceWithLosses(s, inputs, packets, received, pt, ft, rt, rs)
  }.ensuring { _ =>
    val (packets, last) = R1Encoder.encodeTrace(compact(s), inputs, pt, ft, rt, rs)
    val (decoded, finalState) = R1Decoder.decodeTraceWithLoss(R1DecoderStateWithLoss(decoderView(compact(s)), 0), received, true)
    packets == Encoder.encodeTrace(s, inputs, pt, ft, rt, rs)._1 &&
      RobustnessProof.decodedExceptLost(inputs, received, decoded) &&
      finalState == R1DecoderStateWithLoss(decoderView(last), 0)
  }

  /** The full round trip: the encoder starts a stream with any initial mask, and the decoder `d` only has the right F.
    * It decodes every packet it receives, also when the first ones are lost, and ends in sync. */
  @ghost @opaque @inlineOnce
  def streamRoundTripTheorem(s: EncoderState, d: R1DecoderState, inputs: List[List[Boolean]], received: List[Option[List[Boolean]]],
                             pt: List[Boolean], ft: List[Boolean], rt: List[Boolean], rs: List[BigInt]): Unit = {
    require(s.t == 0 && d.f == s.f && !inputs.isEmpty)
    require(inputs.size == pt.size && inputs.size == ft.size && inputs.size == rt.size && inputs.size == rs.size)
    require(inputs.forall(it => it.size == s.f) && Encoder.paramsTraceValid(s.t, ft, rt, rs))
    require(received.size == inputs.size)
    require(RobustnessProof.validTraceWithLoss(s, inputs, Encoder.encodeTrace(s, inputs, pt, ft, rt, rs)._1, received, pt, ft, rt, rs))
    requireWitness({
      val ones = List(true)
      val rs = List(BigInt(0))
      val packet = Encoder.encodeTrace(witnessStart, List(List(false)), ones, ones, ones, rs)._1.head
      streamRoundTripTheorem(witnessStart, R1DecoderState(1, List(true), List(true)), List(List(false)), List(Some(packet)), ones, ones, ones, rs)
    })
    R1EncoderProof.lemmaR1EncodeTraceEquivalent(s, inputs, pt, ft, rt, rs)
    val ds = DecoderState(0, d.f, d.itMinusOne, d.mtMinusOne)
    R1DecoderProof.lemmaR1DecodeTraceWithLossEquivalent(Decoder.DecoderStateWithLoss(ds, Decoder.NOT_SYNCHRONISED), received, true)
    SynchronizationProof.theoremRoundTripFromStart(s, ds, inputs, received, pt, ft, rt, rs)
  }.ensuring { _ =>
    val (packets, last) = R1Encoder.encodeTrace(compact(s), inputs, pt, ft, rt, rs)
    val (decoded, finalState) = R1Decoder.decodeTraceWithLoss(R1DecoderStateWithLoss(d, Decoder.NOT_SYNCHRONISED), received, true)
    packets == Encoder.encodeTrace(s, inputs, pt, ft, rt, rs)._1 &&
      RobustnessProof.decodedExceptLost(inputs, received, decoded) &&
      finalState == R1DecoderStateWithLoss(decoderView(last), 0)
  }

  /** The start of a stream of 1-bit vectors, for requireWitness. */
  @ghost
  private def witnessStart: EncoderState =
    EncoderState(0, 1, List(false), Nil[Boolean](), List(false), List(false), List(false), Nil[List[Boolean]]())
}
