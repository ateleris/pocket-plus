package pocket.refinement1

import stainless.lang.{BigInt, Some}
import stainless.annotation.{ghost, inlineOnce, opaque}
import stainless.collection.List
import stainless.lang.StaticChecks.{Ensuring, require}
import pocket.specification.{DecoderState, Encoder, EncoderState, RoundTripProof}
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
}
