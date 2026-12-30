package pocket.refinement1

import stainless.annotation.{ghost, inlineOnce, opaque}
import stainless.collection.{Cons, List, Nil}
import stainless.lang.{Option, decreases}
import stainless.lang.StaticChecks.Ensuring
import pocket.specification.{Decoder, DecoderState}

object R1DecoderProof {
  /** This also covers malformed packets, independently of the encoder. */
  @ghost @inlineOnce @opaque
  def lemmaR1StepEquivalent(s: DecoderState, ot: List[Boolean]): Unit = {
    ()
  }.ensuring { _ =>
    val (decoded, next) = Decoder.step(s, ot)
    R1Decoder.step(R1DecoderState.compact(s), ot) == (decoded, R1DecoderState.compact(next))
  }

  /** Projection preserves every result, including rejections, on arbitrary packet sequences. */
  @ghost @inlineOnce @opaque
  def lemmaR1DecodeTraceEquivalent(s: DecoderState, packets: List[List[Boolean]]): Unit = {
    decreases(packets)
    packets match {
      case Nil() => ()
      case Cons(packet, tail) =>
        lemmaR1StepEquivalent(s, packet)
        val (_, next) = Decoder.step(s, packet)
        lemmaR1DecodeTraceEquivalent(next, tail)
    }
  }.ensuring { _ =>
    val (decoded, last) = Decoder.decodeTrace(s, packets)
    R1Decoder.decodeTrace(R1DecoderState.compact(s), packets) == (decoded, R1DecoderState.compact(last))
  }

  /** The clock does not matter when packets are lost either. This covers malformed and rejected packets. */
  @ghost @inlineOnce @opaque
  def lemmaR1StepWithLossEquivalent(s: Decoder.DecoderStateWithLoss, ot: Option[List[Boolean]], yellowBookTrailingBits: Boolean): Unit = {
    ()
  }.ensuring { _ =>
    val (decoded, next) = Decoder.stepWithLoss(s, ot, yellowBookTrailingBits)
    R1Decoder.stepWithLoss(R1DecoderStateWithLoss.compact(s), ot, yellowBookTrailingBits) ==
      (decoded, R1DecoderStateWithLoss.compact(next))
  }

  /** Projection preserves every result on arbitrary sequences of received and lost packets. */
  @ghost @inlineOnce @opaque
  def lemmaR1DecodeTraceWithLossEquivalent(s: Decoder.DecoderStateWithLoss, packets: List[Option[List[Boolean]]],
                                           yellowBookTrailingBits: Boolean): Unit = {
    decreases(packets)
    packets match {
      case Nil() => ()
      case Cons(packet, tail) =>
        lemmaR1StepWithLossEquivalent(s, packet, yellowBookTrailingBits)
        val (_, next) = Decoder.stepWithLoss(s, packet, yellowBookTrailingBits)
        lemmaR1DecodeTraceWithLossEquivalent(next, tail, yellowBookTrailingBits)
    }
  }.ensuring { _ =>
    val (decoded, last) = Decoder.decodeTraceWithLoss(s, packets, yellowBookTrailingBits)
    R1Decoder.decodeTraceWithLoss(R1DecoderStateWithLoss.compact(s), packets, yellowBookTrailingBits) ==
      (decoded, R1DecoderStateWithLoss.compact(last))
  }
}
