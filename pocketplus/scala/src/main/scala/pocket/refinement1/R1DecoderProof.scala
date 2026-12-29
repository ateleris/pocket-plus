package pocket.refinement1

import stainless.annotation.{ghost, inlineOnce, opaque}
import stainless.collection.{Cons, List, Nil}
import stainless.lang.decreases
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
}
