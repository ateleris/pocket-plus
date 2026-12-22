package pocket.refinement1

import stainless.lang.{None, Option, Some, decreases}
import stainless.collection.{Cons, List, Nil}
import stainless.lang.StaticChecks.Ensuring
import pocket.specification.Decoder

/** Consume one exact packet. A rejected packet leaves the state unchanged. */
object R1Decoder {
  def step(s: R1DecoderState, ot: List[Boolean]): (Option[List[Boolean]], R1DecoderState) = {
    Decoder.decodeFields(s.f, s.itMinusOne, s.mtMinusOne, ot) match {
      case Some((it, mt)) => (Some(it), R1DecoderState(s.f, it, mt))
      case None() => (None(), s)
    }: (Option[List[Boolean]], R1DecoderState)
  }.ensuring(res => res match {
    case (Some(it), next) => next.f == s.f && next.itMinusOne == it && it.size == s.f
    case (None(), next) => next == s
  })

  def decodeTrace(s: R1DecoderState, packets: List[List[Boolean]]): (List[Option[List[Boolean]]], R1DecoderState) = {
    decreases(packets)
    packets match {
      case Nil() => (List[Option[List[Boolean]]](), s)
      case Cons(packet, tail) =>
        val (it, next) = step(s, packet)
        val (rest, last) = decodeTrace(next, tail)
        (Cons(it, rest), last)
    }
  }
}
