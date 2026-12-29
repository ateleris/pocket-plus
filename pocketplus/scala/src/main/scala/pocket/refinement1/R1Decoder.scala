package pocket.refinement1

import stainless.lang.{BigInt, None, Option, Some, decreases}
import stainless.collection.{Cons, List, Nil}
import stainless.lang.StaticChecks.{Ensuring, require}
import pocket.specification.Decoder
import pocket.specification.BitVectors.differWhereSelectIsOne
import pocket.specification.EncDecUtils.{isAllZero, isByteAligned}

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

  /** Decoder.decodeVector: one vector, followed by its padding or, with the yellow book rule, by any bits. */
  def decodeVector(s: R1DecoderState, bits: List[Boolean], yellowBookTrailingBits: Boolean): Option[(List[Boolean], R1DecoderState)] = {
    if !yellowBookTrailingBits && !isByteAligned(bits) then None()
    else Decoder.decodeFieldsPrefix(s.f, s.itMinusOne, s.mtMinusOne, bits) match {
      case Some((it, mt, rest)) if yellowBookTrailingBits || (rest.size <= 7 && isAllZero(rest)) =>
        Some((it, R1DecoderState(s.f, it, mt)))
      case _ => None()
    }
  }

  /** The count of missed vectors after one more, up to NOT_SYNCHRONISED. */
  def missOne(missed: BigInt): BigInt = {
    require(0 <= missed && missed <= Decoder.NOT_SYNCHRONISED)
    if missed < Decoder.NOT_SYNCHRONISED then missed + 1 else Decoder.NOT_SYNCHRONISED
  }.ensuring(res => 1 <= res && res <= Decoder.NOT_SYNCHRONISED)

  /** The rule of Decoder.stepWithLoss on a vector that decodes: whether its result is guaranteed after
    * `missed` missed vectors, and how many are missed after it.
    *
    * @param header the header of the vector, read from the mask of the decoder
    * @param mt M_t, as the vector gives it
    * @return the new count, or None if the vector is rejected
    */
  def missedAfter(header: Decoder.Header, mt: List[Boolean], missed: BigInt): Option[BigInt] = {
    require(0 <= missed && missed <= Decoder.NOT_SYNCHRONISED)
    require(header.changed.size == mt.size && header.maskFromHt.size == mt.size)
    val withinRobustness = missed <= header.vt
    val inconsistent = header.ft && header.maskFromHt != mt && (!header.rt || withinRobustness ||
      (header.vt > 0 && differWhereSelectIsOne(header.maskFromHt, mt, header.changed)))
    if inconsistent || !(header.rt || withinRobustness) then None[BigInt]()
    else if withinRobustness || header.ft || (header.vt > 0 && header.xtOnes == mt.size) then Some(BigInt(0))
    else Some(missOne(missed))
  }.ensuring(res => res match {
    case Some(n) => 0 <= n && n <= Decoder.NOT_SYNCHRONISED
    case None() => true
  })

  /** Decoder.stepWithLoss: consume one packet, or None if it is lost. A rejected packet counts as missed. */
  def stepWithLoss(s: R1DecoderStateWithLoss, otOpt: Option[List[Boolean]], yellowBookTrailingBits: Boolean):
      (Option[List[Boolean]], R1DecoderStateWithLoss) = {
    val lost = (None[List[Boolean]](), R1DecoderStateWithLoss(s.st, missOne(s.missed)))
    otOpt match {
      case None() => lost
      case Some(ot) =>
        (decodeVector(s.st, ot, yellowBookTrailingBits), Decoder.readHeader(s.st.f, s.st.mtMinusOne, ot)) match {
          case (Some((it, next)), Some(header)) =>
            missedAfter(header, next.mtMinusOne, s.missed) match {
              case Some(missed) => (Some[List[Boolean]](it), R1DecoderStateWithLoss(next, missed))
              case None() => lost
            }
          case _ => lost
        }
    }
  }.ensuring(res => res._2.st.f == s.st.f)

  def decodeTraceWithLoss(s: R1DecoderStateWithLoss, packets: List[Option[List[Boolean]]], yellowBookTrailingBits: Boolean):
      (List[Option[List[Boolean]]], R1DecoderStateWithLoss) = {
    decreases(packets)
    packets match {
      case Nil() => (List[Option[List[Boolean]]](), s)
      case Cons(packet, tail) =>
        val (it, next) = stepWithLoss(s, packet, yellowBookTrailingBits)
        val (rest, last) = decodeTraceWithLoss(next, tail, yellowBookTrailingBits)
        (Cons(it, rest), last)
    }
  }
}
