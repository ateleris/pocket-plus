package pocket.refinement1

import stainless.lang.BigInt
import stainless.collection.List
import stainless.lang.StaticChecks.require
import pocket.specification.{DecoderState, RunLengthEncDec}

/** Exact packet decoding never consults the clock. */
case class R1DecoderState(f: BigInt, itMinusOne: List[Boolean], mtMinusOne: List[Boolean]) {
  require(1 <= f && f <= RunLengthEncDec.MAX_F && itMinusOne.size == f && mtMinusOne.size == f)
}

object R1DecoderState {
  def compact(s: DecoderState): R1DecoderState =
    R1DecoderState(s.f, s.itMinusOne, s.mtMinusOne)

  def decoderView(s: R1EncoderState): R1DecoderState =
    R1DecoderState(s.f, s.itMinusOne, s.mtMinusOne)
}
