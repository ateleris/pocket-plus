package pocket.refinement2

import datastructure.Utils.{compareIntPreservedByToBigInt, subtractionIntPreservedByToBigInt}
import datastructure.arrays.BitArray
import pocket.PocketImperative.{Errors, allZeroFrom, copyBits, lemmaWidth}
import pocket.PocketImperative.Witnesses.bits
import pocket.refinement1.R1DecoderState
import pocket.refinement2.Clock.nextTime
import pocket.specification.{Decoder, DecoderState}
import pocket.specification.EncDecUtils.{isAllZero, isByteAligned}
import stainless.annotation.{cCode, ghost, inlineOnce, opaque, pure}
import stainless.collection.List
import stainless.lang.{BigInt, None, Option, Some, StaticChecks, ghost => ghostExpr, old, requireWitness, unfold}
import stainless.lang.StaticChecks.Ensuring
import stainless.proof.check

/** GenC entry points of the decoder. Each one refines its counterpart in Decoder on the compacted state. */
object R2Decoder {
  /** Reset the decoder to time step 0. The first packet supplies the full mask and
    * uncompressed input, even when the encoder starts with a nonzero initial mask.
    *
    * @param st decoder state, sized by the caller for its f; every non-scratch field is overwritten
    */
  @cCode.`export`
  def decoderInit(st: R2DecoderState): Unit = {
    requireWitness(decoderInit(R2DecoderState.witness()))
    ghostExpr(st.lemmaInvariant())
    st.t = 0
    ghostExpr(lemmaWidth(st.lastInput, st.f))
    st.lastInput.clear()
    ghostExpr(lemmaWidth(st.mask, st.f))
    st.mask.clear()
    st.unknownMasks = 0
    st.unknownInputs = 0
    ghostExpr(unfold(R2DecoderState.compact(st)))
  }.ensuring(_ => {
    val s = R2DecoderState.compact(st)
    val zero = List.fill(BigInt(st.f))(false)
    st.t == 0 && st.unknownMasks == 0 && st.unknownInputs == 0 &&
      s.f == BigInt(st.f) && s.itMinusOne == zero && s.mtMinusOne == zero
  })

  /** Commit the reconstructed input and mask only after the validity checks have passed.
    * The loss counters are left to the loss handling. This is not exported to C: it commits
    * the scratch buffer `sentMask`, which only a decoding step fills. */
  @opaque @inlineOnce
  def advanceDecoder(st: R2DecoderState, input: BitArray): Unit = {
    StaticChecks.require(input.valid)
    require(input.size == st.f)
    requireWitness(advanceDecoder(R2DecoderState.witness(), bits(8)))
    ghostExpr(st.lemmaInvariant())
    copyBits(input, st.lastInput)
    copyBits(st.sentMask, st.mask)
    st.t = nextTime(st.t)
    ghostExpr(unfold(R2DecoderState.compact(st)))
  }.ensuring(_ => {
    val s = R2DecoderState.compact(st)
    input.toList == old(input).toList &&
      st.f == old(st).f && st.t == nextTime(old(st).t) && s.f == BigInt(st.f) &&
      s.itMinusOne == input.toList && s.mtMinusOne == old(st).sentMask.toList &&
      st.unknownMasks == old(st).unknownMasks && st.unknownInputs == old(st).unknownInputs
  })

  /** Reintroduce the clock to use the specification's two parsing interfaces.
    * The clock does not affect parsing. Only R2 saturates it on commit. */
  @ghost @pure
  private def expected(s: R1DecoderState, t: Int, packet: List[Boolean], padded: Boolean):
      Option[(List[Boolean], DecoderState, List[Boolean])] = {
    require(0 <= t && (!padded || isByteAligned(packet)))
    requireWitness(expected(R1DecoderState(1, List(false), List(false)), 0, List[Boolean](), true))
    compareIntPreservedByToBigInt(t, 0)
    val state = DecoderState(BigInt(t), s.f, s.itMinusOne, s.mtMinusOne)
    if padded then Decoder.decodePacket(state, packet) else Decoder.decodePrefix(state, packet)
  }

  @ghost @pure @inline
  private def agrees(before: R2DecoderState, st: R2DecoderState, packet: BitArray, out: BitArray,
                     n: Int, padded: Boolean): Boolean = {
    require(packet.valid && (!padded || isByteAligned(packet.toList)))
    requireWitness(agrees(R2DecoderState.witness(), R2DecoderState.witness(), bits(8), bits(8), 0, false))
    before.lemmaInvariant()
    out.valid && out.size == st.f && st.f == before.f &&
      st.unknownMasks == before.unknownMasks && st.unknownInputs == before.unknownInputs &&
      (expected(R2DecoderState.compact(before), before.t, packet.toList, padded) match {
        case None() => n == Errors.ErrMalformed && st.t == before.t && R2DecoderState.compact(st) == R2DecoderState.compact(before)
        case Some((it, next, suffix)) =>
          0 < n && n <= packet.size && BigInt(n) + suffix.size == packet.toList.size &&
            suffix == packet.toList.drop(BigInt(n)) && out.toList == it &&
            st.t == nextTime(before.t) && R2DecoderState.compact(st) == R1DecoderState.compact(next)
      })
  }

  @ghost @opaque @inlineOnce
  private def lemmaExpected(s: R1DecoderState, t: Int, packet: List[Boolean], padded: Boolean): Unit = {
    require(0 <= t && (!padded || isByteAligned(packet)))
    requireWitness(lemmaExpected(R1DecoderState(1, List(false), List(false)), 0, List[Boolean](), true))
    compareIntPreservedByToBigInt(t, 0)
    val state = DecoderState(BigInt(t), s.f, s.itMinusOne, s.mtMinusOne)
    unfold(expected(s, t, packet, padded))
    if padded then unfold(Decoder.decodePacket(state, packet))
    unfold(Decoder.decodePrefix(state, packet))
  }.ensuring(_ => {
    val result = expected(s, t, packet, padded)
    Decoder.decodeFieldsPrefix(s.f, s.itMinusOne, s.mtMinusOne, packet) match {
      case None() => result.isEmpty
      case Some((it, mt, rest)) =>
        if padded && (rest.size > 7 || !isAllZero(rest)) then result.isEmpty
        else result == Some((it, DecoderState(BigInt(t) + 1, s.f, it, mt), rest))
    }
  })

  @opaque @inlineOnce
  private def validPadding(packet: BitArray, n: Int): Boolean = {
    StaticChecks.require(packet.valid)
    require(0 <= n && n <= packet.size)
    requireWitness(validPadding(bits(8), 1))
    ghostExpr {
      lemmaWidth(packet, packet.size)
      compareIntPreservedByToBigInt(n, 0)
      compareIntPreservedByToBigInt(n, packet.size)
      subtractionIntPreservedByToBigInt(packet.size, n)
      compareIntPreservedByToBigInt(packet.size - n, 7)
    }
    packet.size - n <= 7 && allZeroFrom(packet, n)
  }.ensuring(res => {
    val rest = packet.toList.drop(BigInt(n))
    res == (rest.size <= 7 && isAllZero(rest))
  })

  @opaque @inlineOnce
  private def decode(st: R2DecoderState, packet: BitArray, out: BitArray, padded: Boolean): Int = {
    StaticChecks.require(packet.valid && out.valid && (!padded || isByteAligned(packet.toList)))
    require(out.size == st.f)
    requireWitness(decode(R2DecoderState.witness(), bits(128), bits(8), false))
    @ghost val before = R2DecoderState.compact(st)
    ghostExpr {
      st.lemmaInvariant()
      unfold(R2DecoderState.compact(st))
      lemmaExpected(before, st.t, packet.toList, padded)
    }
    @ghost val result = expected(before, st.t, packet.toList, padded)
    val n = PacketReader.readFields(packet, st.lastInput, st.mask, st.xt, st.sentMask, out)
    ghostExpr {
      unfold(R2DecoderState.compact(st))
      assert(R2DecoderState.compact(st) == before)
      check(before.f == st.lastInput.toList.size)
      if n >= 0 then {
        compareIntPreservedByToBigInt(n, 0)
        compareIntPreservedByToBigInt(n, packet.size)
        lemmaWidth(packet, packet.size)
        check(BigInt(n) + packet.toList.drop(BigInt(n)).size == packet.toList.size)
      }
    }
    if n < 0 || (padded && !validPadding(packet, n)) then {
      ghostExpr(check(result.isEmpty))
      Errors.ErrMalformed
    } else {
      ghostExpr {
        compareIntPreservedByToBigInt(st.t, 0)
        lemmaWidth(out, st.f)
        lemmaWidth(st.sentMask, st.f)
      }
      @ghost val next = DecoderState(BigInt(st.t) + 1, before.f, out.toList, st.sentMask.toList)
      ghostExpr {
        val rest = packet.toList.drop(BigInt(n))
        check(!padded || (rest.size <= 7 && isAllZero(rest)))
        check(Decoder.decodeFieldsPrefix(before.f, before.itMinusOne, before.mtMinusOne, packet.toList) ==
          Some((out.toList, st.sentMask.toList, rest)))
        check(result == Some((out.toList, next, rest)))
        unfold(R1DecoderState.compact(next))
      }
      advanceDecoder(st, out)
      ghostExpr(check(R2DecoderState.compact(st) == R1DecoderState.compact(next)))
      n
    }
  }.ensuring(n => packet.toList == old(packet).toList && agrees(old(st), st, packet, out, n, padded))

  /** Decode one vector at the front of packet. Return its length in bits, leaving
    * the suffix unrestricted, or ErrMalformed without advancing the decoder. */
  @cCode.`export`
  def decodeStep(st: R2DecoderState, packet: BitArray, out: BitArray): Int = {
    StaticChecks.require(packet.valid && out.valid)
    require(out.size == st.f)
    requireWitness(decodeStep(R2DecoderState.witness(), bits(128), bits(8)))
    decode(st, packet, out, false)
  }.ensuring(n => packet.toList == old(packet).toList && agrees(old(st), st, packet, out, n, false))

  /** Decode a byte-delimited packet. Check the zero to seven padding bits before
    * committing the new state. The return value excludes these bits. */
  @cCode.`export`
  def decodePacket(st: R2DecoderState, packet: BitArray, out: BitArray): Int = {
    StaticChecks.require(packet.valid && out.valid && isByteAligned(packet.toList))
    require(out.size == st.f)
    requireWitness(decodePacket(R2DecoderState.witness(), bits(128), bits(8)))
    decode(st, packet, out, true)
  }.ensuring(n => packet.toList == old(packet).toList && agrees(old(st), st, packet, out, n, true))
}
