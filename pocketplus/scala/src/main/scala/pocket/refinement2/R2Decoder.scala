package pocket.refinement2

import datastructure.Utils.{additionIntPreservedByToBigInt, compareIntPreservedByToBigInt, subtractionIntPreservedByToBigInt}
import datastructure.arrays.BitArray
import pocket.PocketImperative.{Errors, Layout, allZeroFrom, copyBits, lemmaWidth}
import pocket.PocketImperative.Witnesses.bits
import pocket.refinement1.{R1Decoder, R1DecoderState, R1DecoderStateWithLoss}
import pocket.refinement2.Clock.nextTime
import pocket.refinement2.R2DecoderProof.{agrees, expected, lemmaExpected}
import pocket.specification.{Decoder, DecoderState}
import pocket.specification.EncDecUtils.{isAllZero, isByteAligned}
import stainless.annotation.{cCode, ghost, inlineOnce, opaque}
import stainless.collection.List
import stainless.lang.{BigInt, None, Some, StaticChecks, ghost => ghostExpr, old, requireWitness, unfold}
import stainless.lang.StaticChecks.Ensuring
import stainless.proof.check

/** GenC entry points of the decoder. Each step refines R1Decoder.stepWithLoss on the R1 view of the state. */
object R2Decoder {
  /** Reset the decoder to time step 0, not synchronised. The first packet received supplies the full mask and
    * uncompressed input, even when the encoder starts with a nonzero initial mask. Until then no other is accepted.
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
    st.missed = Layout.LossSaturation
    ghostExpr(unfold(R2DecoderState.r1View(st)))
  }.ensuring(_ => {
    val s = R2DecoderState.r1View(st)
    val zero = List.fill(BigInt(st.f))(false)
    st.t == 0 && s.missed == Decoder.NOT_SYNCHRONISED &&
      s.st.f == BigInt(st.f) && s.st.itMinusOne == zero && s.st.mtMinusOne == zero
  })

  /** Count one vector as missed. */
  private def missOne(missed: Int): Int = {
    require(0 <= missed && missed <= Layout.LossSaturation)
    ghostExpr {
      compareIntPreservedByToBigInt(missed, 0)
      compareIntPreservedByToBigInt(missed, Layout.LossSaturation)
      additionIntPreservedByToBigInt(missed, 1)
    }
    if missed < Layout.LossSaturation then missed + 1 else missed
  }.ensuring(res => 1 <= res && res <= Layout.LossSaturation && BigInt(res) == R1Decoder.missOne(BigInt(missed)))

  /** The packet of this time step does not arrive. The decoder keeps I and M, and remembers that they are one step
    * older. Without this call for each lost packet, the next ones could decode to a wrong vector. A packet
    * that decodeStep or decodePacket rejects is counted by them. */
  @cCode.`export`
  def packetLost(st: R2DecoderState): Unit = {
    requireWitness(packetLost(R2DecoderState.witness()))
    ghostExpr(st.lemmaInvariant())
    st.t = nextTime(st.t)
    st.missed = missOne(st.missed)
    ghostExpr(unfold(R2DecoderState.r1View(st)))
  }.ensuring(_ => st.f == old(st).f && st.t == nextTime(old(st).t) &&
    (None[List[Boolean]](), R2DecoderState.r1View(st)) ==
      R1Decoder.stepWithLoss(R2DecoderState.r1View(old(st)), None[List[Boolean]](), true))

  /** The rule on missed vectors: the new count after the packet described by `header`, or ErrNotGuaranteed. */
  @opaque @inlineOnce
  private def missedAfter(header: PacketHeader, x: BitArray, missed: Int, @ghost h: Decoder.Header, @ghost mt: List[Boolean]): Int = {
    StaticChecks.require(x.valid && PacketHeader.describes(header, h, mt, x.toList))
    require(0 <= missed && missed <= Layout.LossSaturation && 1 <= x.size && x.size <= Layout.MaxF)
    requireWitness(missedAfter(PacketHeader(0, false, false, true, true), bits(8), 0, PacketHeader.witness(), bits(8).toList))
    ghostExpr {
      lemmaWidth(x, x.size)
      compareIntPreservedByToBigInt(missed, 0)
      compareIntPreservedByToBigInt(missed, Layout.LossSaturation)
      compareIntPreservedByToBigInt(missed, header.vt)
      compareIntPreservedByToBigInt(header.vt, 0)
      unfold(PacketHeader.describes(header, h, mt, x.toList))
      Insertion.lemmaWeightReverse(x.toList)
      if h.maskFromHt == mt then PacketHeader.lemmaNoDifference(mt, x.toList)
      assert(x.toList.drop(BigInt(0)) == x.toList)
    }
    if missed <= header.vt then {
      if header.maskAgrees then 0 else Errors.ErrNotGuaranteed
    }
    else if !header.rt || (header.vt > 0 && !header.changesAgree) then Errors.ErrNotGuaranteed
    else if header.ft || (header.vt > 0 && PacketHeader.allOnesFrom(x, 0)) then 0
    else missOne(missed)
  }.ensuring(res => R1Decoder.missedAfter(h, mt, BigInt(missed)) match {
    case Some(n) => 0 <= res && res <= Layout.LossSaturation && BigInt(res) == n
    case None() => res == Errors.ErrNotGuaranteed
  })

  /** Commit the reconstructed input and mask only after the validity checks have passed.
    * Only a successful decoding step has a valid mask in the scratch buffer `sentMask`. */
  @opaque @inlineOnce
  private def advanceDecoder(st: R2DecoderState, input: BitArray, missed: Int): Unit = {
    StaticChecks.require(input.valid)
    require(input.size == st.f && 0 <= missed && missed <= Layout.LossSaturation)
    requireWitness(advanceDecoder(R2DecoderState.witness(), bits(8), 0))
    ghostExpr(st.lemmaInvariant())
    copyBits(input, st.lastInput)
    copyBits(st.sentMask, st.mask)
    st.missed = missed
    st.t = nextTime(st.t)
    ghostExpr(unfold(R2DecoderState.r1View(st)))
  }.ensuring(_ => {
    val s = R2DecoderState.r1View(st)
    input.toList == old(input).toList &&
      st.f == old(st).f && st.t == nextTime(old(st).t) && s.st.f == BigInt(st.f) &&
      s.st.itMinusOne == input.toList && s.st.mtMinusOne == old(st).sentMask.toList && s.missed == BigInt(missed)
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
    @ghost val before = R2DecoderState.r1View(st)
    ghostExpr {
      st.lemmaInvariant()
      lemmaExpected(before.st, st.t, packet.toList, padded)
      unfold(R1Decoder.stepWithLoss(before, Some(packet.toList), !padded))
    }
    @ghost val result = expected(before.st, st.t, packet.toList, padded)
    val n = PacketReader.readFields(packet, st.lastInput, st.mask, st.xt, st.sentMask, out, st.header)
    ghostExpr {
      if n >= 0 then {
        compareIntPreservedByToBigInt(n, packet.size)
      }
    }
    if n < 0 || (padded && !validPadding(packet, n)) then {
      ghostExpr {
        check(result.isEmpty && R2DecoderState.r1View(st) == before)
        check(R1Decoder.stepWithLoss(before, Some(packet.toList), !padded) == R1Decoder.stepWithLoss(before, None[List[Boolean]](), true))
      }
      packetLost(st)
      ghostExpr(check(R2DecoderState.r1View(st) == R1Decoder.stepWithLoss(before, Some(packet.toList), !padded)._2))
      Errors.ErrMalformed
    } else {
      @ghost val h = Decoder.readHeader(before.st.f, before.st.mtMinusOne, packet.toList).get
      @ghost val next = R1DecoderState(before.st.f, out.toList, st.sentMask.toList)
      ghostExpr {
        val rest = packet.toList.drop(BigInt(n))
        check(!padded || (rest.size <= 7 && isAllZero(rest)))
        check(R1Decoder.decodeVector(before.st, packet.toList, !padded) == Some((out.toList, next)))
        check(result == Some((out.toList, DecoderState(BigInt(st.t) + 1, before.st.f, out.toList, st.sentMask.toList), rest)))
      }
      ghostExpr(check(PacketHeader.describes(st.header, h, st.sentMask.toList, st.xt.toList)))
      val missed = missedAfter(st.header, st.xt, st.missed, h, st.sentMask.toList)
      ghostExpr {
        check(R1Decoder.stepWithLoss(before, Some(packet.toList), !padded) == (R1Decoder.missedAfter(h, next.mtMinusOne, before.missed) match {
          case Some(m) => (Some[List[Boolean]](out.toList), R1DecoderStateWithLoss(next, m))
          case None() => (None[List[Boolean]](), R1DecoderStateWithLoss(before.st, R1Decoder.missOne(before.missed)))
        }))
      }
      if missed < 0 then {
        ghostExpr(check(R2DecoderState.r1View(st) == before))
        packetLost(st)
        ghostExpr(check(R2DecoderState.r1View(st) == R1Decoder.stepWithLoss(before, Some(packet.toList), !padded)._2))
        missed
      } else {
        advanceDecoder(st, out, missed)
        ghostExpr(check(R2DecoderState.r1View(st) == R1DecoderStateWithLoss(next, BigInt(missed))))
        n
      }
    }
  }.ensuring(n => packet.toList == old(packet).toList && agrees(old(st), st, packet, out, n, padded))

  /** Decode one vector at the front of packet. Return its length in bits, leaving
    * the suffix unrestricted. A packet rejected with ErrMalformed or ErrNotGuaranteed
    * counts as missed, as with packetLost. */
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
