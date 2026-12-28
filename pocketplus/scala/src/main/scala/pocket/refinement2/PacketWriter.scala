package pocket.refinement2

import datastructure.Utils.{additionIntPreservedByToBigInt, compareIntPreservedByToBigInt, subtractionIntPreservedByToBigInt}
import datastructure.arrays.BitArray
import pocket.ListLemmas.lemmaPrefixAfterOverwrite
import pocket.PocketImperative.{Errors, Layout, allZeroFrom, copyBitsFrom, lemmaWidth}
import pocket.PocketImperative.Witnesses.bits
import pocket.imperative.RunLengthEncDecMut.{prefix, writeBit, writeBits, writeCount, writeRunLengthReversed, written}
import pocket.specification.{Encoder, EncoderState, RoundTripProof}
import pocket.specification.BitVectors.{leftShift, not, or, xor}
import pocket.specification.EncDecUtils.isAllZero
import pocket.specification.RunLengthEncDec.{MAX_F, bitExtractionFunction, countEncode, encodeNBits, pow2, pow2Fast, runLengthEncode}
import stainless.annotation.{ghost, inlineOnce, opaque, pure}
import stainless.collection.{List, ListSpecs, Nil}
import stainless.lang.{BigInt, StaticChecks, ghost => ghostExpr, old, requireWitness, unfold}
import stainless.lang.StaticChecks.Ensuring
import stainless.proof.check

/** Write the fields of o_t in order (blue book 5.3). The mask and x are scratch
  * vectors in natural order. Only the RLE and BE scans change the bit order. */
object PacketWriter {
  /** Copy the uncompressed input after COUNT(F). */
  @opaque @inlineOnce
  private def writeRaw(input: BitArray, out: BitArray, pos: Int): Int = {
    StaticChecks.require(input.valid && out.valid)
    require(0 <= pos && pos <= out.size)
    requireWitness(writeRaw(bits(8), bits(16), 0))
    ghostExpr {
      lemmaWidth(input, input.size)
      lemmaWidth(out, out.size)
      compareIntPreservedByToBigInt(pos, 0)
      subtractionIntPreservedByToBigInt(out.size, input.size)
      compareIntPreservedByToBigInt(pos, out.size - input.size)
    }
    @ghost val before = prefix(out, pos)
    @ghost val capacity = out.size
    if pos > out.size - input.size then {
      ghostExpr(check(BigInt(pos) + input.toList.size > BigInt(out.size)))
      Errors.ErrCapacity
    }
    else {
      ghostExpr {
        assert(BigInt(pos) + input.toList.size <= out.toList.size)
        check(pos <= pos + input.size && pos + input.size <= capacity)
        additionIntPreservedByToBigInt(pos, input.size)
        assert(input.toList.drop(0) == input.toList)
        lemmaPrefixAfterOverwrite(out.toList, BigInt(pos), input.toList)
        unfold(prefix(out, pos))
      }
      copyBitsFrom(out, pos, input, 0)
      ghostExpr {
        check(out.valid && out.size == capacity)
        unfold(prefix(out, pos + input.size))
        check(pos <= pos + input.size && pos + input.size <= out.size &&
          prefix(out, pos + input.size) == before ++ input.toList)
      }
      pos + input.size
    }
  }.ensuring(res => written(old(out), out, pos, res, input.toList))

  /** Temporarily replace the mask with its differences for the RLE scan.
    * The same scratch buffer holds the mask again for the payload. */
  @opaque @inlineOnce
  private def writeDifferences(mask: BitArray, out: BitArray, pos: Int): Int = {
    StaticChecks.require(mask.valid && out.valid)
    require(1 <= mask.size && mask.size <= Layout.MaxF && 0 <= pos && pos <= out.size)
    requireWitness(writeDifferences(bits(8), bits(16), 0))
    ghostExpr {
      lemmaWidth(mask, mask.size)
      compareIntPreservedByToBigInt(mask.size, Layout.MaxF)
      RoundTripProof.lemmaMaskFromDiff(mask.toList)
    }
    @ghost val width = mask.size
    @ghost val original = mask.toList
    EncoderVectors.maskDifference(mask)
    ghostExpr(assert(mask.toList == xor(original, leftShift(original))))
    val end = writeRunLengthReversed(mask, out, pos)
    EncoderVectors.restoreMask(mask)
    ghostExpr(check(mask.valid && mask.size == width && mask.toList == original))
    end
  }.ensuring(res => mask.valid && mask.size == old(mask).size && mask.toList == old(mask).toList &&
    written(old(out), out, pos, res, runLengthEncode(xor(mask.toList, leftShift(mask.toList)).reverse)))

  /** A successful field prefix leaves exactly the suffix to write. If the prefix
    * did not fit, neither does the whole field. */
  @ghost @opaque @inlineOnce
  private def lemmaFieldPrefix(out: BitArray, pos: Int, next: Int, before: List[Boolean],
                               first: List[Boolean], rest: List[Boolean], field: List[Boolean]): Unit = {
    require(out.valid && 0 <= pos && before.size == BigInt(pos) && field == first ++ rest)
    require(if next == Errors.ErrCapacity then BigInt(pos) + first.size > BigInt(out.size)
            else pos <= next && next <= out.size && prefix(out, next) == before ++ first)
    requireWitness(lemmaFieldPrefix(bits(8), 0, Errors.ErrCapacity, Nil[Boolean](),
      List.fill(9)(false), Nil[Boolean](), List.fill(9)(false)))
    ListSpecs.appendAssoc(before, first, rest)
    if next >= 0 then assert(prefix(out, next).size == BigInt(next))
  }.ensuring(_ =>
    if next == Errors.ErrCapacity then BigInt(pos) + field.size > BigInt(out.size)
    else pos <= next && next <= out.size && BigInt(next) + rest.size == BigInt(pos) + field.size &&
      prefix(out, next) ++ rest == before ++ field)

  /** q_t is absent when d_t is set. Otherwise its first bit indicates
    * whether the mask follows. */
  @opaque @inlineOnce
  private def writeMask(mask: BitArray, dt: Boolean, ft: Boolean, out: BitArray, pos: Int): Int = {
    StaticChecks.require(mask.valid && out.valid)
    require(1 <= mask.size && mask.size <= Layout.MaxF && 0 <= pos && pos <= out.size)
    requireWitness(writeMask(bits(8), false, true, bits(16), 0))
    @ghost val before = prefix(out, pos)
    ghostExpr {
      lemmaWidth(mask, mask.size)
      compareIntPreservedByToBigInt(mask.size, Layout.MaxF)
      unfold(maskField(mask.toList, dt, ft))
    }
    val next = writeFlag(out, pos, !dt, ft)
    ghostExpr {
      if !dt && ft then {
        val diffs = runLengthEncode(xor(mask.toList, leftShift(mask.toList)).reverse)
        lemmaFieldPrefix(out, pos, next, before, List(true), diffs, maskField(mask.toList, dt, ft))
      }
    }
    if next < 0 || dt || !ft then next else writeDifferences(mask, out, next)
  }.ensuring(res => mask.valid && mask.size == old(mask).size && mask.toList == old(mask).toList &&
    written(old(out), out, pos, res, maskField(mask.toList, dt, ft)))

  @ghost @pure
  private def maskField(mask: List[Boolean], dt: Boolean, ft: Boolean): List[Boolean] = {
    require(mask.size <= MAX_F)
    if dt then Nil[Boolean]()
    else if ft then List(true) ++ runLengthEncode(xor(mask, leftShift(mask)).reverse)
    else List(false)
  }

  @opaque @inlineOnce
  private def writeCountedInput(input: BitArray, out: BitArray, pos: Int): Int = {
    StaticChecks.require(input.valid && out.valid)
    require(1 <= input.size && input.size <= Layout.MaxF && 0 <= pos && pos <= out.size)
    requireWitness(writeCountedInput(bits(8), bits(16), 0))
    ghostExpr {
      lemmaWidth(input, input.size)
      compareIntPreservedByToBigInt(input.size, 1)
      compareIntPreservedByToBigInt(input.size, Layout.MaxF)
    }
    @ghost val before = prefix(out, pos)
    val next = writeCount(out, pos, input.size)
    ghostExpr {
      val count = countEncode(input.toList.size)
      lemmaFieldPrefix(out, pos, next, before, count, input.toList, count ++ input.toList)
    }
    if next < 0 then next else writeRaw(input, out, next)
  }.ensuring(res => written(old(out), out, pos, res, countEncode(input.toList.size) ++ input.toList))

  /** u_t carries either the full input with its bit count, or just the bits selected
    * by the mask, widened by X_t when c_t is set. */
  @opaque @inlineOnce
  private def writePayload(input: BitArray, mask: BitArray, x: BitArray, dt: Boolean, rt: Boolean,
                           includeX: Boolean, out: BitArray, pos: Int): Int = {
    StaticChecks.require(input.valid && mask.valid && x.valid && out.valid)
    require(1 <= input.size && input.size <= Layout.MaxF && mask.size == input.size && x.size == input.size)
    require(0 <= pos && pos <= out.size && !(dt && rt))
    requireWitness(writePayload(bits(8), bits(8), bits(8), false, true, false, bits(16), 0))
    ghostExpr {
      lemmaWidth(input, input.size)
      lemmaWidth(mask, input.size)
      lemmaWidth(x, input.size)
      compareIntPreservedByToBigInt(input.size, 1)
      compareIntPreservedByToBigInt(input.size, Layout.MaxF)
    }
    @ghost val before = prefix(out, pos)
    val next = writeFlag(out, pos, !dt, rt)
    ghostExpr {
      val selected = bitExtractionFunction(input.toList, if includeX then or(x.toList, mask.toList) else mask.toList)
      val data = if rt then countEncode(input.toList.size) ++ input.toList else selected
      if rt then ListSpecs.appendAssoc(List(true), countEncode(input.toList.size), input.toList)
      lemmaFieldPrefix(out, pos, next, before, optional(!dt, rt), data,
        payload(input.toList, mask.toList, x.toList, dt, rt, includeX))
    }
    if next < 0 then next
    else if rt then writeCountedInput(input, out, next)
    else Extraction.writeInput(input, mask, x, includeX, out, next)
  }.ensuring(res => written(old(out), out, pos, res, payload(input.toList, mask.toList, x.toList, dt, rt, includeX)))

  @ghost @pure
  private def payload(input: List[Boolean], mask: List[Boolean], x: List[Boolean],
                      dt: Boolean, rt: Boolean, includeX: Boolean): List[Boolean] = {
    require(1 <= input.size && input.size <= MAX_F && mask.size == input.size && x.size == input.size)
    val selected = bitExtractionFunction(input, if includeX then or(x, mask) else mask)
    if dt then selected
    else if rt then List(true) ++ countEncode(input.size) ++ input
    else List(false) ++ selected
  }

  @ghost @pure @inline
  private def optional(present: Boolean, bit: Boolean): List[Boolean] =
    if present then List(bit) else Nil[Boolean]()

  @opaque @inlineOnce
  private def writeFlag(out: BitArray, pos: Int, present: Boolean, bit: Boolean): Int = {
    StaticChecks.require(out.valid)
    require(0 <= pos && pos <= out.size)
    requireWitness(writeFlag(bits(8), 0, true, false))
    @ghost val before = prefix(out, pos)
    @ghost val capacity = out.size
    if !present then {
      ghostExpr {
        ListSpecs.rightUnitAppend(before)
        check(before ++ optional(present, bit) == before)
      }
      pos
    } else if pos == out.size then {
      ghostExpr(check(BigInt(pos) + optional(present, bit).size > BigInt(capacity)))
      Errors.ErrCapacity
    } else {
      ghostExpr(additionIntPreservedByToBigInt(pos, 1))
      writeBit(out, pos, bit)
      ghostExpr {
        check(out.valid && out.size == capacity && pos + 1 > pos && pos + 1 <= capacity &&
          prefix(out, pos + 1) == before ++ optional(present, bit))
      }
      pos + 1
    }
  }.ensuring(res => written(old(out), out, pos, res, optional(present, bit)))

  /** X_t is read backwards, followed by V_t on four bits. */
  @opaque @inlineOnce
  private def writeXV(x: BitArray, vt: Int, out: BitArray): Int = {
    StaticChecks.require(x.valid && out.valid)
    require(x.size <= Layout.MaxF && 0 <= vt && vt <= 15)
    requireWitness(writeXV(bits(8), 0, bits(16)))
    ghostExpr {
      lemmaWidth(x, x.size)
      compareIntPreservedByToBigInt(x.size, Layout.MaxF)
      compareIntPreservedByToBigInt(vt, 0)
      compareIntPreservedByToBigInt(vt, 15)
      assert(pow2Fast(4) == 16)
      unfold(prefix(out, 0))
      assert(prefix(out, 0) == Nil[Boolean]())
    }
    @ghost val encodedX = runLengthEncode(x.toList.reverse)
    @ghost val encodedV = encodeNBits(BigInt(vt), 4, pow2Fast(4))
    val pos = writeRunLengthReversed(x, out, 0)
    ghostExpr {
      if pos >= 0 then {
        assert(prefix(out, pos) == encodedX)
        check(BigInt(pos) == encodedX.size)
      }
      assert(pow2(BigInt(4)) == pow2Fast(4))
      assert(encodedV.size == 4)
    }
    val end = if pos < 0 then pos
    else if out.size - pos < 4 then {
      ghostExpr {
        subtractionIntPreservedByToBigInt(out.size, pos)
        compareIntPreservedByToBigInt(out.size - pos, 4)
        check(BigInt(pos) + encodedV.size > BigInt(out.size))
      }
      Errors.ErrCapacity
    } else {
      writeBits(out, pos, vt, 4)
      ghostExpr(check(pos <= pos + 4 && pos + 4 <= out.size && prefix(out, pos + 4) == encodedX ++ encodedV))
      pos + 4
    }
    ghostExpr(lemmaAppendField(out, pos, end, encodedX, encodedV))
    end
  }.ensuring(res => out.valid && out.size == old(out).size && emitted(out, res,
    runLengthEncode(x.toList.reverse) ++ encodeNBits(BigInt(vt), 4, pow2Fast(4))))

  @ghost @pure
  private def header(mask: List[Boolean], x: List[Boolean], vt: BigInt, sendE: Boolean,
                     sendY: Boolean, repeated: Boolean, dt: Boolean): List[Boolean] = {
    require(mask.size == x.size && x.size <= MAX_F && 0 <= vt && vt <= 15)
    val kt = if sendY then bitExtractionFunction(not(mask).reverse, x.reverse) else Nil[Boolean]()
    runLengthEncode(x.reverse) ++ encodeNBits(vt, 4, pow2Fast(4)) ++ optional(sendE, sendY) ++
      kt ++ optional(sendY, repeated) ++ List(dt)
  }

  /** A packet prefix written from bit zero, or a capacity error. */
  @ghost @pure @inline
  private def emitted(out: BitArray, n: Int, expected: List[Boolean]): Boolean = {
    require(out.valid)
    if n == Errors.ErrCapacity then expected.size > BigInt(out.size)
    else 0 <= n && n <= out.size && prefix(out, n) == expected && BigInt(n) == expected.size
  }

  /** A component written at the previous cursor extends the prefix. A capacity
    * error propagates because adding the next field cannot shorten the packet. */
  @ghost @opaque @inlineOnce
  private def lemmaAppendField(out: BitArray, pos: Int, end: Int, before: List[Boolean], field: List[Boolean]): Unit = {
    require(out.valid)
    require(if pos == Errors.ErrCapacity then end == pos && before.size > BigInt(out.size)
            else 0 <= pos && BigInt(pos) == before.size &&
              (if end == Errors.ErrCapacity then BigInt(pos) + field.size > BigInt(out.size)
               else pos <= end && end <= out.size && prefix(out, end) == before ++ field))
    requireWitness(lemmaAppendField(bits(8), 0, Errors.ErrCapacity, Nil[Boolean](), List.fill(9)(false)))
    if end >= 0 then assert(prefix(out, end).size == BigInt(end))
    else assert((before ++ field).size == before.size + field.size)
  }.ensuring(_ => emitted(out, end, before ++ field))

  /** Write e_t, k_t, c_t and d_t after X_t and V_t. The c_t bit is present
    * exactly when we send y_t. */
  @opaque @inlineOnce
  private def writeHeader(mask: BitArray, x: BitArray, vt: Int, sendE: Boolean, sendY: Boolean,
                          repeated: Boolean, dt: Boolean, out: BitArray): Int = {
    StaticChecks.require(mask.valid && x.valid && out.valid)
    require(mask.size == x.size && x.size <= Layout.MaxF && 0 <= vt && vt <= 15)
    requireWitness(writeHeader(bits(8), bits(8), 0, false, false, false, true, bits(16)))
    ghostExpr {
      lemmaWidth(mask, x.size)
      lemmaWidth(x, x.size)
      compareIntPreservedByToBigInt(x.size, Layout.MaxF)
      compareIntPreservedByToBigInt(vt, 0)
      compareIntPreservedByToBigInt(vt, 15)
      unfold(header(mask.toList, x.toList, BigInt(vt), sendE, sendY, repeated, dt))
    }
    @ghost val xv = runLengthEncode(x.toList.reverse) ++ encodeNBits(BigInt(vt), 4, pow2Fast(4))
    @ghost val xe = xv ++ optional(sendE, sendY)
    @ghost val kt = if sendY then bitExtractionFunction(not(mask.toList).reverse, x.toList.reverse) else Nil[Boolean]()
    @ghost val xk = xe ++ kt
    val v = writeXV(x, vt, out)
    val e = if v < 0 then v else writeFlag(out, v, sendE, sendY)
    ghostExpr(lemmaAppendField(out, v, e, xv, optional(sendE, sendY)))
    ghostExpr {
      if !sendY then {
        ListSpecs.rightUnitAppend(xe)
        check(xk == xe)
      }
    }
    val k = if e < 0 || !sendY then e else Extraction.writeY(mask, x, out, e)
    ghostExpr(lemmaAppendField(out, e, k, xe, kt))
    val c = if k < 0 then k else writeFlag(out, k, sendY, repeated)
    ghostExpr(lemmaAppendField(out, k, c, xk, optional(sendY, repeated)))
    val end = if c < 0 then c else writeFlag(out, c, true, dt)
    ghostExpr(lemmaAppendField(out, c, end, xk ++ optional(sendY, repeated), List(dt)))
    end
  }.ensuring(res => out.valid && out.size == old(out).size && emitted(out, res,
    header(mask.toList, x.toList, BigInt(vt), sendE, sendY, repeated, dt)))

  @ghost @pure
  def packet(input: List[Boolean], mask: List[Boolean], x: List[Boolean], vt: BigInt,
             repeated: Boolean, ft: Boolean, rt: Boolean): List[Boolean] = {
    require(1 <= input.size && input.size <= MAX_F && mask.size == input.size && x.size == input.size)
    require(0 <= vt && vt <= 15)
    val sendE = vt != 0 && !isAllZero(x.reverse)
    val sendY = sendE && !isAllZero(bitExtractionFunction(not(mask).reverse, x.reverse))
    val dt = Encoder.compDt(ft, rt)
    header(mask, x, vt, sendE, sendY, repeated, dt) ++ maskField(mask, dt, ft) ++
      payload(input, mask, x, dt, rt, sendY && repeated)
  }

  /** R1 passes the uncombined changes and p history to assemblePacket. The writer
    * receives their OR and the result of the p count instead. */
  @ghost @opaque @inlineOnce
  def lemmaPacketEquivalent(input: List[Boolean], pt: Boolean, ft: Boolean, rt: Boolean,
                            mask: List[Boolean], change: List[Boolean], recent: List[List[Boolean]],
                            vt: BigInt, pts: List[Boolean]): Unit = {
    require(1 <= input.size && input.size <= MAX_F && mask.size == input.size && change.size == input.size)
    require(recent.forall(v => v.size == input.size) && 0 <= vt && vt <= 15)
    ListSpecs.listAppendValidProp(List(change), recent, (v: List[Boolean]) => v.size == input.size)
    val x = or(input.size, recent ++ List(change))
    ListSpecs.reverseReverse(x)
    val y = bitExtractionFunction(not(mask).reverse, x.reverse)
    if !isAllZero(y) then assert(!y.isEmpty)
  }.ensuring(_ => packet(input, mask, or(input.size, recent ++ List(change)), vt,
      EncoderState.ptSetMoreThanOnce(pts, pt, vt + 1), ft, rt) ==
    Encoder.assemblePacket(input.size, input, pt, ft, rt, mask, change, recent, vt, pts))

  @opaque @inlineOnce
  def writePacket(input: BitArray, mask: BitArray, x: BitArray, vt: Int, repeated: Boolean,
                  ft: Boolean, rt: Boolean, out: BitArray): Int = {
    StaticChecks.require(input.valid && mask.valid && x.valid && out.valid)
    require(1 <= input.size && input.size <= Layout.MaxF && mask.size == input.size && x.size == input.size)
    require(0 <= vt && vt <= 15)
    requireWitness(writePacket(bits(8), bits(8), bits(8), 0, false, true, true, bits(16)))
    ghostExpr {
      lemmaWidth(input, input.size)
      lemmaWidth(mask, input.size)
      lemmaWidth(x, input.size)
      compareIntPreservedByToBigInt(input.size, 1)
      compareIntPreservedByToBigInt(input.size, Layout.MaxF)
      compareIntPreservedByToBigInt(vt, 0)
      compareIntPreservedByToBigInt(vt, 15)
      if isAllZero(x.toList) then RoundTripProof.lemmaIsAllZeroReverse(x.toList)
      else if isAllZero(x.toList.reverse) then {
        RoundTripProof.lemmaIsAllZeroReverse(x.toList.reverse)
        ListSpecs.reverseReverse(x.toList)
      }
    }
    val sendE = vt != 0 && !allZeroFrom(x, 0)
    val sendY = sendE && !Extraction.zeroY(mask, x)
    val dt = !ft && !rt
    @ghost val original = mask.toList
    ghostExpr {
      assert(dt == Encoder.compDt(ft, rt))
      assert(sendY == (sendE && !isAllZero(bitExtractionFunction(not(original).reverse, x.toList.reverse))))
      assert(sendE == (BigInt(vt) != 0 && !isAllZero(x.toList.reverse)))
      unfold(packet(input.toList, mask.toList, x.toList, BigInt(vt), repeated, ft, rt))
    }
    @ghost val ht = header(mask.toList, x.toList, BigInt(vt), sendE, sendY, repeated, dt)
    @ghost val qt = maskField(mask.toList, dt, ft)
    @ghost val ut = payload(input.toList, original, x.toList, dt, rt, sendY && repeated)
    ghostExpr(assert(ht ++ qt ++ ut == packet(input.toList, original, x.toList, BigInt(vt), repeated, ft, rt)))
    val h = writeHeader(mask, x, vt, sendE, sendY, repeated, dt, out)
    val q = if h < 0 then h else writeMask(mask, dt, ft, out, h)
    ghostExpr {
      assert(mask.toList == original)
      lemmaAppendField(out, h, q, ht, qt)
    }
    val end = if q < 0 then q else writePayload(input, mask, x, dt, rt, sendY && repeated, out, q)
    ghostExpr(lemmaAppendField(out, q, end, ht ++ qt, ut))
    end
  }.ensuring(res => mask.valid && mask.size == old(mask).size &&
    out.valid && out.size == old(out).size && emitted(out, res, packet(input.toList, old(mask).toList, x.toList, BigInt(vt), repeated, ft, rt)))
}
