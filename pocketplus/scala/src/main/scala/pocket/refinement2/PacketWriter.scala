package pocket.refinement2

import datastructure.Utils.{additionIntPreservedByToBigInt, compareIntPreservedByToBigInt, subtractionIntPreservedByToBigInt}
import datastructure.arrays.BitArray
import pocket.ListLemmas.lemmaPrefixAfterOverwrite
import pocket.PocketImperative.{Errors, Layout, allZeroFrom, copyBitsFrom, lemmaWidth}
import pocket.PocketImperative.Witnesses.bits
import pocket.imperative.RunLengthEncDecMut.{
  prefix, writeBit, writeBits, writeCount, writeDifferencesReversed, writeRunLengthReversed, written
}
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

  @ghost @pure @inline
  private def optional(present: Boolean, bit: Boolean): List[Boolean] =
    if present then List(bit) else Nil[Boolean]()

  /** Append a flag that may be absent. As in the functions below, `before` is the packet up to pos,
    * and an earlier capacity error passes through. */
  @opaque @inlineOnce
  private def writeFlag(out: BitArray, pos: Int, present: Boolean, bit: Boolean, @ghost before: List[Boolean]): Int = {
    StaticChecks.require(out.valid && emitted(out, pos, before))
    requireWitness(writeFlag(bits(8), Errors.ErrCapacity, true, false, List.fill(9)(false)))
    ghostExpr {
      ListSpecs.rightUnitAppend(before)
      assert((before ++ List(bit)).size == before.size + 1)
    }
    if pos < 0 || !present then pos
    else if pos == out.size then Errors.ErrCapacity
    else {
      writeBit(out, pos, bit)
      ghostExpr(check(prefix(out, pos + 1) == before ++ List(bit)))
      pos + 1
    }
  }.ensuring(res => out.valid && out.size == old(out).size && emitted(out, res, before ++ optional(present, bit)))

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

  /** q_t is absent when d_t is set. Otherwise its first bit indicates
    * whether the mask follows. */
  @opaque @inlineOnce
  private def writeMask(mask: BitArray, dt: Boolean, ft: Boolean, out: BitArray, pos: Int, @ghost before: List[Boolean]): Int = {
    StaticChecks.require(mask.valid && out.valid && emitted(out, pos, before))
    require(1 <= mask.size && mask.size <= Layout.MaxF)
    requireWitness(writeMask(bits(8), false, true, bits(8), Errors.ErrCapacity, List.fill(9)(false)))
    ghostExpr {
      lemmaWidth(mask, mask.size)
      compareIntPreservedByToBigInt(mask.size, Layout.MaxF)
    }
    val next = writeFlag(out, pos, !dt, ft, before)
    if dt || !ft then {
      ghostExpr(check(maskField(mask.toList, dt, ft) == optional(!dt, ft)))
      next
    } else {
      val end = if next < 0 then next else writeDifferencesReversed(mask, out, next)
      ghostExpr {
        val diffs = runLengthEncode(xor(mask.toList, leftShift(mask.toList)).reverse)
        lemmaAppendField(out, next, end, before ++ List(true), diffs)
        ListSpecs.appendAssoc(before, List(true), diffs)
        check(emitted(out, end, before ++ maskField(mask.toList, dt, ft)))
      }
      end
    }
  }.ensuring(res => out.valid && out.size == old(out).size && emitted(out, res, before ++ maskField(mask.toList, dt, ft)))

  @ghost @pure
  private def maskField(mask: List[Boolean], dt: Boolean, ft: Boolean): List[Boolean] = {
    require(mask.size <= MAX_F)
    if dt then Nil[Boolean]()
    else if ft then List(true) ++ runLengthEncode(xor(mask, leftShift(mask)).reverse)
    else List(false)
  }

  /** u_t carries either the full input with its bit count, or just the bits selected
    * by the mask, widened by X_t when c_t is set. */
  @opaque @inlineOnce
  private def writePayload(input: BitArray, mask: BitArray, x: BitArray, dt: Boolean, rt: Boolean,
                           includeX: Boolean, out: BitArray, pos: Int, @ghost before: List[Boolean]): Int = {
    StaticChecks.require(input.valid && mask.valid && x.valid && out.valid && emitted(out, pos, before))
    require(1 <= input.size && input.size <= Layout.MaxF && mask.size == input.size && x.size == input.size)
    require(!(dt && rt))
    requireWitness(writePayload(bits(8), bits(8), bits(8), false, true, false, bits(8), Errors.ErrCapacity, List.fill(9)(false)))
    ghostExpr {
      lemmaWidth(input, input.size)
      lemmaWidth(mask, input.size)
      lemmaWidth(x, input.size)
      compareIntPreservedByToBigInt(input.size, 1)
      compareIntPreservedByToBigInt(input.size, Layout.MaxF)
    }
    val next = writeFlag(out, pos, !dt, rt, before)
    @ghost val start = before ++ optional(!dt, rt)
    if rt then {
      @ghost val count = countEncode(input.toList.size)
      val afterCount = if next < 0 then next else writeCount(out, next, input.size)
      ghostExpr(lemmaAppendField(out, next, afterCount, start, count))
      val end = if afterCount < 0 then afterCount else writeRaw(input, out, afterCount)
      ghostExpr {
        lemmaAppendField(out, afterCount, end, start ++ count, input.toList)
        ListSpecs.appendAssoc(before, List(true), count)
        ListSpecs.appendAssoc(before, List(true) ++ count, input.toList)
        check(emitted(out, end, before ++ payload(input.toList, mask.toList, x.toList, dt, rt, includeX)))
      }
      end
    } else {
      val end = if next < 0 then next else Extraction.writeInput(input, mask, x, includeX, out, next)
      ghostExpr {
        val selected = bitExtractionFunction(input.toList, if includeX then or(x.toList, mask.toList) else mask.toList)
        lemmaAppendField(out, next, end, start, selected)
        if dt then ListSpecs.rightUnitAppend(before) else ListSpecs.appendAssoc(before, List(false), selected)
        check(emitted(out, end, before ++ payload(input.toList, mask.toList, x.toList, dt, rt, includeX)))
      }
      end
    }
  }.ensuring(res => out.valid && out.size == old(out).size &&
    emitted(out, res, before ++ payload(input.toList, mask.toList, x.toList, dt, rt, includeX)))

  @ghost @pure
  private def payload(input: List[Boolean], mask: List[Boolean], x: List[Boolean],
                      dt: Boolean, rt: Boolean, includeX: Boolean): List[Boolean] = {
    require(1 <= input.size && input.size <= MAX_F && mask.size == input.size && x.size == input.size)
    val selected = bitExtractionFunction(input, if includeX then or(x, mask) else mask)
    if dt then selected
    else if rt then List(true) ++ countEncode(input.size) ++ input
    else List(false) ++ selected
  }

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
    val e = writeFlag(out, v, sendE, sendY, xv)
    ghostExpr {
      if !sendY then {
        ListSpecs.rightUnitAppend(xe)
        check(xk == xe)
      }
    }
    val k = if e < 0 || !sendY then e else Extraction.writeY(mask, x, out, e)
    ghostExpr(lemmaAppendField(out, e, k, xe, kt))
    val c = writeFlag(out, k, sendY, repeated, xk)
    writeFlag(out, c, true, dt, xk ++ optional(sendY, repeated))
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
      RoundTripProof.lemmaIsAllZeroReverse(x.toList)
    }
    val sendE = vt != 0 && !allZeroFrom(x, 0)
    val sendY = sendE && !Extraction.zeroY(mask, x)
    val dt = !ft && !rt
    ghostExpr {
      assert(dt == Encoder.compDt(ft, rt))
      assert(sendY == (sendE && !isAllZero(bitExtractionFunction(not(mask.toList).reverse, x.toList.reverse))))
      assert(sendE == (BigInt(vt) != 0 && !isAllZero(x.toList.reverse)))
      unfold(packet(input.toList, mask.toList, x.toList, BigInt(vt), repeated, ft, rt))
    }
    @ghost val ht = header(mask.toList, x.toList, BigInt(vt), sendE, sendY, repeated, dt)
    @ghost val qt = maskField(mask.toList, dt, ft)
    @ghost val ut = payload(input.toList, mask.toList, x.toList, dt, rt, sendY && repeated)
    ghostExpr(assert(ht ++ qt ++ ut == packet(input.toList, mask.toList, x.toList, BigInt(vt), repeated, ft, rt)))
    val h = writeHeader(mask, x, vt, sendE, sendY, repeated, dt, out)
    val q = writeMask(mask, dt, ft, out, h, ht)
    writePayload(input, mask, x, dt, rt, sendY && repeated, out, q, ht ++ qt)
  }.ensuring(res => out.valid && out.size == old(out).size && emitted(out, res,
    packet(input.toList, mask.toList, x.toList, BigInt(vt), repeated, ft, rt)))
}
