package pocket.imperative

import stainless.lang.{BigInt, StaticChecks, decreases, ghost => ghostExpr, old, requireWitness, unfold}
import stainless.lang.StaticChecks.Ensuring
import stainless.annotation.{cCode, ghost, inlineOnce, opaque, pure}
import stainless.collection.{Cons, List, ListSpecs}
import scala.annotation.tailrec
import datastructure.Utils.{compareIntPreservedByToBigInt, subtractionIntPreservedByToBigInt}
import datastructure.arrays.BitArray
import pocket.ListLemmas
import pocket.PocketExecSpecLemmas.{
  lemmaCountEncodeOne, lemmaCountEncodeSmall, lemmaCountPrefix, lemmaEncodeNBitsStep,
  lemmaRunLengthEncodeZeros, lemmaRunLengthEncodeZerosThenOne, lemmaShiftIsPow2, lemmaZerosThenZero
}
import pocket.PocketImperative.{Errors, Layout, Witnesses}
import pocket.specification.BitVectors.{leftShift, xor}
import pocket.specification.RunLengthEncDec.{
  MAX_F, ONE, ZERO, countE, countEncode, encodeNBits, floorLog2, pow2, pow2Fast, runLengthEncode
}

/** The basic encoding functions (blue book 5.2), written into a bit array. Each function writes from a position of
  * the output and is specified by the bits it appends to those before that position, so that the calls compose
  * by concatenation, like the lists of the functional specification. */
object RunLengthEncDecMut {

  /** The first n bits of a, as a list. It is opaque: the functions below are specified by equations between
    * prefixes, and only `writeBit` needs to know what a prefix is made of. */
  @ghost @pure @opaque
  def prefix(a: BitArray, n: Int): List[Boolean] = {
    require(a.valid && 0 <= n && n <= a.size)
    datastructure.Utils.compareIntPreservedByToBigInt(n, a.size)
    datastructure.Utils.compareIntPreservedByToBigInt(n, 0)
    a.toList.take(BigInt(n))
  }.ensuring(res => res.size == BigInt(n))

  /** A successful write appends exactly bits. Capacity errors are possible only if
    * the remaining space is too small. The output may then be partially written. */
  @ghost @pure @inline
  def written(before: BitArray, out: BitArray, pos: Int, res: Int, bits: List[Boolean]): Boolean = {
    require(before.valid && 0 <= pos && pos <= before.size)
    out.valid && out.size == before.size &&
      (if res == Errors.ErrCapacity then BigInt(pos) + bits.size > BigInt(out.size)
       else pos <= res && res <= out.size && prefix(out, res) == prefix(before, pos) ++ bits)
  }

  /** Writes bit b at position pos. */
  @opaque @inlineOnce
  def writeBit(out: BitArray, pos: Int, b: Boolean): Unit = {
    StaticChecks.require(out.valid)
    require(0 <= pos && pos < out.size)
    requireWitness(writeBit(Witnesses.bits(8), 0, false))
    ghostExpr({
      val n = out.size
      datastructure.Utils.compareIntPreservedByToBigInt(pos, n)
      assert(BigInt(pos) < out.toList.size)
      datastructure.Utils.additionIntPreservedByToBigInt(pos, 1)
      ListLemmas.lemmaUpdatedTakeSnoc(out.toList, BigInt(pos), b)
      unfold(prefix(out, pos))
    })
    out(pos) = b
    ghostExpr(unfold(prefix(out, pos + 1)))
  }.ensuring(_ => out.valid && out.size == old(out).size && prefix(out, pos + 1) == prefix(old(out), pos) ++ List(b))

  /** Writes the k low bits of rem from position pos, most significant first, where half is 2^(k-1). This is
    * encodeNBits of the specification: compare with the weight of the bit, subtract it, halve it. */
  @tailrec
  def writeBitsFrom(out: BitArray, pos: Int, rem: Int, k: Int, half: Int): Unit = {
    StaticChecks.require(out.valid)
    require(1 <= k && k <= 30 && 0 <= pos && pos <= out.size - k && 0 <= rem && 0 <= half)
    StaticChecks.require(BigInt(half) == pow2(BigInt(k) - 1) && BigInt(rem) < pow2(BigInt(k)))
    decreases(k)
    requireWitness(writeBitsFrom(Witnesses.bits(8), 0, 5, 3, 4))
    @ghost val before = prefix(out, pos)
    val bit = rem >= half
    if (k > 1) {
      val rest = if (bit) rem - half else rem
      ghostExpr({
        lemmaEncodeNBitsStep(rem, k, half)
        ListLemmas.lemmaAppendCons(before, bit, encodeNBits(BigInt(rest), BigInt(k - 1), pow2(BigInt(k - 1))))
      })
      writeBit(out, pos, bit)
      writeBitsFrom(out, pos + 1, rest, k - 1, half >>> 1)
    } else {
      writeBit(out, pos, bit)
    }
  }.ensuring(_ => out.valid && out.size == old(out).size &&
    prefix(out, pos + k) == prefix(old(out), pos) ++ encodeNBits(BigInt(rem), BigInt(k), pow2(BigInt(k))))

  /** Writes the n low bits of value from position pos, most significant first. */
  @opaque @inlineOnce
  def writeBits(out: BitArray, pos: Int, value: Int, n: Int): Unit = {
    StaticChecks.require(out.valid)
    require(1 <= n && n <= 30 && 0 <= pos && pos <= out.size - n && 0 <= value)
    StaticChecks.require(BigInt(value) < pow2(BigInt(n)))
    requireWitness(writeBits(Witnesses.bits(8), 0, 5, 3))
    ghostExpr(lemmaShiftIsPow2(n - 1))
    writeBitsFrom(out, pos, value, n, 1 << (n - 1))
  }.ensuring(_ => out.valid && out.size == old(out).size &&
    prefix(out, pos + n) == prefix(old(out), pos) ++ encodeNBits(BigInt(value), BigInt(n), pow2(BigInt(n))))

  /** floor(log2(n)) for 32 <= n <= MaxF, by comparisons as in the specification: no division and no loop. */
  def log2Floor(n: Int): Int = {
    require(32 <= n && n <= Layout.MaxF)
    if (n <= 63) 5
    else if (n <= 127) 6
    else if (n <= 255) 7
    else if (n <= 511) 8
    else if (n <= 1023) 9
    else if (n <= 2047) 10
    else if (n <= 4095) 11
    else if (n <= 8191) 12
    else if (n <= 16383) 13
    else if (n <= 32767) 14
    else 15
  }.ensuring(res => 5 <= res && res <= 15 && BigInt(res) == floorLog2(BigInt(n)))

  /** The number of bits E on which COUNT writes a - 2 when a >= 34 (blue book 5.2.2, countE in the specification). */
  def countWidth(a: Int): Int = {
    require(34 <= a && a <= Layout.MaxF)
    2 * (log2Floor(a - 2) + 1) - 6
  }.ensuring(res => 6 <= res && res <= 26)

  /** COUNT(a) for a >= 34 is 111 followed by a - 2 on countWidth(a) bits. */
  @ghost @opaque @inlineOnce
  def lemmaCountEncodeLarge(a: Int): Unit = {
    require(34 <= a && a <= Layout.MaxF)
    assert(BigInt(countWidth(a)) == countE(BigInt(a - 2)))
    assert(BigInt(a - 2) < pow2Fast(countE(BigInt(a - 2))))
    lemmaCountPrefix()
  }.ensuring(_ => BigInt(7) < pow2(BigInt(3)) && BigInt(a - 2) < pow2(BigInt(countWidth(a))) &&
    countEncode(BigInt(a)) == encodeNBits(BigInt(7), BigInt(3), pow2(BigInt(3))) ++ encodeNBits(BigInt(a - 2), BigInt(countWidth(a)), pow2(BigInt(countWidth(a)))))

  /** Length of COUNT(a) in the three cases tested by the writer. */
  @ghost @opaque @inlineOnce
  private def lemmaCountLength(a: Int): Unit = {
    require(1 <= a && a <= Layout.MaxF)
    compareIntPreservedByToBigInt(a, 1)
    compareIntPreservedByToBigInt(a, 33)
    if a >= 34 then {
      subtractionIntPreservedByToBigInt(a, 2)
      assert(BigInt(countWidth(a)) == countE(BigInt(a - 2)))
    }
  }.ensuring(_ => countEncode(BigInt(a)).size ==
    (if a == 1 then BigInt(1) else if a <= 33 then BigInt(8) else 3 + BigInt(countWidth(a))))

  /** The two writes of COUNT(a) append the tag and the value in that order. */
  @ghost @opaque @inlineOnce
  private def lemmaCountFields(a: Int, before: List[Boolean], tag: List[Boolean], value: List[Boolean]): Unit = {
    require(2 <= a && a <= Layout.MaxF)
    require(countEncode(BigInt(a)) == tag ++ value)
    requireWitness(lemmaCountFields(2, List[Boolean](), List(true, true, false), List.fill(5)(false)))
    ListSpecs.appendAssoc(before, tag, value)
    ()
  }.ensuring(_ => (before ++ tag) ++ value == before ++ countEncode(BigInt(a)))

  /** Testing available space against an encoded width also bounds the ending position. */
  @ghost @opaque @inlineOnce
  private def lemmaCountFits(pos: Int, size: Int, width: Int, length: BigInt): Unit = {
    require(0 <= pos && pos <= size && 1 <= width && BigInt(width) == length)
    subtractionIntPreservedByToBigInt(size, pos)
    compareIntPreservedByToBigInt(size - pos, width)
    if width <= size - pos then datastructure.Utils.additionIntPreservedByToBigInt(pos, width)
  }.ensuring(_ => if size - pos < width then BigInt(size) < BigInt(pos) + length
    else pos < pos + width && pos + width <= size && BigInt(pos + width) == BigInt(pos) + length)

  /** Writes COUNT(a) (blue book 5.2.2) from position pos. Returns the position after it, or Errors.ErrCapacity if
    * it does not fit in out, which may then have been written anywhere from pos on. */
  @opaque @inlineOnce
  def writeCount(out: BitArray, pos: Int, a: Int): Int = {
    StaticChecks.require(out.valid)
    require(1 <= a && a <= Layout.MaxF && 0 <= pos && pos <= out.size)
    val room = out.size - pos
    ghostExpr(lemmaCountLength(a))
    @ghost val length = countEncode(BigInt(a)).size
    @ghost val before = prefix(out, pos)
    if (a == 1) {
      ghostExpr(lemmaCountFits(pos, out.size, 1, length))
      if (room < 1) {
        Errors.ErrCapacity
      } else {
        ghostExpr(lemmaCountEncodeOne(a))
        writeBit(out, pos, false)
        pos + 1
      }
    } else if (a <= 33) {
      ghostExpr(lemmaCountFits(pos, out.size, 8, length))
      if (room < 8) {
        Errors.ErrCapacity
      } else {
        ghostExpr({
          lemmaCountEncodeSmall(a)
          lemmaCountFields(a, before, encodeNBits(BigInt(6), BigInt(3), pow2(BigInt(3))), encodeNBits(BigInt(a - 2), BigInt(5), pow2(BigInt(5))))
        })
        writeBits(out, pos, 6, 3)
        writeBits(out, pos + 3, a - 2, 5)
        pos + 8
      }
    } else {
      val e = countWidth(a)
      ghostExpr {
        datastructure.Utils.additionIntPreservedByToBigInt(3, e)
        lemmaCountFits(pos, out.size, 3 + e, length)
      }
      if (room < 3 + e) {
        Errors.ErrCapacity
      } else {
        ghostExpr({
          lemmaCountEncodeLarge(a)
          lemmaCountFields(a, before, encodeNBits(BigInt(7), BigInt(3), pow2(BigInt(3))), encodeNBits(BigInt(a - 2), BigInt(e), pow2(BigInt(e))))
        })
        writeBits(out, pos, 7, 3)
        writeBits(out, pos + 3, a - 2, e)
        pos + 3 + e
      }
    }
  }.ensuring(res => out.valid && out.size == old(out).size && (
    if res == Errors.ErrCapacity then BigInt(out.size) < BigInt(pos) + countEncode(BigInt(a)).size
    else pos < res && res <= out.size && BigInt(res) == BigInt(pos) + countEncode(BigInt(a)).size &&
      prefix(out, res) == prefix(old(out), pos) ++ countEncode(BigInt(a))))

  /** The sizes met while scanning a vector of at most MaxF bits, as the specification states them. */
  @ghost @opaque @inlineOnce
  def lemmaScanBounds(n: Int, run: Int, size: Int): Unit = {
    require(0 <= n && n <= size && size <= Layout.MaxF && 0 <= run && run <= size - n)
  }.ensuring(_ => BigInt(0) <= BigInt(run) && BigInt(0) <= BigInt(n) && BigInt(run) + BigInt(n) <= MAX_F)

  /** The vector to encode: x itself, or x XOR (x << 1) for the mask in q_t (blue book 5.3.3.2). */
  @ghost @pure @opaque
  def scanned(x: List[Boolean], diff: Boolean): List[Boolean] = {
    if diff then xor(x, leftShift(x)) else x
  }.ensuring(_.size == x.size)

  /** Bit i of x XOR (x << 1) compares bit i of x with the next one, or with zero at the end. */
  @ghost @opaque @inlineOnce
  def lemmaDifferenceAt(x: List[Boolean], i: BigInt): Unit = {
    require(0 <= i && i < x.size)
    decreases(i)
    if i > 0 then lemmaDifferenceAt(x.tail, i - 1)
  }.ensuring(_ => xor(x, leftShift(x))(i) == (x(i) != (i + 1 < x.size && x(i + 1))))

  /** What is left to write of a run-length encoding when the bits n - 1 down to 0 of x are still to be scanned
    * and the last `run` bits scanned were zeros: the encoding of these zeros followed by those bits, in scanning
    * order. The scan is specified by how this list shrinks. */
  @ghost @pure @opaque
  def pendingRunLength(x: BitArray, diff: Boolean, n: Int, run: Int): List[Boolean] = {
    require(x.valid && 0 <= n && n <= x.size && x.size <= Layout.MaxF && 0 <= run && run <= x.size - n)
    lemmaScanBounds(n, run, x.size)
    val zeros = List.fill(BigInt(run))(ZERO)
    if n == 0 then {
      ListSpecs.rightUnitAppend(zeros)
      lemmaRunLengthEncodeZeros(BigInt(run))
    }
    runLengthEncode(zeros ++ scanned(x.toList, diff).take(BigInt(n)).reverse)
  }.ensuring(rest => n != 0 || rest == List(ONE, ZERO))

  /** Bit i of the vector to encode, computed from x during the scan. */
  @pure
  def scannedBit(x: BitArray, diff: Boolean, i: Int): Boolean = {
    StaticChecks.require(x.valid)
    require(0 <= i && i < x.size)
    requireWitness(scannedBit(Witnesses.bits(8), true, 0))
    ghostExpr {
      datastructure.Utils.compareIntPreservedByToBigInt(i, x.size)
      datastructure.Utils.additionIntPreservedByToBigInt(i, 1)
      datastructure.Utils.compareIntPreservedByToBigInt(i + 1, x.size)
      unfold(scanned(x.toList, diff))
      if diff then lemmaDifferenceAt(x.toList, BigInt(i))
    }
    x(i) != (diff && i + 1 < x.size && x(i + 1))
  }.ensuring(res => res == scanned(x.toList, diff)(BigInt(i)))

  /** The first i + 1 bits to encode in reverse order are bit i followed by the first i bits in reverse order. */
  @ghost @opaque @inlineOnce
  def lemmaScannedReverseCons(x: BitArray, diff: Boolean, i: Int): Unit = {
    require(x.valid && 0 <= i && i < x.size)
    requireWitness(lemmaScannedReverseCons(Witnesses.bits(8), true, 0))
    datastructure.Utils.compareIntPreservedByToBigInt(i, x.size)
    datastructure.Utils.additionIntPreservedByToBigInt(i, 1)
    ListLemmas.lemmaTakeReverseCons(scanned(x.toList, diff), BigInt(i))
  }.ensuring(_ => scanned(x.toList, diff).take(BigInt(i + 1)).reverse ==
    Cons(scannedBit(x, diff, i), scanned(x.toList, diff).take(BigInt(i)).reverse))

  /** Scanning a zero adds it to the run. Here and below, the scanned bit is a case of the postcondition rather
    * than a precondition, because checking a witness for that precondition is slow. */
  @ghost @opaque @inlineOnce
  def lemmaPendingZero(x: BitArray, diff: Boolean, n: Int, run: Int): Unit = {
    require(x.valid && 1 <= n && n <= x.size && x.size <= Layout.MaxF && 0 <= run && run <= x.size - n)
    requireWitness(lemmaPendingZero(Witnesses.bits(8), true, 8, 0))
    lemmaScannedReverseCons(x, diff, n - 1)
    datastructure.Utils.additionIntPreservedByToBigInt(run, 1)
    lemmaZerosThenZero(BigInt(run), scanned(x.toList, diff).take(BigInt(n - 1)).reverse)
    unfold(pendingRunLength(x, diff, n, run))
    unfold(pendingRunLength(x, diff, n - 1, run + 1))
  }.ensuring(_ => scannedBit(x, diff, n - 1) ||
    pendingRunLength(x, diff, n, run) == pendingRunLength(x, diff, n - 1, run + 1))

  /** Scanning a one ends the run: COUNT(run + 1) is due, then what follows with an empty run. */
  @ghost @opaque @inlineOnce
  def lemmaPendingOne(x: BitArray, diff: Boolean, n: Int, run: Int, before: List[Boolean]): Unit = {
    require(x.valid && 1 <= n && n <= x.size && x.size <= Layout.MaxF && 0 <= run && run <= x.size - n)
    requireWitness(lemmaPendingOne(Witnesses.bits(8), true, 8, 0, List[Boolean]()))
    lemmaScanBounds(n, run, x.size)
    lemmaScannedReverseCons(x, diff, n - 1)
    datastructure.Utils.additionIntPreservedByToBigInt(run, 1)
    datastructure.Utils.subtractionIntPreservedByToBigInt(n, 1)
    val rest = scanned(x.toList, diff).take(BigInt(n - 1)).reverse
    lemmaRunLengthEncodeZerosThenOne(BigInt(run), rest)
    unfold(pendingRunLength(x, diff, n, run))
    unfold(pendingRunLength(x, diff, n - 1, 0))
    ListSpecs.appendAssoc(before, countEncode(BigInt(run + 1)), pendingRunLength(x, diff, n - 1, 0))
    ()
  }.ensuring(_ => {
    val count = countEncode(BigInt(run + 1))
    val remaining = pendingRunLength(x, diff, n - 1, 0)
    val pending = pendingRunLength(x, diff, n, run)
    !scannedBit(x, diff, n - 1) || ((before ++ count) ++ remaining == before ++ pending &&
      pending.size == count.size + remaining.size && remaining.size >= 0)
  })

  /** The final two calls to writeBit append the terminator. */
  @ghost @opaque @inlineOnce
  private def lemmaPendingEnd(before: List[Boolean], pending: List[Boolean]): Unit = {
    require(pending == List(ONE, ZERO))
    ListLemmas.lemmaAppendCons(before, ONE, List(ZERO))
  }.ensuring(_ => pending.size == 2 && before ++ pending == (before ++ List(ONE)) ++ List(ZERO))

  /** Before the scan, everything is pending: the encoding of the vector read from its last bit to its first. */
  @ghost @opaque @inlineOnce
  def lemmaPendingAll(x: BitArray, diff: Boolean): Unit = {
    require(x.valid && x.size <= Layout.MaxF)
    ListLemmas.lemmaTakeAtLeastSize(scanned(x.toList, diff), BigInt(x.size))
    unfold(pendingRunLength(x, diff, x.size, 0))
  }.ensuring(_ => pendingRunLength(x, diff, x.size, 0) == runLengthEncode(scanned(x.toList, diff).reverse))

  /** Scans the bits n - 1 down to 0 of x, after a run of `run` zeros, and writes from position pos what is left of
    * the run-length encoding: COUNT(run + 1) at each one, and the terminator at the end. */
  @tailrec
  @opaque @inlineOnce
  def writeRunLengthFrom(x: BitArray, diff: Boolean, n: Int, run: Int, out: BitArray, pos: Int): Int = {
    StaticChecks.require(x.valid && out.valid)
    require(0 <= n && n <= x.size && x.size <= Layout.MaxF && 0 <= run && run <= x.size - n && 0 <= pos && pos <= out.size)
    requireWitness(writeRunLengthFrom(Witnesses.bits(8), true, 8, 0, Witnesses.bits(16), 0))
    decreases(n)
    @ghost val before = prefix(out, pos)
    if (n == 0) {
      ghostExpr(lemmaPendingEnd(before, pendingRunLength(x, diff, n, run)))
      if (out.size - pos < 2) {
        ghostExpr {
          subtractionIntPreservedByToBigInt(out.size, pos)
          compareIntPreservedByToBigInt(out.size - pos, 2)
        }
        Errors.ErrCapacity
      } else {
        writeBit(out, pos, true)
        writeBit(out, pos + 1, false)
        pos + 2
      }
    } else if (scannedBit(x, diff, n - 1)) {
      ghostExpr(lemmaPendingOne(x, diff, n, run, before))
      val next = writeCount(out, pos, run + 1)
      if (next < 0) next
      else writeRunLengthFrom(x, diff, n - 1, 0, out, next)
    } else {
      ghostExpr(lemmaPendingZero(x, diff, n, run))
      writeRunLengthFrom(x, diff, n - 1, run + 1, out, pos)
    }
  }.ensuring(res => x.valid && x.toList == old(x).toList && out.valid && out.size == old(out).size && (
    if res == Errors.ErrCapacity then BigInt(out.size) < BigInt(pos) + pendingRunLength(x, diff, n, run).size
    else pos < res && res <= out.size && prefix(out, res) == prefix(old(out), pos) ++ pendingRunLength(x, diff, n, run)))

  /** Writes from position pos the run-length encoding (blue book 5.2.3) of x read from its last bit to its first,
    * which is the order in which the encoder applies it to X_t and to the mask changes (5.3.2). Returns the
    * position after it, or Errors.ErrCapacity if it does not fit in out, which may then have been written anywhere
    * from pos on. x is left unchanged.
    * The Eva driver also exercises this function directly. */
  @cCode.`export`
  @opaque @inlineOnce
  def writeRunLengthReversed(x: BitArray, out: BitArray, pos: Int): Int = {
    StaticChecks.require(x.valid && out.valid)
    require(x.size <= Layout.MaxF && 0 <= pos && pos <= out.size)
    requireWitness(writeRunLengthReversed(Witnesses.bits(8), Witnesses.bits(16), 0))
    ghostExpr {
      lemmaPendingAll(x, false)
      unfold(scanned(x.toList, false))
    }
    writeRunLengthFrom(x, false, x.size, 0, out, pos)
  }.ensuring(res => x.valid && x.toList == old(x).toList && out.valid && out.size == old(out).size && (
    if res == Errors.ErrCapacity then BigInt(out.size) < BigInt(pos) + runLengthEncode(x.toList.reverse).size
    else pos < res && res <= out.size && prefix(out, res) == prefix(old(out), pos) ++ runLengthEncode(x.toList.reverse)))

  /** Writes the run-length encoding of < x XOR (x << 1) >, computing the differences during the scan
    * (blue book 5.3.3.2). */
  @opaque @inlineOnce
  def writeDifferencesReversed(x: BitArray, out: BitArray, pos: Int): Int = {
    StaticChecks.require(x.valid && out.valid)
    require(x.size <= Layout.MaxF && 0 <= pos && pos <= out.size)
    requireWitness(writeDifferencesReversed(Witnesses.bits(8), Witnesses.bits(16), 0))
    ghostExpr {
      lemmaPendingAll(x, true)
      unfold(scanned(x.toList, true))
    }
    writeRunLengthFrom(x, true, x.size, 0, out, pos)
  }.ensuring(res => written(old(out), out, pos, res, runLengthEncode(xor(x.toList, leftShift(x.toList)).reverse)))
}
