package pocket

import stainless.lang.{ghost => ghostExpr, *}
import stainless.annotation.*
import stainless.collection.*
import stainless.math.Unsigned.*
import stainless.lang.StaticChecks
import stainless.lang.StaticChecks.{Ensuring, WhileDecorations}
import scala.annotation.tailrec
import datastructure.arrays.BitArray
import pocket.specification.*

/**
  * Imperative implementation of the POCKET+ core (CCSDS 124.0-B-1), in the GenC-compatible
  * imperative subset of Stainless. This file sets the state layout and the entry points of the
  * C API, and implements them: the mask update (blue book 4), the basic encoding functions (5.2) and
  * their inverses, the encoding step (5.3) and the decoding step (green book 3.3.3).
  *
  * The refinement to the specification ([[pocket.specification]]) is carried out for the writers of
  * the basic encoding functions only (`writeBit` to `writeRunLengthReversed`). The rest is written
  * but not proven yet: the steps, the functions they are made of and the readers state the ranges of
  * their arguments and no more, and nothing is proven about them, not even that these ranges hold
  * where they are called.
  *
  * Conventions:
  *  - Bit vectors and bit streams are [[datastructure.arrays.BitArray]]s: bits packed MSB first into
  *    unsigned 32-bit words (`uint32_t` in the generated C), with the list of booleans they stand for as
  *    ghost state, which is what relates them to the vectors of the functional specification. A vector
  *    of F bits takes `Layout.wordsPerVector(F)` words; the unused low bits of the last word are not
  *    part of the vector and are never read. The C API still takes vectors as bytes
  *    (`Layout.bytesPerVector(F)` of them), which the shim packs into words.
  *  - All the vectors are stored with the same alignment (green book 5.3.1.1): bit i of a vector is
  *    bit i of its array, whatever the vector. The blue book defines X_t as a reversed vector; it is
  *    stored as < X_t >, so that its bit i tells whether position i of the mask changed, and the
  *    functions that the blue book applies to X_t read it from its last bit to its first.
  *  - A precondition written with `require` is also emitted by GenC as an `assert` in the C, for the
  *    exported functions only: nothing checks those of the other functions when the C runs. One that
  *    mentions ghost state, such as the validity of a `BitArray`, is written with
  *    `StaticChecks.require` and only exists for the prover; so do the class invariants. `ensuring`
  *    and the loop `invariant` are extension methods, which cannot be qualified at the call: theirs
  *    are the `StaticChecks` ones throughout, through the import of its two implicit classes.
  *  - This file is tested as generated C, through the C API, while the functional specification keeps
  *    its JVM tests.
  *  - Every buffer is allocated by the caller, inside the state or passed to the call. Nothing is
  *    allocated here (R-PERF-04) and no call writes outside the state and its output buffer (R-PERF-07).
  *  - Steps return an `Int`: a non-negative number of bits, or a negative error code from [[Errors]].
  *    Init calls cannot fail and return nothing.
  *  - Only integer and bitwise operations are used; in particular no division (R-PERF-03).
  *  - The loops are tail-recursive functions, which GenC compiles to jumps: there is no recursion in
  *    the generated C (R-PERF-05).
  *  - A step works in the scratch vectors of the state and commits its result at the end, once it
  *    cannot fail anymore: a step that returns an error leaves the rest of the state as it was
  *    (R-PERF-07).
  *  - The vectors are read and written a bit at a time, through `apply` and `update` of `BitArray`.
  *    Working a word at a time (green book 5.3.1.1) is left for when `BitArray` has the operations.
  */
object PocketImperative {

  object Layout {
    val MaxF: Int = 65535
    /** Maximum robustness level R_t (blue book 3.3.2). */
    val MaxR: Int = 7
    /** Full change vectors kept for X_t: D_{t-1} .. D_{t-7} (green book table 5-1). */
    val HistoryVectors: Int = 7
    /** The zero flags of the HistoryVectors slots, all set. */
    val AllSlotsZero: UByte = 127.toUByte
    /** The definitions only read min(t, 16), so t saturates there. */
    val TSaturation: Int = 16
    /** The count of all-zero change vectors older than the stored ones saturates at 8: with the
      * HistoryVectors stored ones, that is the 15 vectors that V_t can cover (blue book 5.3.2.2). */
    val ZeroRunSaturation: Int = 8
    /** The decoder's loss counters saturate at 16 (green book 3.3.4.2). */
    val LossSaturation: Int = 16

    /** Bytes needed to pack a vector of f bits, the size of a vector in the C API. */
    @cCode.`export`
    def bytesPerVector(f: Int): Int = {
      require(1 <= f && f <= MaxF)
      (f + 7) >>> 3
    }.ensuring(res => 1 <= res && res <= 8192)

    /** 32-bit words needed to pack a vector of f bits in a BitArray. */
    @cCode.`export`
    def wordsPerVector(f: Int): Int = {
      require(1 <= f && f <= MaxF)
      (f + BitArray.BitMask) >>> BitArray.WordShift
    }.ensuring(res => 1 <= res && res <= 2048)

    /** Bits of one slot of the change history: a vector of f bits padded to whole words, so that every
      * slot starts on a word boundary. Slot k starts at bit `k * bitsPerSlot(f)`. */
    def bitsPerSlot(f: Int): Int = {
      require(1 <= f && f <= MaxF)
      wordsPerVector(f) << BitArray.WordShift
    }.ensuring(res => f <= res && res <= 65536)

    /** Worst-case output vector length in bits, 9.5 * F + 44 (green book table 5-1). */
    @cCode.`export`
    def maxOutputBits(f: Int): Int = {
      require(1 <= f && f <= MaxF)
      ((19 * f + 1) >>> 1) + 44
    }.ensuring(res => 44 < res && res <= 622627)
  }

  object Errors {
    val ErrCapacity: Int = -1  // output buffer too small for this vector
    val ErrMalformed: Int = -2 // packet fails a validity check (green book 3.3.6)
    val ErrArgument: Int = -3  // an argument is out of range or inconsistent with the state
  }

  /** Copies the bits of `src` from bit i on into `dst`, of the same size. */
  @tailrec
  def copyBitsFrom(src: BitArray, dst: BitArray, i: Int): Unit = {
    StaticChecks.require(src.valid && dst.valid && src.size == dst.size)
    require(0 <= i && i <= dst.size)
    decreases(dst.size - i)
    requireWitness(copyBitsFrom(Witnesses.bits(8), Witnesses.bits(8), 0))
    if (i < dst.size) {
      dst(i) = src(i)
      copyBitsFrom(src, dst, i + 1)
    }
  }.ensuring(_ => dst.valid && dst.size == old(dst).size)

  /** Copies `src` into `dst`, of the same size. */
  def copyBits(src: BitArray, dst: BitArray): Unit = {
    StaticChecks.require(src.valid && dst.valid && src.size == dst.size)
    requireWitness(copyBits(Witnesses.bits(8), Witnesses.bits(8)))
    copyBitsFrom(src, dst, 0)
  }.ensuring(_ => dst.valid && dst.size == old(dst).size)

  /** Copies into `dst`, from its bit i on, the bits of `src` that start at bit `offset`: bit i of dst becomes bit
    * offset + i of src. Not proven yet. */
  @tailrec
  def copyBitsAtFrom(src: BitArray, offset: Int, dst: BitArray, i: Int): Unit = {
    StaticChecks.require(src.valid && dst.valid)
    require(0 <= i && i <= dst.size && 0 <= offset && offset <= src.size - dst.size)
    decreases(dst.size - i)
    if (i < dst.size) {
      dst(i) = src(offset + i)
      copyBitsAtFrom(src, offset, dst, i + 1)
    }
  }.ensuring(_ => dst.valid && dst.size == old(dst).size)

  /** ORs into `dst`, from its bit i on, the bits of `src` that start at bit `offset`: bit i of dst is set if bit
    * offset + i of src is. Not proven yet. */
  @tailrec
  def orBitsAtFrom(src: BitArray, offset: Int, dst: BitArray, i: Int): Unit = {
    StaticChecks.require(src.valid && dst.valid)
    require(0 <= i && i <= dst.size && 0 <= offset && offset <= src.size - dst.size)
    decreases(dst.size - i)
    if (i < dst.size) {
      if (src(offset + i)) dst(i) = true
      orBitsAtFrom(src, offset, dst, i + 1)
    }
  }.ensuring(_ => dst.valid && dst.size == old(dst).size)

  /** The basic encoding functions (blue book 5.2), written into a bit array. Each function writes from a position of
    * the output and is specified by the bits it appends to those before that position, so that the calls compose
    * by concatenation, like the lists of the functional specification. */
  object BasicEncodingMut {
    import RunLengthEncDec.*
    import PocketExecSpecLemmas.*

    /** The first n bits of a, as a list. It is opaque: the functions below are specified by equations between
      * prefixes, and only `writeBit` needs to know what a prefix is made of. */
    @ghost @pure @opaque
    def prefix(a: BitArray, n: Int): List[Boolean] = {
      require(a.valid && 0 <= n && n <= a.size)
      datastructure.Utils.compareIntPreservedByToBigInt(n, a.size)
      datastructure.Utils.compareIntPreservedByToBigInt(n, 0)
      a.toList.take(BigInt(n))
    }.ensuring(res => res.size == BigInt(n))

    /** Writes bit b at position pos. */
    def writeBit(out: BitArray, pos: Int, b: Boolean): Unit = {
      StaticChecks.require(out.valid)
      require(0 <= pos && pos < out.size)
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

    /** Writes COUNT(a) (blue book 5.2.2) from position pos. Returns the position after it, or Errors.ErrCapacity if
      * it does not fit in out, which may then have been written anywhere from pos on. */
    def writeCount(out: BitArray, pos: Int, a: Int): Int = {
      StaticChecks.require(out.valid)
      require(1 <= a && a <= Layout.MaxF && 0 <= pos && pos <= out.size)
      val room = out.size - pos
      @ghost val before = prefix(out, pos)
      if (a == 1) {
        if (room < 1) Errors.ErrCapacity
        else {
          ghostExpr(lemmaCountEncodeOne(a))
          writeBit(out, pos, false)
          pos + 1
        }
      } else if (a <= 33) {
        if (room < 8) Errors.ErrCapacity
        else {
          ghostExpr({
            lemmaCountEncodeSmall(a)
            ListSpecs.appendAssoc(before, encodeNBits(BigInt(6), BigInt(3), pow2(BigInt(3))), encodeNBits(BigInt(a - 2), BigInt(5), pow2(BigInt(5))))
          })
          writeBits(out, pos, 6, 3)
          writeBits(out, pos + 3, a - 2, 5)
          pos + 8
        }
      } else {
        val e = countWidth(a)
        if (room < 3 + e) Errors.ErrCapacity
        else {
          ghostExpr({
            lemmaCountEncodeLarge(a)
            ListSpecs.appendAssoc(before, encodeNBits(BigInt(7), BigInt(3), pow2(BigInt(3))), encodeNBits(BigInt(a - 2), BigInt(e), pow2(BigInt(e))))
          })
          writeBits(out, pos, 7, 3)
          writeBits(out, pos + 3, a - 2, e)
          pos + 3 + e
        }
      }
    }.ensuring(res => out.valid && out.size == old(out).size && (res == Errors.ErrCapacity || (
      pos < res && res <= out.size && prefix(out, res) == prefix(old(out), pos) ++ countEncode(BigInt(a)))))

    /** The sizes met while scanning a vector of at most MaxF bits, as the specification states them. */
    @ghost @opaque @inlineOnce
    def lemmaScanBounds(n: Int, run: Int, size: Int): Unit = {
      require(0 <= n && n <= size && size <= Layout.MaxF && 0 <= run && run <= size - n)
    }.ensuring(_ => BigInt(0) <= BigInt(run) && BigInt(0) <= BigInt(n) && BigInt(run) + BigInt(n) <= MAX_F)

    /** What is left to write of a run-length encoding when the bits n - 1 down to 0 of x are still to be scanned
      * and the last `run` bits scanned were zeros: the encoding of these zeros followed by those bits, in scanning
      * order. The scan is specified by how this list shrinks. */
    @ghost @pure @opaque
    def pendingRunLength(x: BitArray, n: Int, run: Int): List[Boolean] = {
      require(x.valid && 0 <= n && n <= x.size && x.size <= Layout.MaxF && 0 <= run && run <= x.size - n)
      lemmaScanBounds(n, run, x.size)
      runLengthEncode(List.fill(BigInt(run))(ZERO) ++ prefix(x, n).reverse)
    }

    /** The first i + 1 bits in reverse order are bit i followed by the first i bits in reverse order. */
    @ghost @opaque @inlineOnce
    def lemmaPrefixReverseCons(x: BitArray, i: Int): Unit = {
      require(x.valid && 0 <= i && i < x.size)
      val size = x.size
      assert(BigInt(size) == x.toList.size)
      datastructure.Utils.compareIntPreservedByToBigInt(i, size)
      datastructure.Utils.additionIntPreservedByToBigInt(i, 1)
      ListLemmas.lemmaTakeReverseCons(x.toList, BigInt(i))
      unfold(prefix(x, i))
      unfold(prefix(x, i + 1))
    }.ensuring(_ => prefix(x, i + 1).reverse == Cons(x(i), prefix(x, i).reverse))

    /** Scanning a zero adds it to the run. */
    @ghost @opaque @inlineOnce
    def lemmaPendingZero(x: BitArray, n: Int, run: Int): Unit = {
      require(x.valid && 1 <= n && n <= x.size && x.size <= Layout.MaxF && 0 <= run && run <= x.size - n)
      require(!x(n - 1))
      lemmaPrefixReverseCons(x, n - 1)
      datastructure.Utils.additionIntPreservedByToBigInt(run, 1)
      lemmaZerosThenZero(BigInt(run), prefix(x, n - 1).reverse)
      unfold(pendingRunLength(x, n, run))
      unfold(pendingRunLength(x, n - 1, run + 1))
    }.ensuring(_ => pendingRunLength(x, n, run) == pendingRunLength(x, n - 1, run + 1))

    /** Scanning a one ends the run: COUNT(run + 1) is due, then what follows with an empty run. */
    @ghost @opaque @inlineOnce
    def lemmaPendingOne(x: BitArray, n: Int, run: Int): Unit = {
      require(x.valid && 1 <= n && n <= x.size && x.size <= Layout.MaxF && 0 <= run && run <= x.size - n)
      require(x(n - 1))
      lemmaScanBounds(n, run, x.size)
      lemmaPrefixReverseCons(x, n - 1)
      datastructure.Utils.additionIntPreservedByToBigInt(run, 1)
      datastructure.Utils.subtractionIntPreservedByToBigInt(n, 1)
      val rest = prefix(x, n - 1).reverse
      lemmaRunLengthEncodeZerosThenOne(BigInt(run), rest)
      unfold(pendingRunLength(x, n, run))
      unfold(pendingRunLength(x, n - 1, 0))
    }.ensuring(_ => pendingRunLength(x, n, run) == countEncode(BigInt(run + 1)) ++ pendingRunLength(x, n - 1, 0))

    /** When no bit is left, the run of trailing zeros is encoded as the terminator 10, stated as the two bits that
      * are written one after the other. */
    @ghost @opaque @inlineOnce
    def lemmaPendingEnd(x: BitArray, run: Int): Unit = {
      require(x.valid && x.size <= Layout.MaxF && 0 <= run && run <= x.size)
      assert(prefix(x, 0).reverse == Nil[Boolean]())
      unfold(pendingRunLength(x, 0, run))
    }.ensuring(_ => pendingRunLength(x, 0, run) == List(ONE) ++ List(ZERO))

    /** Before the scan, everything is pending: the encoding of x read from its last bit to its first. */
    @ghost @opaque @inlineOnce
    def lemmaPendingAll(x: BitArray): Unit = {
      require(x.valid && x.size <= Layout.MaxF)
      val size = x.size
      ListSpecs.appendTakeDrop(x.toList, Nil[Boolean](), BigInt(size))
      ListSpecs.rightUnitAppend(x.toList)
      unfold(prefix(x, size))
      assert(prefix(x, size) == x.toList)
      unfold(pendingRunLength(x, size, 0))
    }.ensuring(_ => pendingRunLength(x, x.size, 0) == runLengthEncode(x.toList.reverse))

    /** Scans the bits n - 1 down to 0 of x, after a run of `run` zeros, and writes from position pos what is left of
      * the run-length encoding: COUNT(run + 1) at each one, and the terminator at the end. */
    @tailrec
    def writeRunLengthFrom(x: BitArray, n: Int, run: Int, out: BitArray, pos: Int): Int = {
      StaticChecks.require(x.valid && out.valid)
      require(0 <= n && n <= x.size && x.size <= Layout.MaxF && 0 <= run && run <= x.size - n && 0 <= pos && pos <= out.size)
      decreases(n)
      @ghost val before = prefix(out, pos)
      if (n == 0) {
        if (out.size - pos < 2) Errors.ErrCapacity
        else {
          ghostExpr({
            lemmaPendingEnd(x, run)
            ListSpecs.appendAssoc(before, List(true), List(false))
          })
          writeBit(out, pos, true)
          writeBit(out, pos + 1, false)
          pos + 2
        }
      } else if (x(n - 1)) {
        ghostExpr({
          lemmaPendingOne(x, n, run)
          ListSpecs.appendAssoc(before, countEncode(BigInt(run + 1)), pendingRunLength(x, n - 1, 0))
        })
        val next = writeCount(out, pos, run + 1)
        if (next < 0) next
        else writeRunLengthFrom(x, n - 1, 0, out, next)
      } else {
        ghostExpr(lemmaPendingZero(x, n, run))
        writeRunLengthFrom(x, n - 1, run + 1, out, pos)
      }
    }.ensuring(res => x.valid && x.toList == old(x).toList && out.valid && out.size == old(out).size && (res == Errors.ErrCapacity || (
      pos < res && res <= out.size && prefix(out, res) == prefix(old(out), pos) ++ pendingRunLength(x, n, run))))

    /** Writes from position pos the run-length encoding (blue book 5.2.3) of x read from its last bit to its first,
      * which is the order in which the encoder applies it to X_t and to the mask changes (5.3.2). Returns the
      * position after it, or Errors.ErrCapacity if it does not fit in out, which may then have been written anywhere
      * from pos on. x is left unchanged. */
    def writeRunLengthReversed(x: BitArray, out: BitArray, pos: Int): Int = {
      StaticChecks.require(x.valid && out.valid)
      require(x.size <= Layout.MaxF && 0 <= pos && pos <= out.size)
      requireWitness(writeRunLengthReversed(Witnesses.bits(8), Witnesses.bits(16), 0))
      ghostExpr(lemmaPendingAll(x))
      writeRunLengthFrom(x, x.size, 0, out, pos)
    }.ensuring(res => x.valid && x.toList == old(x).toList && out.valid && out.size == old(out).size && (res == Errors.ErrCapacity || (
      pos < res && res <= out.size && prefix(out, res) == prefix(old(out), pos) ++ runLengthEncode(x.toList.reverse))))

    // ------------------------------------------------------------------------------------------------------------
    // The functions from here to the end of this object are not proven yet.
    //
    // They take a cursor instead of a position: the position of the next bit to write in out, or the error code
    // that an earlier write returned, which they return in turn without writing. A sequence of writes is thus
    // checked once, at its end.
    // ------------------------------------------------------------------------------------------------------------

    /** Writes bit b at the cursor. Returns the cursor after it, or Errors.ErrCapacity if out is full. */
    def appendBit(out: BitArray, cursor: Int, b: Boolean): Int = {
      StaticChecks.require(out.valid)
      require(cursor <= out.size)
      if (cursor < 0) cursor
      else if (cursor >= out.size) Errors.ErrCapacity
      else {
        writeBit(out, cursor, b)
        cursor + 1
      }
    }.ensuring(res => out.valid && out.size == old(out).size && res <= out.size)

    /** Writes the n low bits of value at the cursor, most significant first: BITn(value) (blue book 1.6.1). Returns the
      * cursor after them, or Errors.ErrCapacity if they do not fit in out. */
    def appendBits(out: BitArray, cursor: Int, value: Int, n: Int): Int = {
      StaticChecks.require(out.valid)
      require(1 <= n && n <= 30 && cursor <= out.size && 0 <= value && value < (1 << n))
      if (cursor < 0) cursor
      else if (out.size - cursor < n) Errors.ErrCapacity
      else {
        writeBits(out, cursor, value, n)
        cursor + n
      }
    }.ensuring(res => out.valid && out.size == old(out).size && res <= out.size)

    /** Writes COUNT(a) (blue book 5.2.2) at the cursor. Returns the cursor after it, or Errors.ErrCapacity if it does
      * not fit in out. */
    def appendCount(out: BitArray, cursor: Int, a: Int): Int = {
      StaticChecks.require(out.valid)
      require(1 <= a && a <= Layout.MaxF && cursor <= out.size)
      if (cursor < 0) cursor else writeCount(out, cursor, a)
    }.ensuring(res => out.valid && out.size == old(out).size && res <= out.size)

    /** Writes at the cursor the bits of a from bit i on, in order. The caller has checked that they fit in out. */
    @tailrec
    def appendVectorFrom(a: BitArray, i: Int, out: BitArray, cursor: Int): Int = {
      StaticChecks.require(a.valid && out.valid)
      require(0 <= i && i <= a.size && 0 <= cursor && cursor <= out.size - (a.size - i))
      decreases(a.size - i)
      if (i < a.size) {
        writeBit(out, cursor, a(i))
        appendVectorFrom(a, i + 1, out, cursor + 1)
      } else cursor
    }.ensuring(res => out.valid && out.size == old(out).size && res <= out.size)

    /** Writes the vector a at the cursor, from its first bit to its last. Returns the cursor after it, or
      * Errors.ErrCapacity if it does not fit in out. */
    def appendVector(a: BitArray, out: BitArray, cursor: Int): Int = {
      StaticChecks.require(a.valid && out.valid)
      require(cursor <= out.size)
      if (cursor < 0) cursor
      else if (out.size - cursor < a.size) Errors.ErrCapacity
      else appendVectorFrom(a, 0, out, cursor)
    }.ensuring(res => out.valid && out.size == old(out).size && res <= out.size)

    /** Writes at the cursor the bits of a at the positions where sel is one, from position i on, in increasing order
      * of position, each one inverted if `invert`. This is the bit extraction (blue book 5.2.4) of two reversed
      * vectors, BE(< a >, < sel >), or BE(< ~a >, < sel >) with `invert`: BE lists the selected bits from the last
      * position of its arguments to their first, which are the first position of a and sel to their last. Returns
      * the cursor after them, or Errors.ErrCapacity if they do not fit in out. */
    @tailrec
    def appendSelectedForwardFrom(a: BitArray, sel: BitArray, invert: Boolean, i: Int, out: BitArray, cursor: Int): Int = {
      StaticChecks.require(a.valid && sel.valid && out.valid)
      require(a.size == sel.size && 0 <= i && i <= a.size && cursor <= out.size)
      decreases(a.size - i)
      if (cursor < 0 || i >= a.size) cursor
      else if (sel(i)) appendSelectedForwardFrom(a, sel, invert, i + 1, out, appendBit(out, cursor, a(i) != invert))
      else appendSelectedForwardFrom(a, sel, invert, i + 1, out, cursor)
    }.ensuring(res => out.valid && out.size == old(out).size && res <= out.size)

    /** Writes at the cursor the bits of a at the positions where sel is one, or where `also` is one too if `wide`,
      * from position n - 1 down to 0, in decreasing order of position: the bit extraction BE(a, sel), or
      * BE(a, sel OR also) if `wide` (blue book 5.2.4). Returns the cursor after them, or Errors.ErrCapacity if they
      * do not fit in out. */
    @tailrec
    def appendSelectedReversedFrom(a: BitArray, sel: BitArray, also: BitArray, wide: Boolean, n: Int, out: BitArray, cursor: Int): Int = {
      StaticChecks.require(a.valid && sel.valid && also.valid && out.valid)
      require(a.size == sel.size && a.size == also.size && 0 <= n && n <= a.size && cursor <= out.size)
      decreases(n)
      if (cursor < 0 || n == 0) cursor
      else if (sel(n - 1) || (wide && also(n - 1))) appendSelectedReversedFrom(a, sel, also, wide, n - 1, out, appendBit(out, cursor, a(n - 1)))
      else appendSelectedReversedFrom(a, sel, also, wide, n - 1, out, cursor)
    }.ensuring(res => out.valid && out.size == old(out).size && res <= out.size)

    /** Scans the bits n - 1 down to 0 of m XOR (m << 1), after a run of `run` zeros, and writes from position pos
      * what is left of its run-length encoding, as writeRunLengthFrom does for a stored vector. m << 1 is the left
      * shift of m (blue book 1.6.1, eq. 1): its bit i is bit i + 1 of m, and its last bit is zero. `next` is bit n of
      * m, or zero when n is the size of m, so that the bit scanned is m(n - 1) != next. m is left unchanged. */
    @tailrec
    def writeShiftXorRunLengthFrom(m: BitArray, n: Int, next: Boolean, run: Int, out: BitArray, pos: Int): Int = {
      StaticChecks.require(m.valid && out.valid)
      require(0 <= n && n <= m.size && m.size <= Layout.MaxF && 0 <= run && run <= m.size - n && 0 <= pos && pos <= out.size)
      decreases(n)
      if (n == 0) {
        if (out.size - pos < 2) Errors.ErrCapacity
        else {
          writeBit(out, pos, true)
          writeBit(out, pos + 1, false)
          pos + 2
        }
      } else {
        val bit = m(n - 1)
        if (bit != next) {
          val after = writeCount(out, pos, run + 1)
          if (after < 0) after
          else writeShiftXorRunLengthFrom(m, n - 1, bit, 0, out, after)
        } else {
          writeShiftXorRunLengthFrom(m, n - 1, bit, run + 1, out, pos)
        }
      }
    }.ensuring(res => out.valid && out.size == old(out).size && res <= out.size)

    /** Writes at the cursor RLE(< m XOR (m << 1) >), the encoding of the mask in q_t (blue book 5.3.3.2, eq. 21).
      * Returns the cursor after it, or Errors.ErrCapacity if it does not fit in out. m is left unchanged. */
    def appendShiftXorRunLengthReversed(m: BitArray, out: BitArray, cursor: Int): Int = {
      StaticChecks.require(m.valid && out.valid)
      require(m.size <= Layout.MaxF && cursor <= out.size)
      if (cursor < 0) cursor else writeShiftXorRunLengthFrom(m, m.size, false, 0, out, cursor)
    }.ensuring(res => out.valid && out.size == old(out).size && res <= out.size)
  }

  /** The inverses of the basic encoding functions (blue book 5.2), read from a bit array. Each function reads a
    * field at a position of a packet, of which the bits past its size were not received. None is proven yet: they
    * are meant to refine the decoding functions of [[RunLengthEncDec]], which they name. */
  object BasicDecodingMut {
    /** The most zeros that the binary representation of A - 2 starts with in COUNT(A), for A >= 34: 10 for 26 bits
      * (blue book 5.2.2). */
    val MaxCountZeros: Int = 10

    /** The n bits from position pos as an unsigned integer, most significant first, after the bits already read
      * into acc (decodeNBits of the specification). */
    @tailrec
    def readBitsFrom(packet: BitArray, pos: Int, n: Int, acc: Int): Int = {
      StaticChecks.require(packet.valid)
      require(0 <= n && n <= 30 && 0 <= pos && pos <= packet.size - n && 0 <= acc && acc < (1 << (30 - n)))
      decreases(n)
      if (n == 0) acc
      else readBitsFrom(packet, pos + 1, n - 1, (acc << 1) | (if (packet(pos)) 1 else 0))
    }.ensuring(res => 0 <= res)

    /** The n bits from position pos as an unsigned integer, most significant first: the inverse of BITn. */
    def readBits(packet: BitArray, pos: Int, n: Int): Int = {
      StaticChecks.require(packet.valid)
      require(0 <= n && n <= 30 && 0 <= pos && pos <= packet.size - n)
      readBitsFrom(packet, pos, n, 0)
    }.ensuring(res => 0 <= res)

    /** The number of zeros from position pos on, added to count: it stops at the first one, at the end of the packet,
      * or when the count reaches max. */
    @tailrec
    def leadingZerosFrom(packet: BitArray, pos: Int, count: Int, max: Int): Int = {
      StaticChecks.require(packet.valid)
      require(0 <= pos && pos <= packet.size && 0 <= count && count <= max)
      decreases(max - count)
      if (count < max && pos < packet.size && !packet(pos)) leadingZerosFrom(packet, pos + 1, count + 1, max)
      else count
    }.ensuring(res => count <= res && res <= max)

    /** The length in bits of the COUNT field (blue book 5.2.2) at position pos, or Errors.ErrMalformed if the bits
      * from pos on do not start with a whole one: countDecodeSize of the specification, with the check that the
      * field is not cut short by the end of the packet. The length tells the three cases of the field apart: 1 for
      * '0', 8 for '110' and 5 bits, and more for '111' and the E bits of A - 2. */
    def countFieldSize(packet: BitArray, pos: Int): Int = {
      StaticChecks.require(packet.valid)
      require(0 <= pos && pos <= packet.size)
      val room = packet.size - pos
      if (room < 1) Errors.ErrMalformed
      else if (!packet(pos)) 1
      else if (room < 3 || !packet(pos + 1)) Errors.ErrMalformed
      else if (!packet(pos + 2)) {
        if (room < 8) Errors.ErrMalformed else 8
      } else {
        // E = 2 * floor(log2(A - 2) + 1) - 6 is twice the bits of A - 2, less 6: written on E bits, A - 2 starts with
        // z = E / 2 - 3 zeros, so E = 6 + 2 * z (note of blue book 5.2.2). More than MaxCountZeros zeros is no COUNT.
        val zeros = leadingZerosFrom(packet, pos + 3, 0, MaxCountZeros + 1)
        if (zeros > MaxCountZeros) Errors.ErrMalformed
        else {
          val size = 3 + 6 + 2 * zeros
          if (room < size) Errors.ErrMalformed else size
        }
      }
    }.ensuring(res => res == Errors.ErrMalformed || (1 <= res && res <= packet.size - pos && res <= 29))

    /** The integer A of the COUNT field at position pos, given the length of the field, from countFieldSize
      * (countDecode of the specification). It is at least 1, and it can be 65536 or 65537, which no vector length
      * is: the callers compare it with the length they expect. */
    def countFieldValue(packet: BitArray, pos: Int, size: Int): Int = {
      StaticChecks.require(packet.valid)
      require(0 <= pos && (size == 1 || (8 <= size && size <= 29)) && size <= packet.size - pos)
      if (size == 1) 1
      else readBits(packet, pos + 3, size - 3) + 2
    }.ensuring(res => 1 <= res)

    /** Reads at position pos what is left of the run-length encoding (blue book 5.2.3) of a reversed vector, of
      * which the bits n - 1 down to 0 are still to come, and sets the ones of the vector in x, which is zero from
      * bit n - 1 down. The counts run from the last bit of the vector to its first, since the encoder applies RLE
      * to reversed vectors: after a count C, the one is at bit n - C. Returns the position after the terminator
      * '10', or Errors.ErrMalformed if a COUNT is invalid or cut short, if the runs are longer than the vector, or
      * if the terminator is missing: runLengthEncodingSize and runLengthDecode of the specification, in one pass. */
    @tailrec
    def readRunLengthFrom(packet: BitArray, pos: Int, x: BitArray, n: Int): Int = {
      StaticChecks.require(packet.valid && x.valid)
      require(0 <= pos && pos <= packet.size && 0 <= n && n <= x.size && x.size <= Layout.MaxF)
      decreases(packet.size - pos)
      if (packet.size - pos >= 2 && packet(pos) && !packet(pos + 1)) pos + 2
      else {
        val size = countFieldSize(packet, pos)
        if (size < 0) Errors.ErrMalformed
        else {
          val count = countFieldValue(packet, pos, size)
          if (count > n) Errors.ErrMalformed
          else {
            x(n - count) = true
            readRunLengthFrom(packet, pos + size, x, n - count)
          }
        }
      }
    }.ensuring(res => x.valid && x.size == old(x).size && (res == Errors.ErrMalformed || (pos < res && res <= packet.size)))

    /** Reads at position pos the run-length encoding of a vector of the size of x, reversed, and writes the vector
      * into x: x becomes a when the field is RLE(< a >). Returns the position after the field, or
      * Errors.ErrMalformed, in which case x holds no meaningful value. */
    def readRunLengthReversed(packet: BitArray, pos: Int, x: BitArray): Int = {
      StaticChecks.require(packet.valid && x.valid)
      require(0 <= pos && pos <= packet.size && x.size <= Layout.MaxF)
      x.clear()
      readRunLengthFrom(packet, pos, x, x.size)
    }.ensuring(res => x.valid && x.size == old(x).size && (res == Errors.ErrMalformed || (pos < res && res <= packet.size)))
  }

  @ghost
  def encoderInvariant(f: Int, t: Int, lastInput: BitArray, mask: BitArray, build: BitArray, changeHistory: BitArray, changeHistoryZero: UByte, historyHead: Int, zeroRunBeyond: Int, newMaskHistory: UShort, xt: BitArray, nextMask: BitArray): Boolean = {
    1 <= f && f <= Layout.MaxF &&
    0 <= t && t <= Layout.TSaturation &&
    lastInput.valid && lastInput.size == f &&
    mask.valid && mask.size == f &&
    build.valid && build.size == f &&
    changeHistory.valid && changeHistory.size == Layout.HistoryVectors * Layout.bitsPerSlot(f) &&
    changeHistoryZero <= Layout.AllSlotsZero &&
    0 <= historyHead && historyHead < Layout.HistoryVectors &&
    0 <= zeroRunBeyond && zeroRunBeyond <= Layout.ZeroRunSaturation &&
    xt.valid && xt.size == f &&
    nextMask.valid && nextMask.size == f
  }

  /** Encoder state of one stream, laid out after green book table 5-1, with a scratch vector for M_t where the table
    * has one for y_t, so that a step can fail without changing the state; sized by the caller for a fixed f.
    * R_t is not stored: it is an input of every step, as in the functional specification. */
  case class EncoderState(
      f: Int,
      var t: Int,                        // saturating at Layout.TSaturation
      lastInput: BitArray,               // I_{t-1}
      mask: BitArray,                    // M_{t-1}
      build: BitArray,                   // B_{t-1}
      changeHistory: BitArray,           // D_{t-1} .. D_{t-7}: ring buffer of HistoryVectors slots of Layout.bitsPerSlot(f) bits, newest at historyHead
      var changeHistoryZero: UByte,      // bit k is set when the vector stored in slot k is all zero (Z_t of green book 5.3.1.2); bit 7 stays clear
      var historyHead: Int,
      var zeroRunBeyond: Int,            // consecutive all-zero D older than the stored ones, saturating at Layout.ZeroRunSaturation
      var newMaskHistory: UShort,        // p_{t-1} .. p_{t-16}, newest in bit 0; the definitions read at most the 15 newest
      xt: BitArray,                      // scratch: < X_t >, bit i set when position i of the mask changed in the last R_t + 1 steps
      nextMask: BitArray                 // scratch: M_t, copied into mask once o_t is written
  ) {
    StaticChecks.require(encoderInvariant(f, t, lastInput, mask, build, changeHistory, changeHistoryZero, historyHead, zeroRunBeyond, newMaskHistory, xt, nextMask))

    @ghost
    @inlineOnce
    def lemmaInvariant(): Unit = {}.ensuring(_ => encoderInvariant(f, t, lastInput, mask, build, changeHistory, changeHistoryZero, historyHead, zeroRunBeyond, newMaskHistory, xt, nextMask))
  }

  @ghost
  def decoderInvariant(f: Int, t: Int, lastInput: BitArray, mask: BitArray, unknownMasks: Int, unknownInputs: Int, xt: BitArray, nextMask: BitArray): Boolean = {
    1 <= f && f <= Layout.MaxF &&
    0 <= t && t <= Layout.TSaturation &&
    lastInput.valid && lastInput.size == f &&
    mask.valid && mask.size == f &&
    0 <= unknownMasks && unknownMasks <= Layout.LossSaturation &&
    0 <= unknownInputs && unknownInputs <= Layout.LossSaturation &&
    xt.valid && xt.size == f &&
    nextMask.valid && nextMask.size == f
  }

  /** Decoder state of one stream (green book 3.3.2). F is fixed at creation, see docs/questions.md. */
  case class DecoderState(
      f: Int,
      var t: Int,                        // saturating at Layout.TSaturation
      lastInput: BitArray,               // I_{t-1}
      mask: BitArray,                    // M_{t-1}
      var unknownMasks: Int,             // L^M_t, saturating at Layout.LossSaturation
      var unknownInputs: Int,            // L^I_t, saturating at Layout.LossSaturation
      xt: BitArray,                      // scratch: < X_t >, bit i set when position i of the mask changed
      nextMask: BitArray                 // scratch: M_t, from q_t or recovered from h_t, kept apart until the checks pass (green book 3.3.3.2)
  ) {
    StaticChecks.require(decoderInvariant(f, t, lastInput, mask, unknownMasks, unknownInputs, xt, nextMask))

    @ghost
    @inlineOnce
    def lemmaInvariant(): Unit = {}.ensuring(_ => decoderInvariant(f, t, lastInput, mask, unknownMasks, unknownInputs, xt, nextMask))
  }

  /** Concrete values for the witnesses, for vectors of 8 bits. Stainless checks that they satisfy the invariants of
    * the states and the preconditions of the functions that use them, which shows that these can be satisfied. Only
    * the witnesses call these functions, so none of them ends up in the C. They are not marked as ghost because
    * GenC rejects a witness that calls a ghost function (epfl-lara/stainless#2026). */
  object Witnesses {
    /** A zeroed bit array of `n` bits, in as few words as hold them. */
    def bits(n: Int): BitArray = {
      require(1 <= n && n <= 512)
      BitArray(Array.fill((n + BitArray.BitMask) >>> BitArray.WordShift)(0.toUInt), n)
    }.ensuring(res => res.valid && res.size == n)

    def encoderState(): EncoderState =
      EncoderState(8, 0, bits(8), bits(8), bits(8), bits(Layout.HistoryVectors * BitArray.WordBits), Layout.AllSlotsZero, 0, 0, 0.toUShort, bits(8), bits(8))

    def decoderState(): DecoderState =
      DecoderState(8, 0, bits(8), bits(8), 0, 0, bits(8), bits(8))
  }

  object EncoderMut {
    import BasicEncodingMut.*

    /** Starts a stream: resets `st` to time step 0 with initial mask M_0 (blue book 4.1). Calling it again
      * restarts the stream.
      *
      * @param st encoder state, sized by the caller for its f; every non-scratch field is overwritten
      * @param initialMask initial mask M_0, of `st.f` bits
      */
    @cCode.`export`
    def encoderInit(st: EncoderState, initialMask: BitArray): Unit = {
      StaticChecks.require(initialMask.valid)
      require(initialMask.size == st.f)
      requireWitness(encoderInit(Witnesses.encoderState(), Witnesses.bits(8)))
      ghostExpr(st.lemmaInvariant())
      st.t = 0
      st.lastInput.clear()
      copyBits(initialMask, st.mask)
      st.build.clear()
      st.changeHistory.clear()
      st.changeHistoryZero = Layout.AllSlotsZero
      st.historyHead = 0
      st.zeroRunBeyond = 0
      st.newMaskHistory = 0.toUShort
    }.ensuring(_ => st.t == 0)

    // ------------------------------------------------------------------------------------------------------------
    // The functions from here to the end of this object are not proven yet.
    // ------------------------------------------------------------------------------------------------------------

    /** The slot of the change history that holds the vector of the given age: D_{t-1} has age 0 and is in slot
      * `head`, and each older one is in the slot before, around the ring. */
    def historySlot(head: Int, age: Int): Int = {
      require(0 <= head && head < Layout.HistoryVectors && 0 <= age && age < Layout.HistoryVectors)
      if (age <= head) head - age else head + Layout.HistoryVectors - age
    }.ensuring(res => 0 <= res && res < Layout.HistoryVectors)

    /** Whether the vector in the given slot of the change history is all zero, from the flags of the slots. The flag
      * of a slot is the inverse of the Z_t of green book 5.3.1.2, which is zero when the vector is. */
    def slotIsZero(flags: UByte, slot: Int): Boolean = {
      require(0 <= slot && slot < Layout.HistoryVectors)
      ((flags.toInt >>> slot) & 1) != 0
    }

    /** M_t (blue book 4.2.2, eq. 7) into the scratch st.nextMask, from bit i on, for t > 0: the bits that differ
      * between I_t and I_{t-1}, with those of B_{t-1} if p_t is set and those of M_{t-1} otherwise. */
    @tailrec
    def maskUpdateFrom(st: EncoderState, input: BitArray, newMaskFlag: Boolean, i: Int): Unit = {
      StaticChecks.require(input.valid)
      require(input.size == st.f && 0 <= i && i <= st.f)
      decreases(st.f - i)
      if (i < st.f) {
        val kept = if (newMaskFlag) st.build(i) else st.mask(i)
        st.nextMask(i) = (input(i) != st.lastInput(i)) || kept
        maskUpdateFrom(st, input, newMaskFlag, i + 1)
      }
    }

    /** D_t = M_t XOR M_{t-1} (blue book 4.2.3, eq. 8) into the scratch st.xt, from bit i on, where M_t is in
      * st.nextMask. Returns whether D_t has a one from bit i on, or `nonZero`. At t = 0, st.nextMask is M_0 as
      * st.mask is, which gives D_0 = 0. */
    @tailrec
    def changeVectorFrom(st: EncoderState, i: Int, nonZero: Boolean): Boolean = {
      require(0 <= i && i <= st.f)
      decreases(st.f - i)
      if (i < st.f) {
        val changed = st.nextMask(i) != st.mask(i)
        st.xt(i) = changed
        changeVectorFrom(st, i + 1, nonZero || changed)
      } else nonZero
    }

    /** ORs into the scratch st.xt the stored change vectors of ages `age` to n - 1, that is D_{t-1-age} to D_{t-n}.
      * Those that are flagged as all zero are skipped. Returns whether one of them is not all zero, or `nonZero`:
      * X_t is zero when D_t and the vectors ORed with it all are, which their flags tell without reading X_t
      * (green book 5.3.1.2). */
    @tailrec
    def orHistoryFrom(st: EncoderState, age: Int, n: Int, nonZero: Boolean): Boolean = {
      require(0 <= age && age <= n && n <= Layout.HistoryVectors)
      decreases(n - age)
      if (age < n) {
        val slot = historySlot(st.historyHead, age)
        if (slotIsZero(st.changeHistoryZero, slot)) orHistoryFrom(st, age + 1, n, nonZero)
        else {
          orBitsAtFrom(st.changeHistory, slot * Layout.bitsPerSlot(st.f), st.xt, 0)
          orHistoryFrom(st, age + 1, n, true)
        }
      } else nonZero
    }

    /** The age of the first stored change vector that is not all zero, from age `age` on, or `stored`, the number
      * of stored vectors, if they are all zero from there on. */
    @tailrec
    def zeroRunEndFrom(flags: UByte, head: Int, age: Int, stored: Int): Int = {
      require(0 <= head && head < Layout.HistoryVectors && 0 <= age && age <= stored && stored <= Layout.HistoryVectors)
      decreases(stored - age)
      if (age < stored && slotIsZero(flags, historySlot(head, age))) zeroRunEndFrom(flags, head, age + 1, stored)
      else age
    }.ensuring(res => age <= res && res <= stored)

    /** V_t (blue book 5.3.2.2, eq. 14): R_t while t <= R_t, and R_t + C_t afterwards, where C_t counts the change
      * vectors D_{t-R_t-1}, D_{t-R_t-2}, ... that are all zero, among the last min(t, 15). The vector of age k is
      * D_{t-1-k}, so the count starts at age R_t: over the min(t, HistoryVectors) stored vectors with their zero
      * flags, then over the older ones with st.zeroRunBeyond, if all the stored ones from there on are zero. */
    def effectiveRobustness(st: EncoderState, robustnessT: Int): Int = {
      require(0 <= robustnessT && robustnessT <= Layout.MaxR)
      if (st.t <= robustnessT) robustnessT
      else {
        val stored = if (st.t < Layout.HistoryVectors) st.t else Layout.HistoryVectors
        val end = zeroRunEndFrom(st.changeHistoryZero, st.historyHead, robustnessT, stored)
        if (end == Layout.HistoryVectors) end + st.zeroRunBeyond else end
      }
    }.ensuring(res => robustnessT <= res && res <= Layout.HistoryVectors + Layout.ZeroRunSaturation)

    /** Whether y_t = BE(< ~M_t >, X_t) (blue book 5.3.3.1, eq. 17) has a one, from bit i on, as eq. 18 and 19 ask: a
      * position where the mask changed, set in st.xt, and where M_t, in st.nextMask, is zero. */
    @tailrec
    def changedToPredictableFrom(st: EncoderState, i: Int): Boolean = {
      require(0 <= i && i <= st.f)
      decreases(st.f - i)
      if (i >= st.f) false
      else if (st.xt(i) && !st.nextMask(i)) true
      else changedToPredictableFrom(st, i + 1)
    }

    /** Writes h_t = RLE(X_t) || BIT4(V_t) || e_t || k_t || c_t || d_t (blue book 5.3.3.1, eq. 15) at the start of
      * out, from < X_t > in st.xt and M_t in st.nextMask. e_t is there if `hasE`, and it is one if `hasK`, in which
      * case k_t = y_t and c_t follow it. Returns the cursor after h_t, or Errors.ErrCapacity. */
    def writeChangeField(st: EncoderState, vt: Int, hasE: Boolean, hasK: Boolean, ct: Boolean, dt: Boolean, out: BitArray): Int = {
      StaticChecks.require(out.valid)
      require(0 <= vt && vt <= 15)
      val afterX = writeRunLengthReversed(st.xt, out, 0)
      val afterV = appendBits(out, afterX, vt, 4)
      val afterE = if (hasE) appendBit(out, afterV, hasK) else afterV
      val afterK = if (hasK) appendSelectedForwardFrom(st.nextMask, st.xt, true, 0, out, afterE) else afterE
      val afterC = if (hasK) appendBit(out, afterK, ct) else afterK
      appendBit(out, afterC, dt)
    }.ensuring(res => out.valid && out.size == old(out).size && res <= out.size)

    /** Writes q_t (blue book 5.3.3.2, eq. 21) at the cursor: nothing if d_t is one, and f_t otherwise, followed by
      * RLE(< M_t XOR (M_t << 1) >) if it is one. Returns the cursor after q_t, or Errors.ErrCapacity. */
    def writeMaskField(st: EncoderState, dt: Boolean, sendMaskFlag: Boolean, out: BitArray, cursor: Int): Int = {
      StaticChecks.require(out.valid)
      require(cursor <= out.size)
      if (dt) cursor
      else {
        val afterF = appendBit(out, cursor, sendMaskFlag)
        if (sendMaskFlag) appendShiftXorRunLengthReversed(st.nextMask, out, afterF) else afterF
      }
    }.ensuring(res => out.valid && out.size == old(out).size && res <= out.size)

    /** Writes u_t (blue book 5.3.3.3, eq. 22) at the cursor: r_t unless d_t is one, then COUNT(F) and I_t if r_t is
      * one, and otherwise the bits of I_t at the unpredictable positions, BE(I_t, M_t), or at those and the ones
      * of < X_t > if c_t is one, BE(I_t, < X_t > OR M_t). c_t alone tells the last two apart: eq. 22 asks for f_t
      * too when d_t is zero, and there f_t is one, as r_t is zero. Returns the cursor after u_t, or
      * Errors.ErrCapacity. */
    def writeInputField(st: EncoderState, input: BitArray, dt: Boolean, uncompressedFlag: Boolean, ct: Boolean, out: BitArray, cursor: Int): Int = {
      StaticChecks.require(input.valid && out.valid)
      require(input.size == st.f && cursor <= out.size && !(dt && uncompressedFlag))
      val afterR = if (dt) cursor else appendBit(out, cursor, uncompressedFlag)
      if (uncompressedFlag) appendVector(input, out, appendCount(out, afterR, st.f))
      else appendSelectedReversedFrom(input, st.nextMask, st.xt, ct, st.f, out, afterR)
    }.ensuring(res => out.valid && out.size == old(out).size && res <= out.size)

    /** Moves the vectors of the state to step t + 1, from bit i on: D_t = M_t XOR M_{t-1} into the slot of the
      * change history that starts at bit slotStart, B_t (blue book 4.2.1, eq. 6) into st.build, M_t into st.mask
      * and I_t into st.lastInput. B_t is zero unless `keepBuild`, that is t > 0 and p_t = 0. */
    @tailrec
    def commitVectorsFrom(st: EncoderState, input: BitArray, keepBuild: Boolean, slotStart: Int, i: Int): Unit = {
      StaticChecks.require(input.valid)
      require(input.size == st.f && 0 <= i && i <= st.f && 0 <= slotStart && slotStart <= st.changeHistory.size - st.f)
      decreases(st.f - i)
      if (i < st.f) {
        st.changeHistory(slotStart + i) = st.nextMask(i) != st.mask(i)
        st.build(i) = keepBuild && ((input(i) != st.lastInput(i)) || st.build(i))
        st.mask(i) = st.nextMask(i)
        st.lastInput(i) = input(i)
        commitVectorsFrom(st, input, keepBuild, slotStart, i + 1)
      }
    }

    /** Moves the state to step t + 1 once o_t is written, with M_t in st.nextMask. D_t takes the slot after the
      * head, where the oldest stored vector, D_{t-7}, was: that one is from then on counted in st.zeroRunBeyond.
      *
      * @param changed whether D_t has a one
      * @param flagHistory p_t .. p_{t-15}, newest in bit 0
      */
    def commit(st: EncoderState, input: BitArray, newMaskFlag: Boolean, changed: Boolean, flagHistory: Int): Unit = {
      StaticChecks.require(input.valid)
      require(input.size == st.f && 0 <= flagHistory && flagHistory <= 65535)
      val head = if (st.historyHead == Layout.HistoryVectors - 1) 0 else st.historyHead + 1
      val flags = st.changeHistoryZero.toInt
      val flag = 1 << head
      // Before step HistoryVectors, the slot holds no vector yet: its flag is that of the cleared slot.
      val oldestIsZero = st.t >= Layout.HistoryVectors && (flags & flag) != 0
      commitVectorsFrom(st, input, st.t > 0 && !newMaskFlag, head * Layout.bitsPerSlot(st.f), 0)
      st.zeroRunBeyond =
        if (!oldestIsZero) 0
        else if (st.zeroRunBeyond < Layout.ZeroRunSaturation) st.zeroRunBeyond + 1
        else Layout.ZeroRunSaturation
      st.changeHistoryZero = (if (changed) flags & ~flag else flags | flag).toUByte
      st.historyHead = head
      st.newMaskHistory = flagHistory.toUShort
      st.t = if (st.t < Layout.TSaturation) st.t + 1 else Layout.TSaturation
    }

    /** One compression step (blue book sections 4 and 5.3): writes o_t into `out` and returns its length
      * in bits, or [[Errors.ErrCapacity]] if `out` is too small, in which case the state is unchanged, apart from
      * its scratch vectors, and `out` may have been written anywhere.
      *
      * @param st encoder state at time step t, updated in place to the state at t+1
      * @param input input vector I_t, of `st.f` bits
      * @param newMaskFlag p_t, new-mask flag (blue book 3.3.2)
      * @param sendMaskFlag f_t, send-mask flag (blue book 3.3.2); must be set while t <= R_t
      * @param uncompressedFlag r_t, uncompressed flag (blue book 3.3.2); must be set while t <= R_t
      * @param robustnessT R_t, robustness level of this step (blue book 3.3.2), free to change at every step
      * @param out output buffer receiving o_t from bit 0; its size is the number of bits the call may write
      */
    @cCode.`export`
    def encodeStep(
        st: EncoderState,
        input: BitArray,
        newMaskFlag: Boolean,
        sendMaskFlag: Boolean,
        uncompressedFlag: Boolean,
        robustnessT: Int,
        out: BitArray
    ): Int = {
      StaticChecks.require(input.valid && out.valid)
      require(input.size == st.f)
      require(0 <= robustnessT && robustnessT <= Layout.MaxR)
      require(st.t > robustnessT || (sendMaskFlag && uncompressedFlag)) // blue book 3.3.2 c) and d); exact, as t saturates above MaxR
      require(out.size <= Layout.maxOutputBits(Layout.MaxF))
      requireWitness(encodeStep(Witnesses.encoderState(), Witnesses.bits(8), false, true, true, 0, Witnesses.bits(128)))

      // Mask update (blue book 4.2). M_0 is the initial mask, which st.mask holds at t = 0.
      if (st.t == 0) copyBits(st.mask, st.nextMask) else maskUpdateFrom(st, input, newMaskFlag, 0)
      val changed = changeVectorFrom(st, 0, false)

      // X_t (blue book 5.3.3.1, eq. 16): D_t ORed with the R_t change vectors before it, or with all of them while
      // t <= R_t (D_0 = 0 makes no difference).
      val xNonZero = orHistoryFrom(st, 0, if (st.t < robustnessT) st.t else robustnessT, changed)

      // Intermediate calculations (blue book 5.3.2) and the presence of e_t, k_t and c_t (eq. 17 to 20)
      val vt = effectiveRobustness(st, robustnessT)
      val hasE = vt != 0 && xNonZero
      val hasK = hasE && changedToPredictableFrom(st, 0)
      // c_t is one if p was set more than once from step t - V_t to step t: the V_t + 1 low bits of the history
      val flagHistory = ((st.newMaskHistory.toInt << 1) | (if (newMaskFlag) 1 else 0)) & 0xFFFF
      val window = flagHistory & ((1 << (vt + 1)) - 1)
      val ct = hasK && (window & (window - 1)) != 0
      val dt = !sendMaskFlag && !uncompressedFlag

      // o_t = h_t || q_t || u_t (blue book 5.3.1, eq. 12)
      val afterH = writeChangeField(st, vt, hasE, hasK, ct, dt, out)
      val afterQ = writeMaskField(st, dt, sendMaskFlag, out, afterH)
      val res = writeInputField(st, input, dt, uncompressedFlag, ct, out, afterQ)

      if (res >= 0) commit(st, input, newMaskFlag, changed, flagHistory)
      res
    }.ensuring(res => out.valid && res <= out.size)
  }

  object DecoderMut {
    import BasicDecodingMut.*

    /** Starts a stream: resets `st` to time step 0, synchronized (green book 3.3.2). The first packet of a
      * stream carries the full mask and the uncompressed input, so the initial vectors are irrelevant.
      *
      * @param st decoder state, sized by the caller for its f; every non-scratch field is overwritten
      */
    @cCode.`export`
    def decoderInit(st: DecoderState): Unit = {
      requireWitness(decoderInit(Witnesses.decoderState()))
      ghostExpr(st.lemmaInvariant())
      st.t = 0
      st.lastInput.clear()
      st.mask.clear()
      st.unknownMasks = 0
      st.unknownInputs = 0
    }.ensuring(_ => st.t == 0)

    // ------------------------------------------------------------------------------------------------------------
    // The functions from here to the end of this object are not proven yet.
    // ------------------------------------------------------------------------------------------------------------

    /** H(x), the number of ones of x (blue book 1.6.1), from bit i on, added to count. */
    @tailrec
    def weightFrom(x: BitArray, i: Int, count: Int): Int = {
      StaticChecks.require(x.valid)
      require(0 <= i && i <= x.size && 0 <= count && count <= i)
      decreases(x.size - i)
      if (i < x.size) weightFrom(x, i + 1, if (x(i)) count + 1 else count)
      else count
    }.ensuring(res => count <= res && res <= x.size)

    /** H(a OR b), the number of positions where a or b is one, from bit i on, added to count. */
    @tailrec
    def unionWeightFrom(a: BitArray, b: BitArray, i: Int, count: Int): Int = {
      StaticChecks.require(a.valid && b.valid)
      require(a.size == b.size && 0 <= i && i <= a.size && 0 <= count && count <= i)
      decreases(a.size - i)
      if (i < a.size) unionWeightFrom(a, b, i + 1, if (a(i) || b(i)) count + 1 else count)
      else count
    }.ensuring(res => count <= res && res <= a.size)

    /** M_t recovered from h_t (green book 3.3.3.1, mtFromHt of the specification) into the scratch st.nextMask, from
      * bit i on: M_{t-1} where < X_t >, in st.xt, is zero. Where it is one, the mask changed: it is the inverse of
      * M_{t-1} if `toggle` (V_t = 0, so that < X_t > = D_t); otherwise the inverse of the next bit of k_t = y_t if
      * `hasK` (e_t = 1), and one if not (e_t = 0, so that y_t = 0). The bits of k_t come in the order of the
      * positions, the next one at kPos in the packet: y_t = BE(< ~M_t >, X_t) extracts from reversed vectors. The
      * caller has checked that the packet holds them: one for each one of st.xt from bit i on. */
    @tailrec
    def maskFromChangeFieldFrom(st: DecoderState, packet: BitArray, toggle: Boolean, hasK: Boolean, kPos: Int, i: Int): Unit = {
      StaticChecks.require(packet.valid)
      require(0 <= i && i <= st.f && 0 <= kPos && kPos <= packet.size)
      decreases(st.f - i)
      if (i < st.f) {
        if (!st.xt(i)) {
          st.nextMask(i) = st.mask(i)
          maskFromChangeFieldFrom(st, packet, toggle, hasK, kPos, i + 1)
        } else if (toggle) {
          st.nextMask(i) = !st.mask(i)
          maskFromChangeFieldFrom(st, packet, toggle, hasK, kPos, i + 1)
        } else if (hasK) {
          st.nextMask(i) = !packet(kPos)
          maskFromChangeFieldFrom(st, packet, toggle, hasK, kPos + 1, i + 1)
        } else {
          st.nextMask(i) = true
          maskFromChangeFieldFrom(st, packet, toggle, hasK, kPos, i + 1)
        }
      }
    }

    /** Turns m XOR (m << 1) back into m, in place, from bit n - 1 down to 0, where `next` is bit n of m, or zero
      * when n is the size of m: bit n - 1 of m is that of m XOR (m << 1), XORed with bit n of m (green book 3.3.3.2,
      * which counts the positions from the first bit there, unlike blue book 1.6.1; maskFromDiff of the
      * specification). */
    @tailrec
    def undoShiftXorFrom(m: BitArray, n: Int, next: Boolean): Unit = {
      StaticChecks.require(m.valid)
      require(0 <= n && n <= m.size)
      decreases(n)
      if (n > 0) {
        val bit = m(n - 1) != next
        m(n - 1) = bit
        undoShiftXorFrom(m, n - 1, bit)
      }
    }.ensuring(_ => m.valid && m.size == old(m).size)

    /** Reads q_t (blue book 5.3.3.2, eq. 21) at position pos and leaves M_t in the scratch st.nextMask: the mask
      * sent in q_t if f_t is one, and the one recovered from h_t otherwise, which is also when d_t is one and
      * there is no q_t. Returns the position after q_t, or Errors.ErrMalformed.
      *
      * @param toggle whether V_t = 0 or X_t = 0, see maskFromChangeFieldFrom
      * @param hasK whether e_t = 1, in which case k_t is at kPos, whole and before pos
      */
    def readMaskField(st: DecoderState, packet: BitArray, toggle: Boolean, hasK: Boolean, kPos: Int, dt: Boolean, pos: Int): Int = {
      StaticChecks.require(packet.valid)
      require(0 <= kPos && kPos <= pos && pos <= packet.size)
      if (!dt && packet.size - pos < 1) Errors.ErrMalformed
      else if (!dt && packet(pos)) {
        val afterM = readRunLengthReversed(packet, pos + 1, st.nextMask)
        if (afterM >= 0) undoShiftXorFrom(st.nextMask, st.f, false)
        afterM
      } else {
        maskFromChangeFieldFrom(st, packet, toggle, hasK, kPos, 0)
        if (dt) pos else pos + 1
      }
    }.ensuring(res => res == Errors.ErrMalformed || (pos <= res && res <= packet.size))

    /** I_t into out, from bit n - 1 down to 0: the next bit of u_t, at pos in the packet, at the positions that the
      * selector has, and the bit of I_{t-1} at the others (bitInsertionFunction of the specification). The selector
      * is M_t, in st.nextMask, ORed with < X_t >, in st.xt, if `wide`. The bits of u_t come in decreasing order of
      * position, as BE lists them. The caller has checked that the packet holds them: one for each one of the
      * selector below bit n. */
    @tailrec
    def insertSelectedFrom(st: DecoderState, packet: BitArray, wide: Boolean, pos: Int, n: Int, out: BitArray): Unit = {
      StaticChecks.require(packet.valid && out.valid)
      require(out.size == st.f && 0 <= n && n <= st.f && 0 <= pos && pos <= packet.size)
      decreases(n)
      if (n > 0) {
        if (st.nextMask(n - 1) || (wide && st.xt(n - 1))) {
          out(n - 1) = packet(pos)
          insertSelectedFrom(st, packet, wide, pos + 1, n - 1, out)
        } else {
          out(n - 1) = st.lastInput(n - 1)
          insertSelectedFrom(st, packet, wide, pos, n - 1, out)
        }
      }
    }.ensuring(_ => out.valid && out.size == old(out).size)

    /** Reads u_t (blue book 5.3.3.3, eq. 22) at position pos and writes I_t into out, which is only written if
      * u_t is well formed. With r_t, the first bit of u_t unless d_t is one, COUNT(F) must give the F of the state
      * and I_t follows it. Otherwise u_t has one bit for each one of the selector, see insertSelectedFrom. Returns
      * the position after u_t, or Errors.ErrMalformed. */
    def readInputField(st: DecoderState, packet: BitArray, dt: Boolean, wide: Boolean, pos: Int, out: BitArray): Int = {
      StaticChecks.require(packet.valid && out.valid)
      require(out.size == st.f && 0 <= pos && pos <= packet.size)
      if (!dt && packet.size - pos < 1) Errors.ErrMalformed
      else {
        val start = if (dt) pos else pos + 1
        if (!dt && packet(pos)) {
          val countSize = countFieldSize(packet, start)
          if (countSize < 0 || countFieldValue(packet, start, countSize) != st.f || packet.size - start - countSize < st.f) Errors.ErrMalformed
          else {
            copyBitsAtFrom(packet, start + countSize, out, 0)
            start + countSize + st.f
          }
        } else {
          val weight = if (wide) unionWeightFrom(st.nextMask, st.xt, 0, 0) else weightFrom(st.nextMask, 0, 0)
          if (packet.size - start < weight) Errors.ErrMalformed
          else {
            insertSelectedFrom(st, packet, wide, start, st.f, out)
            start + weight
          }
        }
      }
    }.ensuring(res => out.valid && out.size == old(out).size && (res == Errors.ErrMalformed || (pos <= res && res <= packet.size)))

    /** One decompression step: consumes exactly one output vector from the front of `packet`, writes I_t
      * into `out` and returns the number of bits consumed, at most the size of `packet`. Returns
      * [[Errors.ErrMalformed]] if the packet fails a validity check (green book 3.3.6): a field is cut short by
      * the end of the packet, a COUNT is invalid, the runs of a run-length encoding are longer than F, or the
      * length that COUNT(F) gives is not the F of the state. The state is then unchanged, apart from its scratch
      * vectors, and so is `out`. The caller decides what the remaining bits mean: padding on the packet path, the
      * next vector on the file path.
      *
      * This is the forward decoding of a synchronized decoder (green book 3.3.3), as Decoder.step of the
      * specification: the loss counters of the state are neither read nor written, and the checks of green book
      * 3.3.6 that the specification does not make (f, g, i and j) are not made here either.
      *
      * @param st decoder state at time step t, updated in place to the state at t+1
      * @param packet received bits, starting with o_t at bit 0
      * @param out output buffer receiving I_t, of `st.f` bits
      */
    @cCode.`export`
    def decodeStep(st: DecoderState, packet: BitArray, out: BitArray): Int = {
      StaticChecks.require(packet.valid && out.valid)
      require(out.size == st.f)
      requireWitness(decodeStep(Witnesses.decoderState(), Witnesses.bits(128), Witnesses.bits(8)))

      // h_t = RLE(X_t) || BIT4(V_t) || e_t || k_t || c_t || d_t (blue book 5.3.3.1, eq. 15)
      val afterX = readRunLengthReversed(packet, 0, st.xt)
      if (afterX < 0 || packet.size - afterX < 4) Errors.ErrMalformed
      else {
        val vt = readBits(packet, afterX, 4)
        val afterV = afterX + 4
        val changes = weightFrom(st.xt, 0, 0)
        // e_t is there unless V_t = 0 or X_t = 0 (eq. 18)
        val toggle = vt == 0 || changes == 0
        if (!toggle && packet.size - afterV < 1) Errors.ErrMalformed
        else {
          val hasK = !toggle && packet(afterV)
          val kPos = if (toggle) afterV else afterV + 1
          // After e_t = 1 come k_t = y_t, one bit for each one of X_t, and c_t (eq. 19 and 20); d_t is always there.
          if (packet.size - kPos < (if (hasK) changes + 2 else 1)) Errors.ErrMalformed
          else {
            val cPos = if (hasK) kPos + changes else kPos
            val ct = hasK && packet(cPos)
            val dPos = if (hasK) cPos + 1 else cPos
            val dt = packet(dPos)

            val afterH = dPos + 1
            val sendMaskFlag = !dt && afterH < packet.size && packet(afterH)
            val afterQ = readMaskField(st, packet, toggle, hasK, kPos, dt, afterH)
            // The selector of u_t has the ones of < X_t > if c_t is one, and d_t or f_t (eq. 22)
            val res = if (afterQ < 0) afterQ else readInputField(st, packet, dt, ct && (dt || sendMaskFlag), afterQ, out)

            if (res >= 0) {
              copyBits(out, st.lastInput)
              copyBits(st.nextMask, st.mask)
              st.t = if (st.t < Layout.TSaturation) st.t + 1 else Layout.TSaturation
            }
            res
          }
        }
      }
    }.ensuring(res => packet.valid && res <= packet.size)
  }
}
