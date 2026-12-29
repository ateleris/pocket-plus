package pocket

import stainless.lang.{BigInt, StaticChecks, decreases, ghost => ghostExpr, old, requireWitness}
import stainless.annotation.{cCode, ghost, inlineOnce, opaque}
import stainless.collection.{Cons, LArray, List, Nil}
import stainless.math.Unsigned.{UInt, toUInt}
import stainless.lang.StaticChecks.Ensuring
import stainless.proof.check
import scala.annotation.tailrec
import datastructure.arrays.BitArray
import datastructure.Utils
import pocket.specification.EncDecUtils.isAllZero

/**
  * Imperative implementation of the POCKET+ core (CCSDS 124.0-B-1), in the GenC-compatible
  * imperative subset of Stainless. The layout constants and bit operations are shared by the
  * low-level codecs in pocket.imperative and the state transitions in pocket.refinement2.
  *
  * Conventions:
  *  - Bit vectors and bit streams are [[datastructure.arrays.BitArray]]s: bits packed MSB first into
  *    unsigned 32-bit words (`uint32_t` in the generated C), with the list of booleans they stand for as
  *    ghost state, which is what relates them to the vectors of the functional specification. A vector
  *    of F bits takes `Layout.wordsPerVector(F)` words; the unused low bits of the last word are not
  *    part of the vector and are never read. The C API still takes vectors as bytes
  *    (`Layout.bytesPerVector(F)` of them), which the shim packs into words.
  *  - A precondition written with `require` is also emitted by GenC as an `assert` in the C. One that
  *    mentions ghost state, such as the validity of a `BitArray`, is written with
  *    `StaticChecks.require` and only exists for the prover; so do the class invariants. `ensuring`
  *    comes from `StaticChecks` throughout this file.
  *  - GenC exports the entry points of R2Encoder and R2Decoder.
  *  - Every buffer is allocated by the caller, inside the state or passed to the call. Nothing is
  *    allocated here (R-PERF-04) and no call writes outside the state and its output buffer (R-PERF-07).
  *  - Steps return an `Int`: a non-negative number of bits, or a negative error code from [[Errors]].
  *    Init calls cannot fail and return nothing.
  *  - Only integer and bitwise operations are used; in particular no division (R-PERF-03).
  */
object PocketImperative {

  object Layout {
    val MaxF: Int = 65535
    /** Maximum robustness level R_t (blue book 3.3.2). */
    val MaxR: Int = 7
    /** Full change vectors kept for X_t: D_{t-1} .. D_{t-7} (green book table 5-1). */
    val HistoryVectors: Int = 7
    /** The definitions only read min(t, 16), so t saturates there. */
    val TSaturation: Int = 16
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

  /** Expose both logical lengths used in the contracts of BitArray.size and BitArray.clear. */
  @ghost @inlineOnce @opaque
  def lemmaWidth(bits: BitArray, f: Int): Unit = {
    require(bits.valid && bits.size == f)
    requireWitness(lemmaWidth(Witnesses.bits(8), 8))
  }.ensuring(_ => bits.toList.size == BigInt(f) && bits._size == BigInt(f))

  /** Reading one bit leaves the suffix at the next cursor position. */
  @ghost @inlineOnce @opaque
  def lemmaNextBit(bits: BitArray, pos: Int): Unit = {
    require(bits.valid && 0 <= pos && pos < bits.size)
    requireWitness(lemmaNextBit(Witnesses.bits(8), 0))
    lemmaWidth(bits, bits.size)
    Utils.compareIntPreservedByToBigInt(pos, 0)
    Utils.compareIntPreservedByToBigInt(pos, bits.size)
    Utils.additionIntPreservedByToBigInt(pos, 1)
    ListLemmas.lemmaDropCons(bits.toList, BigInt(pos))
  }.ensuring(_ => BigInt(pos + 1) == BigInt(pos) + 1 &&
    bits.toList.drop(BigInt(pos)) == Cons(bits(pos), bits.toList.drop(BigInt(pos + 1))))

  /** Copy src from bit i onwards to dst starting at pos. Bits outside the range are unchanged. */
  @tailrec
  def copyBitsFrom(dst: BitArray, pos: Int, src: BitArray, i: Int): Unit = {
    StaticChecks.require(dst.valid && src.valid)
    require(0 <= i && i <= src.size && 0 <= pos && pos <= dst.size - (src.size - i))
    StaticChecks.require(0 <= BigInt(i) && BigInt(i) <= src.toList.size &&
      0 <= BigInt(pos) && BigInt(pos) + src.toList.size - BigInt(i) <= dst.toList.size)
    decreases(src.size - i)
    requireWitness(copyBitsFrom(Witnesses.bits(32), 0, Witnesses.bits(8), 0))
    @ghost val before = dst.toList
    @ghost val size = dst.size
    ghostExpr(assert(BigInt(src.size) == src.toList.size))
    // Both bounds are explicit so Eva can check each access without relating the two indices.
    if i < src.size && pos < dst.size then {
      val bit = src(i)
      ghostExpr {
        lemmaNextBit(src, i)
        Utils.compareIntPreservedByToBigInt(pos, Int.MaxValue)
        Utils.additionIntPreservedByToBigInt(pos, 1)
        ListLemmas.lemmaOverwriteStep(dst.toList, BigInt(pos), bit, src.toList.drop(BigInt(i + 1)))
      }
      dst(pos) = bit
      ghostExpr {
        assert(dst.valid && dst.size == size && dst.toList == before.updated(BigInt(pos), bit))
        assert(dst.toList.size == before.size)
        check(ListLemmas.overwrite(dst.toList, BigInt(pos + 1), src.toList.drop(BigInt(i + 1))) ==
          ListLemmas.overwrite(before, BigInt(pos), src.toList.drop(BigInt(i))))
      }
      copyBitsFrom(dst, pos + 1, src, i + 1)
    } else {
      ghostExpr {
        assert(i == src.size)
        assert(BigInt(i) == src.toList.size)
        assert(BigInt(pos) <= dst.toList.size)
        check(src.toList.drop(BigInt(i)) == Nil[Boolean]())
        ListLemmas.lemmaOverwriteEmpty(dst.toList, BigInt(pos))
      }
    }
  }.ensuring(_ => dst.valid && dst.size == old(dst).size &&
    dst.toList == ListLemmas.overwrite(old(dst).toList, BigInt(pos), src.toList.drop(BigInt(i))))

  /** Copy just the logical bits, regardless of the padding in the last word. */
  def copyBits(src: BitArray, dst: BitArray): Unit = {
    StaticChecks.require(src.valid && dst.valid && src.size == dst.size)
    requireWitness(copyBits(Witnesses.bits(8), Witnesses.bits(8)))
    ghostExpr {
      lemmaWidth(src, src.size)
      lemmaWidth(dst, src.size)
      assert(src.toList.drop(0) == src.toList)
      ListLemmas.lemmaOverwriteAll(dst.toList, src.toList)
    }
    copyBitsFrom(dst, 0, src, 0)
  }.ensuring(_ => dst.valid && dst.size == old(dst).size && dst.toList == src.toList)

  @tailrec
  def allZeroFrom(bits: BitArray, i: Int): Boolean = {
    StaticChecks.require(bits.valid)
    require(0 <= i && i <= bits.size)
    requireWitness(allZeroFrom(Witnesses.bits(8), 0))
    decreases(bits.size - i)
    ghostExpr {
      lemmaWidth(bits, bits.size)
      Utils.compareIntPreservedByToBigInt(i, 0)
      Utils.compareIntPreservedByToBigInt(i, bits.size)
    }
    if i >= bits.size then true
    else {
      ghostExpr(lemmaNextBit(bits, i))
      if bits(i) then false else allZeroFrom(bits, i + 1)
    }
  }.ensuring(res => res == isAllZero(bits.toList.drop(BigInt(i))))

  /** Concrete buffers used by requireWitness to check that the preconditions are satisfiable.
    * They are omitted from the C. They are not marked as ghost because
    * GenC rejects a witness that calls a ghost function (epfl-lara/stainless#2026). */
  object Witnesses {
    /** A zeroed bit array of `n` bits, in as few words as hold them. */
    def bits(n: Int): BitArray = {
      require(1 <= n && n <= 512)
      BitArray(LArray[UInt]((n + BitArray.BitMask) >>> BitArray.WordShift, 0.toUInt), n)
    }.ensuring(res => res.valid && res.size == n)

    /** A bit array of `n` bits whose first bit only is set. */
    def firstBitSet(n: Int): BitArray = {
      require(1 <= n && n <= 512)
      val res = bits(n)
      res(0) = true
      res
    }.ensuring(res => res.valid && res.size == n && res(0))
  }
}
