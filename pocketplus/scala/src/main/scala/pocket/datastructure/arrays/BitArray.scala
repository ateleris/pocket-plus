package datastructure.arrays

import stainless.lang.{ghost => ghostExpr, *}
import stainless.annotation.*
import stainless.collection.*
import stainless.lang.StaticChecks.*
import stainless.math.Unsigned.*
import datastructure.Utils


/**
  * Represents a bit array, underlined by an `LArray` of unsigned 32-bit words (an array of `uint32_t` in the generated
  * C). The specification is given by a list of booleans, `toList`, which is a ghost projection of `words`, the list of
  * words that specifies the `LArray` (as `map` in bolts' MutableLongMap), not a stored field. The proofs only reason
  * about these lists, with `BigInt` indexes.
  * The case class carries the size of the array, as it might not be a multiple of 32. If the size is not a multiple of 32, the last bits of the last word are ignored.
  * Bits are packed MSB first: bit i of the list is bit 31 - i % 32 of word i / 32, i.e., the one selected by the mask Msb >>> (i % 32).
  * The executable code computes these indexes as i >>> WordShift and i & BitMask: divisions only appear in ghost code. The
  * constants are in the companion object.
  * The class has no ghost field: the specification (`toList` and `_size`) is computed from the executable state.
  *
  * @param data
  * @param isize
  */
case class BitArray(private val data: LArray[UInt], private var isize: Int) {
  import BitArray.{WordBits, WordShift, BitMask, Msb}

  /** The size as a BigInt, for the specification. */
  @ghost @pure def _size: BigInt = BigInt(isize)

  /** The words of the array, in order: the specification of `data`. */
  @ghost @pure def words: List[UInt] = data.toList()

  // Links the size with the actual size of the array.
  @ghost @pure def valid: Boolean = {
    words.size <= Int.MaxValue / WordBits &&
    0 <= _size && _size <= WordBits * words.size
  }

  /** The abstract content of the bit array: its first `_size` bits. */
  @ghost @pure def toList: List[Boolean] = {
    require(valid)
    BitArray.bitsFrom(words, 0, _size)
  }.ensuring(res => res.size == _size)

  @pure def size: Int = {
    require(valid)
    ghostExpr(Utils.lemmaToIntBigIntConversionBothDirections(_size, 0))
    isize
  }.ensuring(res =>
    valid && res == toList.size.toInt && res >= 0 && BigInt(res) == toList.size
  )

  def apply(i: Int): Boolean = {
    require(valid)
    require(i >= 0 && i < size)
    ghostExpr({
      Utils.lemmaConversionBackForth(isize)
      Utils.compareIntPreservedByToBigInt(i, isize)
      Utils.lemmaToIntBigIntConversionBothDirections(_size, i)
      BitArray.lemmaWordIndex(i, words, data.isize)
      BitArray.lemmaBitsFromApply(words, 0, _size, BigInt(i))
    })
    val word = data(i >>> WordShift)
    ghostExpr(assert(word == words(BigInt(i) / WordBits)))
    (word & (Msb >>> (i & BitMask).toUInt)) != 0.toUInt
  }.ensuring(res => valid && res == toList(BigInt(i)))

  @ghost def apply(ii: BigInt): Boolean = {
    require(valid)
    require(ii >= 0 && ii < _size)
    BitArray.lemmaBitsFromApply(words, 0, _size, ii)
    BitArray.bitAt(words, ii)
  }.ensuring(res => valid && res == toList(ii))

  def update(i: Int, v: Boolean): Unit = {
    require(valid)
    require(i >= 0 && i < size)
    ghostExpr({
      Utils.lemmaConversionBackForth(isize)
      Utils.compareIntPreservedByToBigInt(i, isize)
      Utils.lemmaToIntBigIntConversionBothDirections(_size, i)
      BitArray.lemmaWordIndex(i, words, data.isize)
    })
    @ghost val oldList = toList
    @ghost val oldWords = words
    ghostExpr {
      unfold(_size)
      unfold(valid)
      unfold(toList)
    }
    val wordIndex = i >>> WordShift
    val mask = Msb >>> (i & BitMask).toUInt
    val word = data(wordIndex)
    ghostExpr(assert(word == words(BigInt(i) / WordBits)))
    val newWord = if (v) word | mask else word & ~mask
    ghostExpr(BitArray.lemmaBitsFromUpdated(words, 0, _size, BigInt(i), v, newWord))
    data(wordIndex) = newWord
    ghostExpr({
      assert(words == oldWords.updated(BigInt(i) / WordBits, newWord))
      assert(words.size == oldWords.size)
      unfold(_size)
      unfold(valid)
      unfold(toList)
      assert(toList == oldList.updated(BigInt(i), v))
    })
  }.ensuring(_ => valid && size == old(this).size && old(this).toList.updated(BigInt(i), v) == toList)

  @opaque def update(ii: BigInt, v: Boolean): Unit = {
    require(valid)
    require(ii >= 0 && ii < _size)
    ghostExpr({
      Utils.lemmaConversionBackForth(isize)
      Utils.lemmaConversionBackForth(ii)
      Utils.compareIntPreservedByToBigInt(ii.toInt, isize)
    })
    update(ii.toInt, v)
  }.ensuring(_ => valid && old(this).toList.updated(ii, v) == toList)

  /** Zeroes the words from index k on, the k words before it being zero already, so that all the words are zero.
    * GenC compiles the tail call to a jump, so there is no recursion in the generated C. */
  private def clearFrom(k: Int): Unit = {
    require(0 <= k && BigInt(k) <= words.size)
    require(BitArray.allZeroes(words, BigInt(k)))
    decreases(words.size - BigInt(k))
    if (k < data.isize) {
      ghostExpr({
        Utils.compareIntPreservedByToBigInt(k, data.isize)
        BitArray.lemmaAllZeroesUpdated(words, BigInt(k))
      })
      @ghost val oldWords = words
      data(k) = 0.toUInt
      ghostExpr({
        assert(words == oldWords.updated(BigInt(k), 0.toUInt))
        assert(words.size == oldWords.size)
        assert(BigInt(k + 1) == BigInt(k) + 1)
      })
      clearFrom(k + 1)
    }
  }.ensuring(_ => BitArray.allZeroes(words, words.size) && words.size == old(this).words.size && isize == old(this).isize)

  /** Sets every bit to zero, a word at a time. The bits of the last word past the size are zeroed as well. */
  def clear(): Unit = {
    require(valid)
    clearFrom(0)
    ghostExpr(BitArray.lemmaBitsFromAllZeroes(words, 0, _size))
  }.ensuring(_ => valid && size == old(this).size && _size == old(this)._size && toList == List.fill(_size)(false))
}

object BitArray {
  /** Bits in a word of the array. An inline val, so that the code and the proofs use the literal. */
  inline val WordBits = 32
  /** log2(WordBits): bit i is in word i >>> WordShift. */
  inline val WordShift = 5
  /** WordBits - 1: bit i is at position i & BitMask of its word, counting from the MSB. */
  inline val BitMask = 31
  /** The most significant bit of a word: the mask of position 0, that of position k is Msb >>> k. */
  val Msb: UInt = 1.toUInt << 31.toUInt

  @ghost @pure def bitIndex(i: BigInt): (BigInt, BigInt) = {
    i / WordBits -> i % WordBits
  }
  /** Bit i of the words, MSB first. */
  @ghost @pure def bitAt(words: List[UInt], i: BigInt): Boolean = {
    require(0 <= i && i < WordBits * words.size)
    lemmaBitIndexInBounds(i, words.size)
    (words(i / WordBits) & (Msb >>> (i % WordBits).toInt.toUInt)) != 0.toUInt
  }

  /** The bits of the words from index `from` to `_size`, as a list. */
  @ghost @pure def bitsFrom(words: List[UInt], from: BigInt, _size: BigInt): List[Boolean] = {
    require(0 <= from && from <= _size && _size <= WordBits * words.size)
    decreases(_size - from)
    if from == _size then Nil[Boolean]()
    else Cons(bitAt(words, from), bitsFrom(words, from + 1, _size))
  }.ensuring(res => res.size == _size - from)

  @ghost @opaque @inlineOnce
  def lemmaBitsFromApply(words: List[UInt], from: BigInt, _size: BigInt, i: BigInt): Unit = {
    require(0 <= from && from <= i && i < _size && _size <= WordBits * words.size)
    decreases(i - from)
    if (from < i) {
      lemmaBitsFromApply(words, from + 1, _size, i)
    }
  }.ensuring(_ => bitsFrom(words, from, _size)(i - from) == bitAt(words, i))

  /** Updating element i of a list changes element i only. */
  @ghost @opaque @inlineOnce
  def lemmaUpdatedApply[T](l: List[T], i: BigInt, y: T, j: BigInt): Unit = {
    require(0 <= i && i < l.size && 0 <= j && j < l.size)
    decreases(l)
    l match {
      case Cons(_, t) if i > 0 && j > 0 => lemmaUpdatedApply(t, i - 1, y, j - 1)
      case _ => ()
    }
  }.ensuring(_ => l.updated(i, y)(j) == (if (j == i) y else l(j)))

  /** The first k words are zero: the invariant of `clearFrom`. */
  @ghost @pure def allZeroes(words: List[UInt], k: BigInt): Boolean = {
    require(0 <= k && k <= words.size)
    decreases(k)
    k == 0 || (words(k - 1) == 0.toUInt && allZeroes(words, k - 1))
  }

  /** Setting word j to zero does not change whether the k words before it are zero. */
  @ghost @opaque @inlineOnce
  def lemmaAllZeroesUpdatedAfter(words: List[UInt], k: BigInt, j: BigInt): Unit = {
    require(0 <= k && k <= j && j < words.size)
    decreases(k)
    if (k > 0) {
      lemmaUpdatedApply(words, j, 0.toUInt, k - 1)
      lemmaAllZeroesUpdatedAfter(words, k - 1, j)
    }
  }.ensuring(_ => allZeroes(words.updated(j, 0.toUInt), k) == allZeroes(words, k))

  /** Zeroing word k after k zero words gives k + 1 zero words. */
  @ghost @opaque @inlineOnce
  def lemmaAllZeroesUpdated(words: List[UInt], k: BigInt): Unit = {
    require(0 <= k && k < words.size && allZeroes(words, k))
    lemmaAllZeroesUpdatedAfter(words, k, k)
  }.ensuring(_ => allZeroes(words.updated(k, 0.toUInt), k + 1))

  /** Each of the first k words, when they are all zero, is zero. */
  @ghost @opaque @inlineOnce
  def lemmaAllZeroesApply(words: List[UInt], k: BigInt, j: BigInt): Unit = {
    require(0 <= j && j < k && k <= words.size && allZeroes(words, k))
    decreases(k)
    if (j < k - 1) {
      lemmaAllZeroesApply(words, k - 1, j)
    }
  }.ensuring(_ => words(j) == 0.toUInt)

  /** The bits of words that are all zero are all false. */
  @ghost @opaque @inlineOnce
  def lemmaBitsFromAllZeroes(words: List[UInt], from: BigInt, _size: BigInt): Unit = {
    require(0 <= from && from <= _size && _size <= WordBits * words.size)
    require(allZeroes(words, words.size))
    decreases(_size - from)
    if (from < _size) {
      lemmaBitIndexInBounds(from, words.size)
      lemmaAllZeroesApply(words, words.size, from / WordBits)
      lemmaBitsFromAllZeroes(words, from + 1, _size)
    }
  }.ensuring(_ => bitsFrom(words, from, _size) == List.fill(_size - from)(false))

  /** Setting (v) or clearing (!v) bit b of a word, counting from the MSB, changes bit b only. */
  @ghost @opaque @inlineOnce
  def lemmaSetBit(word: UInt, b: Int, c: Int, v: Boolean): Unit = {
    require(0 <= b && b < WordBits && 0 <= c && c < WordBits)
  }.ensuring(_ =>
    (((if (v) word | (Msb >>> b.toUInt) else word & ~(Msb >>> b.toUInt)) & (Msb >>> c.toUInt)) != 0.toUInt) == (if (b == c) v else (word & (Msb >>> c.toUInt)) != 0.toUInt)
  )

  @ghost @pure @inline def bitIndexInBounds(i: BigInt, length: BigInt): Boolean = {
    0 <= i / WordBits && i / WordBits < length &&
    0 <= i % WordBits && i % WordBits < WordBits && 0 <= (i % WordBits).toInt && (i % WordBits).toInt < WordBits
  }

  /** For a non-negative index, the Int word and bit index computations agree with the BigInt ones, and the shift
    * and mask that the executable code uses instead of a division (R-PERF-03) compute the same indexes. */
  @ghost @opaque @inlineOnce
  def lemmaIntBitIndex(i: Int): Unit = {
    require(i >= 0)
  }.ensuring(_ =>
    BigInt(i / WordBits) == BigInt(i) / WordBits && BigInt(i % WordBits) == BigInt(i) % WordBits && (BigInt(i) / WordBits).toInt == i / WordBits && (BigInt(i) % WordBits).toInt == i % WordBits &&
    (i >>> WordShift) == i / WordBits && (i & BitMask) == i % WordBits
  )

  /** Word i >>> WordShift of an array of `isize` words, whose list is `words`, holds bit i: it is in bounds, and it is
    * word i / WordBits of the list, where the bit is at i & BitMask. */
  @ghost @opaque @inlineOnce
  def lemmaWordIndex(i: Int, words: List[UInt], isize: Int): Unit = {
    require(0 <= i && BigInt(i) < WordBits * words.size && BigInt(isize) == words.size)
    lemmaIntBitIndex(i)
    lemmaBitIndexInBounds(BigInt(i), words.size)
    Utils.compareIntPreservedByToBigInt(i >>> WordShift, isize)
  }.ensuring(_ =>
    0 <= (i >>> WordShift) && (i >>> WordShift) < isize && BigInt(i >>> WordShift) == BigInt(i) / WordBits &&
    (i & BitMask) == (BigInt(i) % WordBits).toInt && bitIndexInBounds(BigInt(i), words.size)
  )

  @ghost @opaque @inlineOnce
  def lemmaBitIndexInBounds(i: BigInt, length: BigInt): Unit = {
    require(0 <= i && i < WordBits * length)
    assert(0 <= i / WordBits && i / WordBits < length)
    Utils.lemmaToIntBigIntConversionBothDirections(i % WordBits, WordBits)
    Utils.lemmaToIntBigIntConversionBothDirections(i % WordBits, 0)
  }.ensuring(_ => bitIndexInBounds(i, length))

  /** Replacing the word holding bit i by newWord, i.e., that word with bit i set to v, changes bit i only. */
  @ghost @opaque @inlineOnce
  def lemmaUpdatedBit(words: List[UInt], i: BigInt, v: Boolean, newWord: UInt, j: BigInt): Unit = {
    require(bitIndexInBounds(i, words.size) && bitIndexInBounds(j, words.size))
    require(newWord == (if (v) words(i / WordBits) | (Msb >>> (i % WordBits).toInt.toUInt) else words(i / WordBits) & ~(Msb >>> (i % WordBits).toInt.toUInt)))
    lemmaSetBit(words(i / WordBits), (i % WordBits).toInt, (j % WordBits).toInt, v)
    lemmaUpdatedApply(words, i / WordBits, newWord, j / WordBits)
    Utils.compareBigIntPreservedByToInt(j % WordBits, i % WordBits)
    assert((j == i) == (j / WordBits == i / WordBits && j % WordBits == i % WordBits))
  }.ensuring(_ =>
    ((words.updated(i / WordBits, newWord)(j / WordBits) & (Msb >>> (j % WordBits).toInt.toUInt)) != 0.toUInt) ==
      (if (j == i) v else (words(j / WordBits) & (Msb >>> (j % WordBits).toInt.toUInt)) != 0.toUInt)
  )

  /** Setting bit i of the words to v in the word holding it, i.e., replacing that word by newWord, updates the bits at i only. */
  @ghost @opaque @inlineOnce
  def lemmaBitsFromUpdated(words: List[UInt], from: BigInt, _size: BigInt, i: BigInt, v: Boolean, newWord: UInt): Unit = {
    require(0 <= from && from <= _size && _size <= WordBits * words.size)
    require(0 <= i && i < _size && bitIndexInBounds(i, words.size))
    require(newWord == (if (v) words(i / WordBits) | (Msb >>> (i % WordBits).toInt.toUInt) else words(i / WordBits) & ~(Msb >>> (i % WordBits).toInt.toUInt)))
    decreases(_size - from)
    if (from < _size) {
      lemmaBitIndexInBounds(from, words.size)
      lemmaUpdatedBit(words, i, v, newWord, from)
      lemmaBitsFromUpdated(words, from + 1, _size, i, v, newWord)
      val newWords = words.updated(i / WordBits, newWord)
      val h = bitAt(words, from)
      val t = bitsFrom(words, from + 1, _size)
      val newT = bitsFrom(newWords, from + 1, _size)
      assert(bitAt(newWords, from) == (if (from == i) v else h))
      assert(bitsFrom(words, from, _size) == Cons(h, t))
      assert(bitsFrom(newWords, from, _size) == Cons(bitAt(newWords, from), newT))
      if (from < i) {
        assert(newT == t.updated(i - from - 1, v))
        assert(Cons(h, t).updated(i - from, v) == Cons(h, t.updated(i - from - 1, v)))
      } else if (from == i) {
        assert(newT == t)
        assert(Cons(h, t).updated(i - from, v) == Cons(v, t))
      } else {
        assert(newT == t)
      }
    }
  }.ensuring(_ =>
    bitsFrom(words.updated(i / WordBits, newWord), from, _size) ==
      (if (from <= i) bitsFrom(words, from, _size).updated(i - from, v) else bitsFrom(words, from, _size))
  )
}
