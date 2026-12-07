package datastructure.arrays

import stainless.lang.{ghost => ghostExpr, *}
import stainless.annotation.*
import stainless.collection.*
import stainless.lang.StaticChecks.*
import stainless.math.Unsigned.*
import datastructure.Utils


/**
  * Represents a bit array, underlined by an array of unsigned 32-bit words (`uint32_t` in the generated C). The specification is given by a list
  * of booleans, `toList`, which is a ghost projection of the content of the array (as `map` in bolts' MutableLongMap), not a stored field.
  * The case class carries the size of the array, as it might not be a multiple of 32. If the size is not a multiple of 32, the last bits of the last word are ignored.
  * Bits are packed MSB first: bit i of the list is bit 31 - i % 32 of word i / 32, i.e., the one selected by the mask Msb >>> (i % 32).
  * The executable code computes these indexes as i >>> WordShift and i & BitMask: divisions only appear in ghost code. The
  * constants are in the companion object.
  * The class has no ghost field: the specification (`toList` and `_size`) is computed from the executable state.
  *
  * @param data
  * @param isize
  */
case class BitArray(private val data: Array[UInt], private var isize: Int) {
  import BitArray.{WordBits, WordShift, BitMask, Msb}

  /** The size as a BigInt, for the specification. */
  @ghost @pure def _size: BigInt = BigInt(isize)

  // Links the size with the actual size of the array.
  @ghost @pure def valid: Boolean = {
    data.length <= Int.MaxValue / WordBits &&
    0 <= _size && _size <= WordBits * BigInt(data.length)
  }

  /** The abstract content of the bit array: its first `_size` bits. */
  @ghost @pure def toList: List[Boolean] = {
    require(valid)
    BitArray.bitsFrom(data, 0, _size)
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
      BitArray.lemmaIntBitIndex(i)
      BitArray.lemmaBitIndexInBounds(BigInt(i), data.length)
      BitArray.lemmaBitsFromApply(data, 0, _size, BigInt(i))
    })
    val word = data(i >>> WordShift)
    (word & (Msb >>> (i & BitMask).toUInt)) != 0.toUInt
  }.ensuring(res => valid && res == toList(BigInt(i)))

  @ghost def apply(ii: BigInt): Boolean = {
    require(valid)
    require(ii >= 0 && ii < _size)
    BitArray.lemmaBitIndexInBounds(ii, data.length)
    BitArray.lemmaBitsFromApply(data, 0, _size, ii)
    val word = data((ii / WordBits).toInt)
    (word & (Msb >>> (ii % WordBits).toInt.toUInt)) != 0.toUInt
  }.ensuring(res => valid && res == toList(ii))

  def update(i: Int, v: Boolean): Unit = {
    require(valid)
    require(i >= 0 && i < size)
    ghostExpr({
      Utils.lemmaConversionBackForth(isize)
      Utils.compareIntPreservedByToBigInt(i, isize)
      Utils.lemmaToIntBigIntConversionBothDirections(_size, i)
      BitArray.lemmaIntBitIndex(i)
      BitArray.lemmaBitIndexInBounds(BigInt(i), data.length)
    })
    @ghost val oldList = toList
    val wordIndex = i >>> WordShift
    val mask = Msb >>> (i & BitMask).toUInt
    val word = data(wordIndex)
    val newWord = if (v) word | mask else word & ~mask
    ghostExpr(BitArray.lemmaBitsFromUpdated(data, 0, _size, BigInt(i), v, newWord))
    data(wordIndex) = newWord
    ghostExpr(assert(toList == oldList.updated(BigInt(i), v)))
  }.ensuring(_ => valid && old(this).toList.updated(BigInt(i), v) == toList)

  @opaque def update(ii: BigInt, v: Boolean): Unit = {
    require(valid)
    require(ii >= 0 && ii < _size)
    val i = ii.toInt
    ghostExpr({
      Utils.lemmaConversionBackForth(isize)
      Utils.compareIntPreservedByToBigInt(i, isize)
      Utils.lemmaToIntBigIntConversionBothDirections(_size, i)
      Utils.lemmaConversionBackForth(ii)
      BitArray.lemmaIntBitIndex(i)
      BitArray.lemmaBitIndexInBounds(ii, data.length)
    })
    @ghost val oldList = toList
    val wordIndex = i >>> WordShift
    val mask = Msb >>> (i & BitMask).toUInt
    val word = data(wordIndex)
    val newWord = if (v) word | mask else word & ~mask
    ghostExpr(BitArray.lemmaBitsFromUpdated(data, 0, _size, ii, v, newWord))
    data(wordIndex) = newWord
    ghostExpr(assert(toList == oldList.updated(ii, v)))
  }.ensuring(_ => valid && old(this).toList.updated(ii, v) == toList)

  /** Zeroes the words from index k on, the k words before it being zero already, so that all the words are zero.
    * GenC compiles the tail call to a jump, so there is no recursion in the generated C. */
  private def clearFrom(k: Int): Unit = {
    require(0 <= k && k <= data.length)
    require(BitArray.allZeroes(data, k))
    decreases(data.length - k)
    if (k < data.length) {
      ghostExpr(BitArray.lemmaAllZeroesUpdated(data, k))
      data(k) = 0.toUInt
      clearFrom(k + 1)
    }
  }.ensuring(_ => BitArray.allZeroes(data, data.length) && data.length == old(this).data.length && isize == old(this).isize)

  /** Sets every bit to zero, a word at a time. The bits of the last word past the size are zeroed as well. */
  def clear(): Unit = {
    require(valid)
    clearFrom(0)
    ghostExpr(BitArray.lemmaBitsFromAllZeroes(data, 0, _size))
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
  /** Bit i of the array, MSB first. */
  @ghost @pure def bitAt(array: Array[UInt], i: BigInt): Boolean = {
    require(0 <= i && i < WordBits * BigInt(array.length))
    lemmaBitIndexInBounds(i, array.length)
    (array((i / WordBits).toInt) & (Msb >>> (i % WordBits).toInt.toUInt)) != 0.toUInt
  }

  /** The bits of the array from index `from` to `_size`, as a list. */
  @ghost @pure def bitsFrom(array: Array[UInt], from: BigInt, _size: BigInt): List[Boolean] = {
    require(0 <= from && from <= _size && _size <= WordBits * BigInt(array.length))
    decreases(_size - from)
    if from == _size then Nil[Boolean]()
    else Cons(bitAt(array, from), bitsFrom(array, from + 1, _size))
  }.ensuring(res => res.size == _size - from)

  @ghost @opaque @inlineOnce
  def lemmaBitsFromApply(array: Array[UInt], from: BigInt, _size: BigInt, i: BigInt): Unit = {
    require(0 <= from && from <= i && i < _size && _size <= WordBits * BigInt(array.length))
    decreases(i - from)
    if (from < i) {
      lemmaBitsFromApply(array, from + 1, _size, i)
    }
  }.ensuring(_ => bitsFrom(array, from, _size)(i - from) == bitAt(array, i))

  /** The first k words of the array are zero: the invariant of `clearFrom`, stated word by word rather than by
    * comparing arrays. */
  @ghost @pure def allZeroes(array: Array[UInt], k: Int): Boolean = {
    require(0 <= k && k <= array.length)
    decreases(k)
    k == 0 || (array(k - 1) == 0.toUInt && allZeroes(array, k - 1))
  }

  /** Setting word j to zero does not change whether the k words before it are zero. */
  @ghost @opaque @inlineOnce
  def lemmaAllZeroesUpdatedAfter(array: Array[UInt], k: Int, j: Int): Unit = {
    require(0 <= k && k <= j && j < array.length)
    decreases(k)
    if (k > 0) {
      lemmaAllZeroesUpdatedAfter(array, k - 1, j)
    }
  }.ensuring(_ => allZeroes(array.updated(j, 0.toUInt), k) == allZeroes(array, k))

  /** Zeroing word k after k zero words gives k + 1 zero words. */
  @ghost @opaque @inlineOnce
  def lemmaAllZeroesUpdated(array: Array[UInt], k: Int): Unit = {
    require(0 <= k && k < array.length && allZeroes(array, k))
    lemmaAllZeroesUpdatedAfter(array, k, k)
  }.ensuring(_ => allZeroes(array.updated(k, 0.toUInt), k + 1))

  /** Each of the first k words, when they are all zero, is zero. */
  @ghost @opaque @inlineOnce
  def lemmaAllZeroesApply(array: Array[UInt], k: Int, j: Int): Unit = {
    require(0 <= j && j < k && k <= array.length && allZeroes(array, k))
    decreases(k)
    if (j < k - 1) {
      lemmaAllZeroesApply(array, k - 1, j)
    }
  }.ensuring(_ => array(j) == 0.toUInt)

  /** The bits of an array whose words are all zero are all false. */
  @ghost @opaque @inlineOnce
  def lemmaBitsFromAllZeroes(array: Array[UInt], from: BigInt, _size: BigInt): Unit = {
    require(0 <= from && from <= _size && _size <= WordBits * BigInt(array.length))
    require(allZeroes(array, array.length))
    decreases(_size - from)
    if (from < _size) {
      lemmaBitIndexInBounds(from, array.length)
      lemmaAllZeroesApply(array, array.length, (from / WordBits).toInt)
      lemmaBitsFromAllZeroes(array, from + 1, _size)
    }
  }.ensuring(_ => bitsFrom(array, from, _size) == List.fill(_size - from)(false))

  /** Setting (v) or clearing (!v) bit b of a word, counting from the MSB, changes bit b only. */
  @ghost @opaque @inlineOnce
  def lemmaSetBit(word: UInt, b: Int, c: Int, v: Boolean): Unit = {
    require(0 <= b && b < WordBits && 0 <= c && c < WordBits)
  }.ensuring(_ =>
    (((if (v) word | (Msb >>> b.toUInt) else word & ~(Msb >>> b.toUInt)) & (Msb >>> c.toUInt)) != 0.toUInt) == (if (b == c) v else (word & (Msb >>> c.toUInt)) != 0.toUInt)
  )

  @ghost @pure @inline def bitIndexInBounds(i: BigInt, length: Int): Boolean = {
    0 <= i / WordBits && i / WordBits < BigInt(length) && 0 <= (i / WordBits).toInt && (i / WordBits).toInt < length &&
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

  @ghost @opaque @inlineOnce
  def lemmaBitIndexInBounds(i: BigInt, length: Int): Unit = {
    require(0 <= i && i < WordBits * BigInt(length))
    assert(0 <= i / WordBits && i / WordBits < BigInt(length))
    Utils.lemmaToIntBigIntConversionBothDirections(i / WordBits, length)
    Utils.lemmaToIntBigIntConversionBothDirections(i / WordBits, 0)
    Utils.lemmaToIntBigIntConversionBothDirections(i % WordBits, WordBits)
    Utils.lemmaToIntBigIntConversionBothDirections(i % WordBits, 0)
  }.ensuring(_ => bitIndexInBounds(i, length))

  /** Replacing the word holding bit i by newWord, i.e., that word with bit i set to v, changes bit i only. */
  @ghost @opaque @inlineOnce
  def lemmaUpdatedBit(array: Array[UInt], i: BigInt, v: Boolean, newWord: UInt, j: BigInt): Unit = {
    require(bitIndexInBounds(i, array.length) && bitIndexInBounds(j, array.length))
    require(newWord == (if (v) array((i / WordBits).toInt) | (Msb >>> (i % WordBits).toInt.toUInt) else array((i / WordBits).toInt) & ~(Msb >>> (i % WordBits).toInt.toUInt)))
    lemmaSetBit(array((i / WordBits).toInt), (i % WordBits).toInt, (j % WordBits).toInt, v)
    Utils.compareBigIntPreservedByToInt(j / WordBits, i / WordBits)
    Utils.compareBigIntPreservedByToInt(j % WordBits, i % WordBits)
    assert((j == i) == (j / WordBits == i / WordBits && j % WordBits == i % WordBits))
  }.ensuring(_ =>
    ((array.updated((i / WordBits).toInt, newWord)((j / WordBits).toInt) & (Msb >>> (j % WordBits).toInt.toUInt)) != 0.toUInt) ==
      (if (j == i) v else (array((j / WordBits).toInt) & (Msb >>> (j % WordBits).toInt.toUInt)) != 0.toUInt)
  )

  /** Setting bit i of the array to v in the word holding it, i.e., replacing that word by newWord, updates the bits at i only. */
  @ghost @opaque @inlineOnce
  def lemmaBitsFromUpdated(array: Array[UInt], from: BigInt, _size: BigInt, i: BigInt, v: Boolean, newWord: UInt): Unit = {
    require(0 <= from && from <= _size && _size <= WordBits * BigInt(array.length))
    require(0 <= i && i < _size && bitIndexInBounds(i, array.length))
    require(newWord == (if (v) array((i / WordBits).toInt) | (Msb >>> (i % WordBits).toInt.toUInt) else array((i / WordBits).toInt) & ~(Msb >>> (i % WordBits).toInt.toUInt)))
    decreases(_size - from)
    if (from < _size) {
      lemmaBitIndexInBounds(from, array.length)
      lemmaUpdatedBit(array, i, v, newWord, from)
      lemmaBitsFromUpdated(array, from + 1, _size, i, v, newWord)
      val newArray = array.updated((i / WordBits).toInt, newWord)
      val h = bitAt(array, from)
      val t = bitsFrom(array, from + 1, _size)
      val newT = bitsFrom(newArray, from + 1, _size)
      assert(bitAt(newArray, from) == (if (from == i) v else h))
      assert(bitsFrom(array, from, _size) == Cons(h, t))
      assert(bitsFrom(newArray, from, _size) == Cons(bitAt(newArray, from), newT))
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
    bitsFrom(array.updated((i / WordBits).toInt, newWord), from, _size) ==
      (if (from <= i) bitsFrom(array, from, _size).updated(i - from, v) else bitsFrom(array, from, _size))
  )
}
