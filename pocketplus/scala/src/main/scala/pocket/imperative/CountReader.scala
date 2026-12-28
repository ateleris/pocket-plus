package pocket.imperative

import datastructure.Utils.{additionIntPreservedByToBigInt, compareIntPreservedByToBigInt, subtractionIntPreservedByToBigInt}
import datastructure.arrays.BitArray
import pocket.ListLemmas.{lemmaDropCons, lemmaDropDrop}
import pocket.PocketExecSpecLemmas.lemmaShiftIsPow2
import pocket.PocketImperative.{Errors, Witnesses, lemmaWidth}
import pocket.specification.RunLengthEncDec.{countDecode, countDecodePrefix, countDecodeSize, decode5Bits, decodeNBits, numberOfLeadingZeros, pow2}
import scala.annotation.tailrec
import stainless.annotation.{ghost, inlineOnce, opaque}
import stainless.collection.{Cons, List, ListSpecs, Nil}
import stainless.lang.{BigInt, StaticChecks, decreases, ghost => ghostExpr, requireWitness, unfold}
import stainless.lang.StaticChecks.Ensuring

/** Fixed-width fields and COUNT prefixes (blue book 5.2.2) read in place, most significant bit first. */
object CountReader {
  @ghost @opaque @inlineOnce
  private def lemmaFieldBounds(size: Int, pos: Int, n: Int): Unit = {
    require(1 <= n && n <= 26 && size >= 0 && 0 <= pos && pos <= size - n)
    compareIntPreservedByToBigInt(n, 1)
    compareIntPreservedByToBigInt(n, 26)
    compareIntPreservedByToBigInt(size, 0)
    compareIntPreservedByToBigInt(pos, 0)
    compareIntPreservedByToBigInt(pos, size - n)
    subtractionIntPreservedByToBigInt(size, n)
  }.ensuring(_ => 1 <= BigInt(n) && BigInt(n) <= 26 && 0 <= BigInt(pos) &&
    BigInt(pos) + BigInt(n) <= BigInt(size))

  /** The head contributes 2^(n-1) when set. The suffix is an unsigned field of its own. */
  @ghost @opaque @inlineOnce
  private def lemmaDecodeHead(b: Boolean, tail: List[Boolean], n: Int): Unit = {
    require(1 <= n && n <= 26 && tail.size == BigInt(n) - 1)
    val l = Cons(b, tail)
    subtractionIntPreservedByToBigInt(n, 1)
    lemmaShiftIsPow2(n - 1)
    unfold(decodeNBits(l))
    unfold(decodeNBits(l, pow2(l.size - 1)))
    if n > 1 then unfold(decodeNBits(tail))
  }.ensuring(_ => decodeNBits(Cons(b, tail)) ==
    (if b then BigInt(1 << (n - 1)) else BigInt(0)) + (if n == 1 then BigInt(0) else decodeNBits(tail)))

  @tailrec
  @opaque @inlineOnce
  private def readFrom(packet: BitArray, pos: Int, n: Int, acc: Int): Int = {
    StaticChecks.require(packet.valid)
    require(1 <= n && n <= 26 && 0 <= pos && pos <= packet.size - n)
    require(0 <= acc && acc <= 67108864 - (1 << n))
    StaticChecks.require((acc & ((1 << n) - 1)) == 0)
    requireWitness(readFrom(Witnesses.bits(8), 0, 4, 0))
    decreases(n)
    val weight = 1 << (n - 1)
    // Eva loses the relation between pos and n when it merges loop iterations.
    val bit = pos < packet.size && packet(pos)
    ghostExpr {
      lemmaWidth(packet, packet.size)
      lemmaFieldBounds(packet.size, pos, n)
      assert((1 << n) == weight + weight)
      lemmaDropCons(packet.toList, BigInt(pos))
      val tail = packet.toList.drop(BigInt(pos) + 1).take(BigInt(n) - 1)
      assert(packet.toList.drop(BigInt(pos)).take(BigInt(n)) == Cons(bit, tail))
      lemmaDecodeHead(bit, tail, n)
      additionIntPreservedByToBigInt(acc, weight)
    }
    // Each position is filled only once, so setting this bit is equivalent to adding its weight.
    val next = if bit then acc | weight else acc
    ghostExpr(assert(next == (if bit then acc + weight else acc)))
    if n <= 1 || pos >= packet.size - 1 then next
    else {
      ghostExpr {
        additionIntPreservedByToBigInt(pos, 1)
        subtractionIntPreservedByToBigInt(n, 1)
      }
      readFrom(packet, pos + 1, n - 1, next)
    }
  }.ensuring(res => 0 <= res && res <= 67108863 &&
    BigInt(res) == BigInt(acc) + decodeNBits(packet.toList.drop(BigInt(pos)).take(BigInt(n))))

  @opaque @inlineOnce
  def readBits(packet: BitArray, pos: Int, n: Int): Int = {
    StaticChecks.require(packet.valid)
    require(1 <= n && n <= 26 && 0 <= pos && pos <= packet.size - n)
    requireWitness(readBits(Witnesses.bits(8), 0, 4))
    ghostExpr {
      lemmaWidth(packet, packet.size)
      lemmaFieldBounds(packet.size, pos, n)
    }
    val value = readFrom(packet, pos, n, 0)
    ghostExpr {
      if n == 4 then {
        lemmaShiftIsPow2(4)
        compareIntPreservedByToBigInt(value, 15)
      }
    }
    value
  }.ensuring(res => 0 <= res && res <= 67108863 && (n != 4 || res <= 15) &&
    BigInt(res) == decodeNBits(packet.toList.drop(BigInt(pos)).take(BigInt(n))))

  @ghost @inlineOnce @opaque
  private def lemmaNextBit(packet: BitArray, pos: Int): Unit = {
    require(packet.valid && 0 <= pos && pos < packet.size)
    requireWitness(lemmaNextBit(Witnesses.bits(8), 0))
    lemmaWidth(packet, packet.size)
    compareIntPreservedByToBigInt(pos, 0)
    compareIntPreservedByToBigInt(pos, packet.size)
    additionIntPreservedByToBigInt(pos, 1)
    lemmaDropCons(packet.toList, BigInt(pos))
  }.ensuring(_ => packet.toList.drop(BigInt(pos)) == Cons(packet(pos), packet.toList.drop(BigInt(pos + 1))))

  @ghost @inlineOnce @opaque
  private def lemmaZeroHead(tail: List[Boolean]): Unit = {
    unfold(numberOfLeadingZeros(Cons(false, tail)))
    unfold(numberOfLeadingZeros(tail))
  }.ensuring(_ => numberOfLeadingZeros(Cons(false, tail)) == 1 + numberOfLeadingZeros(tail))

  /** Eleven leading zeros already make a long COUNT invalid. */
  @tailrec
  @inlineOnce @opaque
  private def leadingZeros(packet: BitArray, pos: Int, seen: Int): Int = {
    StaticChecks.require(packet.valid)
    require(0 <= pos && pos <= packet.size && 0 <= seen && seen <= 11)
    requireWitness(leadingZeros(Witnesses.bits(8), 0, 0))
    decreases(11 - seen)
    ghostExpr {
      lemmaWidth(packet, packet.size)
      compareIntPreservedByToBigInt(seen, 11)
      if pos < packet.size then lemmaNextBit(packet, pos)
    }
    if seen >= 11 then 11
    else if pos >= packet.size then {
      ghostExpr {
        lemmaWidth(packet, pos)
        assert(packet.toList.drop(BigInt(pos)).size == 0)
      }
      seen
    } else if packet(pos) then {
      ghostExpr(unfold(numberOfLeadingZeros(packet.toList.drop(BigInt(pos)))))
      seen
    } else {
      ghostExpr {
        lemmaZeroHead(packet.toList.drop(BigInt(pos + 1)))
        additionIntPreservedByToBigInt(seen, 1)
      }
      leadingZeros(packet, pos + 1, seen + 1)
    }
  }.ensuring(res => {
    val total = BigInt(seen) + numberOfLeadingZeros(packet.toList.drop(BigInt(pos)))
    seen <= res && res <= 11 && BigInt(res) == (if total > 10 then BigInt(11) else total)
  })

  @ghost @inlineOnce @opaque
  private def lemmaTruncatedMarker(bits: List[Boolean]): Unit = {
    require(1 <= bits.size && bits.size < 3 && bits.head)
    unfold(countDecodeSize(bits))
  }.ensuring(_ => countDecodeSize(bits) == -1)

  /** The marker gives 1 or 8 bits directly. After 111, z leading zeros select 6 + 2z payload bits. */
  @inlineOnce @opaque
  private def declaredSize(packet: BitArray, pos: Int): Int = {
    StaticChecks.require(packet.valid)
    require(0 <= pos && pos < packet.size)
    requireWitness(declaredSize(Witnesses.bits(8), 0))
    @ghost val room = packet.size - pos
    ghostExpr {
      lemmaWidth(packet, packet.size)
      compareIntPreservedByToBigInt(pos, 0)
      compareIntPreservedByToBigInt(pos, packet.size)
      subtractionIntPreservedByToBigInt(packet.size, pos)
      compareIntPreservedByToBigInt(room, 3)
      lemmaNextBit(packet, pos)
      if room >= 3 then {
        lemmaNextBit(packet, pos + 1)
        lemmaNextBit(packet, pos + 2)
      }
      unfold(countDecodeSize(packet.toList.drop(BigInt(pos))))
    }
    if !packet(pos) then 1
    else if pos > packet.size - 3 then {
      ghostExpr {
        val bits = packet.toList.drop(BigInt(pos))
        assert(bits.size == BigInt(room))
        lemmaTruncatedMarker(bits)
      }
      -1
    } else if !packet(pos + 1) then -1
    else if !packet(pos + 2) then 8
    else {
      val zeros = leadingZeros(packet, pos + 3, 0)
      ghostExpr {
        compareIntPreservedByToBigInt(zeros, 10)
        additionIntPreservedByToBigInt(zeros, zeros)
        additionIntPreservedByToBigInt(9, zeros + zeros)
      }
      if zeros > 10 then -1 else 9 + zeros + zeros
    }
  }.ensuring(res => (res == -1 || (1 <= res && res <= 29)) &&
    BigInt(res) == countDecodeSize(packet.toList.drop(BigInt(pos))))

  /** Return the encoded length only when the entire COUNT fits in the packet. */
  @opaque @inlineOnce
  def countSize(packet: BitArray, pos: Int): Int = {
    StaticChecks.require(packet.valid)
    require(0 <= pos && pos <= packet.size)
    requireWitness(countSize(Witnesses.bits(8), 0))
    ghostExpr {
      lemmaWidth(packet, packet.size)
      compareIntPreservedByToBigInt(pos, 0)
      compareIntPreservedByToBigInt(pos, packet.size)
      subtractionIntPreservedByToBigInt(packet.size, pos)
    }
    if pos >= packet.size then Errors.ErrMalformed
    else {
      val n = declaredSize(packet, pos)
      ghostExpr {
        compareIntPreservedByToBigInt(n, 1)
        compareIntPreservedByToBigInt(n, 29)
        compareIntPreservedByToBigInt(n, packet.size - pos)
      }
      if n < 1 || n > packet.size - pos then Errors.ErrMalformed
      else {
        ghostExpr(lemmaCountFields(packet.toList.drop(BigInt(pos)), BigInt(n)))
        n
      }
    }
  }.ensuring(res => {
    val bits = packet.toList.drop(BigInt(pos))
    if bits.size < 1 || countDecodeSize(bits) <= 0 || countDecodeSize(bits) > bits.size then res == Errors.ErrMalformed
    else !bits.isEmpty && 1 <= res && res <= 29 && res <= packet.size - pos && BigInt(res) == countDecodeSize(bits) &&
      countDecodePrefix(bits)._2 == bits.drop(BigInt(res))
  })

  @ghost @opaque @inlineOnce
  private def lemmaDecodeFive(l: List[Boolean]): Unit = {
    require(l.size == 5)
    lemmaDecodeHead(l.head, l.tail, 5)
    lemmaDecodeHead(l.tail.head, l.tail.tail, 4)
    lemmaDecodeHead(l.tail.tail.head, l.tail.tail.tail, 3)
    lemmaDecodeHead(l.tail.tail.tail.head, l.tail.tail.tail.tail, 2)
    lemmaDecodeHead(l.tail.tail.tail.tail.head, Nil[Boolean](), 1)
  }.ensuring(_ => decode5Bits(l) == decodeNBits(l))

  /** Peel a complete COUNT, keeping the suffix for the next symbol. */
  @ghost @opaque @inlineOnce
  private def lemmaCountFields(bits: List[Boolean], n: BigInt): Unit = {
    require(1 <= n && n <= 29 && n <= bits.size && n == countDecodeSize(bits))
    val (code, rest) = bits.splitAtIndex(n)
    ListSpecs.appendTakeDrop(code, rest, n)
    assert(code == bits.take(n) && rest == bits.drop(n))
    unfold(countDecodeSize(bits))
    unfold(countDecodePrefix(bits))
    unfold(countDecode(code))
    bits match {
      case Cons(false, _) => ()
      case Cons(true, Cons(true, Cons(false, tail))) =>
        assert(n == 8)
        lemmaDecodeFive(tail.take(5))
      case Cons(true, Cons(true, Cons(true, tail))) =>
        assert(n >= 9)
      case _ => assert(false)
    }
  }.ensuring(_ => (n == 1 || n >= 8) &&
    countDecodePrefix(bits)._2 == bits.drop(n) &&
    countDecodePrefix(bits)._1 == (if n == 1 then BigInt(1) else decodeNBits(bits.drop(3).take(n - 3)) + 2))

  /** A count is either the single bit 0 or the unsigned value following 110 or 111 plus two. */
  @opaque @inlineOnce
  def readCountKnownSize(packet: BitArray, pos: Int, n: Int): Int = {
    StaticChecks.require(packet.valid)
    require(0 <= pos && 1 <= n && n <= 29 && n <= packet.size - pos)
    StaticChecks.require(packet.toList.drop(BigInt(pos)).size >= 1 && BigInt(n) == countDecodeSize(packet.toList.drop(BigInt(pos))))
    requireWitness(readCountKnownSize(Witnesses.bits(8), 0, 1))
    ghostExpr {
      lemmaWidth(packet, packet.size)
      compareIntPreservedByToBigInt(pos, 0)
      compareIntPreservedByToBigInt(n, 1)
      compareIntPreservedByToBigInt(n, 29)
      compareIntPreservedByToBigInt(n, packet.size - pos)
      subtractionIntPreservedByToBigInt(packet.size, pos)
      lemmaCountFields(packet.toList.drop(BigInt(pos)), BigInt(n))
    }
    if n == 1 then 1
    else {
      ghostExpr {
        compareIntPreservedByToBigInt(n, 8)
        additionIntPreservedByToBigInt(pos, 3)
        subtractionIntPreservedByToBigInt(n, 3)
        lemmaDropDrop(packet.toList, BigInt(pos), 3)
      }
      val value = readBits(packet, pos + 3, n - 3)
      ghostExpr(additionIntPreservedByToBigInt(value, 2))
      // A COUNT carries at most 26 payload bits. Keep the bound visible to Eva.
      (value & 0x03ffffff) + 2
    }
  }.ensuring(res => 1 <= res && res <= 67108865 &&
    BigInt(res) == countDecodePrefix(packet.toList.drop(BigInt(pos)))._1)

  @opaque @inlineOnce
  def readCount(packet: BitArray, pos: Int): Int = {
    StaticChecks.require(packet.valid)
    require(0 <= pos && pos <= packet.size)
    requireWitness(readCount(Witnesses.bits(8), 0))
    val n = countSize(packet, pos)
    if n < 0 then Errors.ErrMalformed else readCountKnownSize(packet, pos, n)
  }.ensuring(res => {
    val bits = packet.toList.drop(BigInt(pos))
    if bits.size < 1 || countDecodeSize(bits) <= 0 || countDecodeSize(bits) > bits.size ||
       countDecodePrefix(bits)._1 <= 0 then res == Errors.ErrMalformed
    else 1 <= res && res <= 67108865 && BigInt(res) == countDecodePrefix(bits)._1
  })
}
