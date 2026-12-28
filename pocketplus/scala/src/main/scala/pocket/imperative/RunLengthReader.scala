package pocket.imperative

import scala.annotation.tailrec
import datastructure.Utils.{additionIntPreservedByToBigInt, compareIntPreservedByToBigInt, subtractionIntPreservedByToBigInt}
import datastructure.arrays.BitArray
import pocket.ListLemmas.{lemmaDropCons, lemmaDropDrop}
import pocket.PocketExecSpecLemmas.lemmaZerosThenZero
import pocket.PocketImperative.{Errors, Layout, Witnesses, lemmaWidth}
import pocket.specification.ListUtils
import pocket.specification.RunLengthEncDec.{
  MAX_F, countDecodePrefix, countDecodeSize, lemmaCountDecodeSizeWithoutSuffix,
  runLengthDecode, runLengthEncodingSize
}
import stainless.annotation.{ghost, inlineOnce, opaque, pure}
import stainless.collection.{Cons, List, ListSpecs, Nil}
import stainless.lang.{BigInt, StaticChecks, decreases, ghost => ghostExpr, old, requireWitness, unfold}
import stainless.lang.StaticChecks.Ensuring
import stainless.proof.check

/** Read one run-length field (blue book 5.2.3) into a vector in natural order. */
object RunLengthReader {
  @ghost @inlineOnce @opaque
  private def lemmaReverseZeros(n: BigInt): Unit = {
    require(n >= 0)
    decreases(n)
    if n > 0 then {
      lemmaReverseZeros(n - 1)
      lemmaZerosThenZero(n - 1, Nil[Boolean]())
      ListSpecs.rightUnitAppend(List.fill(n)(false))
    }
  }.ensuring(_ => List.fill(n)(false).reverse == List.fill(n)(false))

  /** Moving backwards by count positions sets one bit. All skipped bits were
    * cleared before the scan and the previously written suffix is unchanged. */
  @ghost @inlineOnce @opaque
  private def lemmaMarkRun(n: BigInt, count: BigInt, suffix: List[Boolean]): Unit = {
    require(1 <= count && count <= n)
    decreases(n)
    if n > count then lemmaMarkRun(n - 1, count, suffix)
  }.ensuring(_ => (List.fill(n)(false) ++ suffix).updated(n - count, true) ==
    List.fill(n - count)(false) ++ Cons(true, List.fill(count - 1)(false) ++ suffix))

  /** The COUNT at the start of a field is the same when the rest of the packet
    * is removed. The suffix of the shortened field is exactly the next prefix. */
  @ghost @inlineOnce @opaque
  private def lemmaCountInPrefix(bits: List[Boolean], width: BigInt, extra: BigInt): Unit = {
    require(!bits.isEmpty && 0 < width && countDecodeSize(bits) == width)
    require(0 <= extra && width + extra <= bits.size)
    val (field, suffix) = bits.splitAtIndex(width + extra)
    lemmaCountDecodeSizeWithoutSuffix(field, suffix)
    val (first, rest) = bits.splitAtIndex(width)
    ListSpecs.appendTakeDrop(first, rest, width + extra)
    ListUtils.lemmaSplitAtIndexConcatSize(first, rest.take(extra), width)
  }.ensuring(_ => countDecodePrefix(bits.take(width + extra)) ==
    (countDecodePrefix(bits)._1, countDecodePrefix(bits)._2.take(extra)))

  /** What the scan must return and leave in out, including the suffix already
    * written. Invalid fields have no required output. */
  @ghost @opaque @pure
  private def expected(bits: List[Boolean], n: BigInt, pos: BigInt, suffix: List[Boolean]): (BigInt, List[Boolean]) = {
    require(0 <= n && n <= MAX_F)
    val size = runLengthEncodingSize(bits, n)
    if size == -1 then (BigInt(-1), Nil[Boolean]())
    else (pos + size, runLengthDecode(bits.take(size), n).reverse ++ suffix)
  }

  /** Once the first COUNT fits, validity depends on the remaining runs.
    * In natural order the new run of zeros and its one follow the remaining runs. */
  @ghost @inlineOnce @opaque
  private def lemmaReadRun(bits: List[Boolean], n: BigInt, width: BigInt, count: BigInt,
                           rest: List[Boolean], pos: BigInt, suffix: List[Boolean]): Unit = {
    require(1 <= count && count <= n && n <= MAX_F)
    require(!bits.isEmpty && 0 < width && width <= bits.size && countDecodeSize(bits) == width)
    require(countDecodePrefix(bits) == (count, rest))
    val extra = runLengthEncodingSize(rest, n - count)
    unfold(runLengthEncodingSize(bits, n))
    unfold(expected(bits, n, pos, suffix))
    unfold(expected(rest, n - count, pos + width, Cons(true, List.fill(count - 1)(false) ++ suffix)))
    if extra != -1 then {
      lemmaCountInPrefix(bits, width, extra)
      val field = bits.take(width + extra)
      assert(field.size > 2)
      unfold(runLengthDecode(field, n))
      val zeros = List.fill(count - 1)(false)
      val decoded = runLengthDecode(rest.take(extra), n - count)
      assert(runLengthDecode(field, n) == zeros ++ Cons(true, decoded))
      lemmaReverseZeros(count - 1)
      ListSpecs.reverseAppend(zeros, Cons(true, decoded))
      ListSpecs.appendAssoc(Cons(true, decoded).reverse, zeros, suffix)
      ListSpecs.appendAssoc(decoded.reverse, List(true), zeros ++ suffix)
    }
  }.ensuring(_ => expected(bits, n, pos, suffix) ==
    expected(rest, n - count, pos + width, Cons(true, List.fill(count - 1)(false) ++ suffix)))

  /** The remaining n bits at the start of out are zero. Each COUNT locates a one
    * counting backwards from n. The terminator leaves the remaining zeros in place. */
  @tailrec @opaque @inlineOnce
  private def readFrom(packet: BitArray, pos: Int, out: BitArray, n: Int, @ghost suffix: List[Boolean]): Int = {
    StaticChecks.require(packet.valid && out.valid)
    require(0 <= pos && pos <= packet.size && 0 <= n && n <= out.size && out.size <= Layout.MaxF)
    StaticChecks.require(out.toList == List.fill(BigInt(n))(false) ++ suffix)
    requireWitness(readFrom(Witnesses.firstBitSet(8), 0, Witnesses.firstBitSet(1), 0, List(true)))
    decreases(n)
    @ghost val bits = packet.toList.drop(BigInt(pos))
    ghostExpr {
      lemmaWidth(packet, packet.size)
      compareIntPreservedByToBigInt(pos, 0)
      compareIntPreservedByToBigInt(pos, packet.size)
      compareIntPreservedByToBigInt(packet.size, Int.MaxValue)
      compareIntPreservedByToBigInt(n, 0)
      compareIntPreservedByToBigInt(n, Layout.MaxF)
      subtractionIntPreservedByToBigInt(packet.size, pos)
      compareIntPreservedByToBigInt(packet.size - pos, 2)
      assert(bits.size == BigInt(packet.size - pos))
      unfold(expected(bits, BigInt(n), BigInt(pos), suffix))
    }
    @ghost val result = expected(bits, BigInt(n), BigInt(pos), suffix)
    if pos > packet.size - 2 then {
      ghostExpr(check(result._1 == -1))
      Errors.ErrMalformed
    } else {
      ghostExpr {
        additionIntPreservedByToBigInt(pos, 1)
        lemmaDropCons(packet.toList, BigInt(pos))
        lemmaDropCons(packet.toList, BigInt(pos) + 1)
        assert(bits == Cons(packet(pos), Cons(packet(pos + 1), packet.toList.drop(BigInt(pos) + 2))))
      }
      if packet(pos) && !packet(pos + 1) then {
        ghostExpr {
          additionIntPreservedByToBigInt(pos, 2)
          lemmaReverseZeros(BigInt(n))
          assert(runLengthEncodingSize(bits, BigInt(n)) == 2)
          assert(runLengthDecode(bits.take(2), BigInt(n)).reverse == List.fill(BigInt(n))(false))
          check(result._1 != -1 && result._1 == BigInt(pos + 2) && result._2 == out.toList)
        }
        pos + 2
      } else {
        val width = CountReader.countSize(packet, pos)
        if width < 0 then {
          ghostExpr(check(result._1 == -1))
          Errors.ErrMalformed
        } else {
          val count = CountReader.readCountKnownSize(packet, pos, width)
          ghostExpr(compareIntPreservedByToBigInt(count, n))
          // Check the destination index directly so Eva retains the bound at the update.
          val remaining = n - count
          if remaining < 0 then {
            ghostExpr(check(result._1 == -1))
            Errors.ErrMalformed
          } else {
            val next = pos + width
            @ghost val length = out.size
            ghostExpr {
              check(pos < next && next <= packet.size && 0 <= remaining && remaining < n)
              compareIntPreservedByToBigInt(count, 1)
              compareIntPreservedByToBigInt(width, 1)
              additionIntPreservedByToBigInt(pos, width)
              subtractionIntPreservedByToBigInt(n, count)
              lemmaDropDrop(packet.toList, BigInt(pos), BigInt(width))
              lemmaReadRun(bits, BigInt(n), BigInt(width), BigInt(count),
                packet.toList.drop(BigInt(next)), BigInt(pos), suffix)
              lemmaMarkRun(BigInt(n), BigInt(count), suffix)
            }
            out(remaining) = true
            @ghost val written = Cons(true, List.fill(BigInt(count) - 1)(false) ++ suffix)
            ghostExpr {
              check(out.valid && out.size == length)
              check(result == expected(packet.toList.drop(BigInt(next)), BigInt(remaining), BigInt(next), written))
            }
            readFrom(packet, next, out, remaining, written)
          }
        }
      }
    }
  }.ensuring(res => out.valid && out.size == old(out).size && {
    val result = expected(packet.toList.drop(BigInt(pos)), BigInt(n), BigInt(pos), suffix)
    if result._1 == -1 then res == Errors.ErrMalformed
    else BigInt(res) == result._1 && out.toList == result._2
  })

  /** Return the position after the terminator or ErrMalformed. On failure out
    * may contain a partial vector. No bits after this field are consumed. */
  @opaque @inlineOnce
  def readRunLengthReversed(packet: BitArray, pos: Int, out: BitArray): Int = {
    StaticChecks.require(packet.valid && out.valid)
    require(0 <= pos && pos <= packet.size && 1 <= out.size && out.size <= Layout.MaxF)
    requireWitness(readRunLengthReversed(Witnesses.firstBitSet(8), 0, Witnesses.bits(8)))
    ghostExpr(lemmaWidth(out, out.size))
    out.clear()
    ghostExpr(ListSpecs.rightUnitAppend(out.toList))
    val end = readFrom(packet, pos, out, out.size, Nil[Boolean]())
    ghostExpr {
      val bits = packet.toList.drop(BigInt(pos))
      val size = runLengthEncodingSize(bits, BigInt(out.size))
      unfold(expected(bits, BigInt(out.size), BigInt(pos), Nil[Boolean]()))
      compareIntPreservedByToBigInt(pos, 0)
      compareIntPreservedByToBigInt(pos, packet.size)
      compareIntPreservedByToBigInt(pos, end)
      compareIntPreservedByToBigInt(end, packet.size)
      if size != -1 then ListSpecs.rightUnitAppend(runLengthDecode(bits.take(size), BigInt(out.size)).reverse)
    }
    end
  }.ensuring(res => out.valid && out.size == old(out).size && {
    val bits = packet.toList.drop(BigInt(pos))
    val size = runLengthEncodingSize(bits, BigInt(out.size))
    if size == -1 then res == Errors.ErrMalformed
    else pos < res && res <= packet.size && BigInt(res) == BigInt(pos) + size &&
      out.toList == runLengthDecode(bits.take(size), BigInt(out.size)).reverse
  })
}
