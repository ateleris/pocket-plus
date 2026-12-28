package pocket.refinement2

import datastructure.Utils
import datastructure.arrays.BitArray
import pocket.ListLemmas.{lemmaAppendCons, lemmaDropCons, lemmaUpdatedTakeSnoc}
import pocket.PocketImperative.{Errors, Layout, lemmaWidth}
import pocket.PocketImperative.Witnesses.bits
import pocket.specification.BitVectors.{equalWhereSelectIsZero, hammingWeight, not, or}
import pocket.specification.RoundTripProof.{lemmaEqualWhereSelectIsZeroReverse, lemmaNotReverseNotReverse}
import pocket.specification.RunLengthEncDec.{bitExtractionFunction, bitInsertionFunction, lemmaBitInsertionExtraction}
import scala.annotation.tailrec
import stainless.annotation.{ghost, inlineOnce, opaque, pure}
import stainless.collection.{Cons, List, ListSpecs, Nil}
import stainless.lang.{BigInt, StaticChecks, decreases, ghost => ghostExpr, old, requireWitness, unfold}
import stainless.lang.StaticChecks.Ensuring
import stainless.proof.check

/** Inverse of the encoder's two extraction scans. Input bits go from right to left.
  * The mask is reversed and complemented in the specification, so the y_t bits go
  * from left to right and each selected position receives the complement. */
object Insertion {
  @ghost @opaque @inlineOnce
  private def lemmaWeightSnoc(xs: List[Boolean], b: Boolean): Unit = {
    decreases(xs)
    xs match {
      case Cons(_, tl) => lemmaWeightSnoc(tl, b)
      case Nil() => ()
    }
  }.ensuring(_ => hammingWeight(xs ++ List(b)) == hammingWeight(xs) + (if b then BigInt(1) else BigInt(0)))

  @ghost @opaque @inlineOnce
  private def lemmaWeightReverse(xs: List[Boolean]): Unit = {
    decreases(xs)
    xs match {
      case Cons(h, tl) =>
        lemmaWeightReverse(tl)
        lemmaWeightSnoc(tl.reverse, h)
      case Nil() => ()
    }
  }.ensuring(_ => hammingWeight(xs.reverse) == hammingWeight(xs))

  /** In scan order the next selected bit always comes from the head of bits.
    * When the mask field omits y_t, all its selected bits are implicitly zero. */
  @ghost @pure @opaque
  private def expand(base: List[Boolean], selector: List[Boolean], bits: List[Boolean], read: Boolean): List[Boolean] = {
    require(base.size == selector.size)
    decreases(selector)
    if selector.isEmpty then Nil[Boolean]()
    else {
      val consume = selector.head && read
      val bit = if selector.head then read && bits.nonEmpty && bits.head else base.head
      Cons(bit, expand(base.tail, selector.tail, if consume then bits.drop(1) else bits, read))
    }
  }.ensuring(res => res.size == base.size)

  /** Re-extraction recovers the transmitted bits. The unselected bits still agree with base. */
  @ghost @opaque @inlineOnce
  private def lemmaExpand(base: List[Boolean], selector: List[Boolean], bits: List[Boolean], read: Boolean): Unit = {
    require(base.size == selector.size && (!read || hammingWeight(selector) <= bits.size))
    decreases(selector)
    unfold(expand(base, selector, bits, read))
    if selector.nonEmpty then {
      val remaining = if selector.head && read then bits.drop(1) else bits
      val bit = if selector.head then read && bits.nonEmpty && bits.head else base.head
      val tail = expand(base.tail, selector.tail, remaining, read)
      lemmaExpand(base.tail, selector.tail, remaining, read)
      Extraction.lemmaExtractSnoc(tail.reverse, selector.tail.reverse, bit, selector.head)
    }
  }.ensuring(_ => {
    val expanded = expand(base, selector, bits, read)
    val w = hammingWeight(selector)
    equalWhereSelectIsZero(expanded, base, selector) &&
      bitExtractionFunction(expanded.reverse, selector.reverse) ==
        (if read then bits.take(w) else List.fill(w)(false))
  })

  @ghost @opaque @inlineOnce
  private def lemmaInsertion(base: List[Boolean], selector: List[Boolean], bits: List[Boolean], read: Boolean): Unit = {
    require(base.size == selector.size && (!read || hammingWeight(selector) <= bits.size))
    val expanded = expand(base, selector, bits, read)
    lemmaWeightReverse(selector)
    lemmaExpand(base, selector, bits, read)
    lemmaEqualWhereSelectIsZeroReverse(expanded, base, selector)
    lemmaBitInsertionExtraction(expanded.reverse, base.reverse, selector.reverse)
  }.ensuring(_ => {
    val w = hammingWeight(selector)
    val extracted = if read then bits.take(w) else List.fill(w)(false)
    hammingWeight(selector.reverse) == w &&
      bitInsertionFunction(base.reverse, selector.reverse, extracted) == expand(base, selector, bits, read).reverse
  })

  /** The same index i in the scan corresponds to i in the mask or F - 1 - i in the input. */
  @ghost @pure @inline
  private def orient(bits: List[Boolean], forMask: Boolean): List[Boolean] =
    if forMask then not(bits) else bits.reverse

  @ghost @pure @inline
  private def select(mask: List[Boolean], x: List[Boolean], includeX: Boolean, forMask: Boolean): List[Boolean] = {
    require(mask.size == x.size)
    if forMask then x else (if includeX then or(x, mask) else mask).reverse
  }

  @ghost @opaque @inlineOnce
  private def lemmaNotAt(xs: List[Boolean], i: BigInt, bit: Boolean): Unit = {
    require(0 <= i && i < xs.size)
    decreases(i)
    if i > 0 then lemmaNotAt(xs.tail, i - 1, bit)
  }.ensuring(_ => not(xs)(i) == !xs(i) && not(xs.updated(i, bit)) == not(xs).updated(i, !bit))

  @ghost @opaque @inlineOnce
  private def lemmaReverseAt(xs: List[Boolean], i: BigInt, bit: Boolean): Unit = {
    require(0 <= i && i < xs.size)
    decreases(i)
    val j = xs.size - 1 - i
    ListSpecs.reverseIndex(xs, i)
    ListSpecs.reverseIndex(xs, j)
    assert(xs.reverse(j) == xs(i))
    assert(xs.reverse == xs.tail.reverse ++ List(xs.head))
    ListSpecs.appendUpdate(xs.tail.reverse, List(xs.head), j, bit)
    if i > 0 then {
      lemmaReverseAt(xs.tail, i - 1, bit)
      assert(xs.reverse.updated(j, bit) == xs.tail.reverse.updated(j, bit) ++ List(xs.head))
    } else {
      assert(xs.reverse.updated(j, bit) == xs.tail.reverse ++ List(bit))
    }
  }.ensuring(_ => xs.reverse(xs.size - 1 - i) == xs(i) &&
    xs.updated(i, bit).reverse == xs.reverse.updated(xs.size - 1 - i, bit))

  @ghost @opaque @inlineOnce
  private def lemmaAt(base: List[Boolean], mask: List[Boolean], x: List[Boolean], includeX: Boolean,
                      forMask: Boolean, i: BigInt, j: BigInt): Unit = {
    require(base.size == mask.size && base.size == x.size)
    require(0 <= i && i < base.size && j == (if forMask then i else base.size - 1 - i))
    if forMask then lemmaNotAt(base, j, false)
    else {
      lemmaReverseAt(base, j, false)
      if includeX then Extraction.lemmaOrAt(x, mask, j)
      lemmaReverseAt(if includeX then or(x, mask) else mask, j, false)
    }
  }.ensuring(_ => orient(base, forMask)(i) == (base(j) != forMask) &&
    select(mask, x, includeX, forMask)(i) == (if forMask then x(j) else mask(j) || (includeX && x(j))))

  @ghost @opaque @inlineOnce
  private def lemmaOrientedUpdate(out: List[Boolean], forMask: Boolean, i: BigInt, j: BigInt, value: Boolean): Unit = {
    require(0 <= i && i < out.size && j == (if forMask then i else out.size - 1 - i))
    if forMask then lemmaNotAt(out, j, value)
    else lemmaReverseAt(out, j, value)
  }.ensuring(_ => orient(out.updated(j, value), forMask) == orient(out, forMask).updated(i, value != forMask))

  /** Absolute cursor required to finish the scan, also defined for short packets. */
  @ghost @pure @opaque
  private def endAt(selector: List[Boolean], read: Boolean, i: BigInt, pos: BigInt): BigInt =
    if read then pos + hammingWeight(selector.drop(i)) else pos

  /** Keep the prefix already written and fill the rest from the unread packet. */
  @ghost @pure @opaque
  private def finish(base: List[Boolean], selector: List[Boolean], packet: List[Boolean],
                     out: List[Boolean], read: Boolean, i: BigInt, pos: BigInt): List[Boolean] = {
    require(base.size == selector.size)
    out.take(i) ++ expand(base.drop(i), selector.drop(i), packet.drop(pos), read)
  }

  @ghost @opaque @inlineOnce
  private def lemmaAlreadyDone(base: List[Boolean], selector: List[Boolean], packet: List[Boolean],
                               out: List[Boolean], read: Boolean, i: BigInt, pos: BigInt): Unit = {
    require(base.size == selector.size && out.size == base.size && i == out.size)
    unfold(endAt(selector, read, i, pos))
    unfold(finish(base, selector, packet, out, read, i, pos))
    ListSpecs.appendTakeDrop(out, Nil[Boolean](), i)
    ListSpecs.rightUnitAppend(out)
    ()
  }.ensuring(_ => endAt(selector, read, i, pos) == pos && finish(base, selector, packet, out, read, i, pos) == out)

  @ghost @opaque @inlineOnce
  private def lemmaShort(selector: List[Boolean], i: BigInt, pos: BigInt): Unit = {
    require(0 <= i && i < selector.size && selector(i))
    lemmaDropCons(selector, i)
    unfold(endAt(selector, true, i, pos))
  }.ensuring(_ => endAt(selector, true, i, pos) > pos)

  @ghost @opaque @inlineOnce
  private def lemmaStep(base: List[Boolean], selector: List[Boolean], packet: List[Boolean],
                        out: List[Boolean], read: Boolean, i: BigInt, pos: BigInt, next: BigInt, bit: Boolean): Unit = {
    require(base.size == selector.size && out.size == base.size && 0 <= i && i < base.size)
    require(0 <= pos && pos <= packet.size && (!(selector(i) && read) || pos < packet.size))
    require(next == (if selector(i) && read then pos + 1 else pos))
    require(bit == (if selector(i) then read && packet(pos) else base(i)))
    lemmaDropCons(base, i)
    lemmaDropCons(selector, i)
    if selector(i) && read then lemmaDropCons(packet, pos)
    unfold(endAt(selector, read, i, pos))
    unfold(endAt(selector, read, i + 1, next))
    unfold(finish(base, selector, packet, out, read, i, pos))
    unfold(finish(base, selector, packet, out.updated(i, bit), read, i + 1, next))
    unfold(expand(base.drop(i), selector.drop(i), packet.drop(pos), read))
    lemmaUpdatedTakeSnoc(out, i, bit)
    lemmaAppendCons(out.take(i), bit, expand(base.drop(i + 1), selector.drop(i + 1), packet.drop(next), read))
  }.ensuring(_ => endAt(selector, read, i, pos) == endAt(selector, read, i + 1, next) &&
    finish(base, selector, packet, out, read, i, pos) ==
      finish(base, selector, packet, out.updated(i, bit), read, i + 1, next))

  /** Expose the logical bit when the read is behind a short-circuit condition. */
  @ghost @opaque @inlineOnce
  private def lemmaBitAt(xs: BitArray, i: Int): Unit = {
    require(xs.valid && 0 <= i && i < xs.size)
    requireWitness(lemmaBitAt(bits(8), 0))
    Utils.compareIntPreservedByToBigInt(i, 0)
    Utils.compareIntPreservedByToBigInt(i, xs.size)
  }.ensuring(_ => xs(i) == xs.toList(BigInt(i)))

  @tailrec
  @opaque @inlineOnce
  private def readFrom(packet: BitArray, pos: Int, base: BitArray, mask: BitArray, x: BitArray,
                       includeX: Boolean, forMask: Boolean, read: Boolean, out: BitArray, i: Int): Int = {
    StaticChecks.require(packet.valid && base.valid && mask.valid && x.valid && out.valid)
    require(0 <= pos && pos <= packet.size && 0 <= i && i <= base.size)
    require(1 <= base.size && base.size <= Layout.MaxF && mask.size == base.size && x.size == base.size && out.size == base.size)
    requireWitness(readFrom(bits(8), 0, bits(8), bits(8), bits(8), false, false, true, bits(8), 0))
    decreases(base.size - i)
    ghostExpr {
      lemmaWidth(base, base.size)
      lemmaWidth(mask, base.size)
      lemmaWidth(x, base.size)
      lemmaWidth(out, base.size)
      lemmaWidth(packet, packet.size)
      Utils.compareIntPreservedByToBigInt(i, 0)
      Utils.compareIntPreservedByToBigInt(i, base.size)
      Utils.compareIntPreservedByToBigInt(pos, 0)
      Utils.compareIntPreservedByToBigInt(pos, packet.size)
    }
    @ghost val source = orient(base.toList, forMask)
    @ghost val selector = select(mask.toList, x.toList, includeX, forMask)
    @ghost val before = orient(out.toList, forMask)
    if i >= base.size then {
      ghostExpr(lemmaAlreadyDone(source, selector, packet.toList, before, read, BigInt(i), BigInt(pos)))
      pos
    } else {
      val j = if forMask then i else base.size - 1 - i
      val selected = if forMask then x(j) else mask(j) || (includeX && x(j))
      ghostExpr {
        if !forMask then {
          Utils.subtractionIntPreservedByToBigInt(base.size, 1)
          Utils.subtractionIntPreservedByToBigInt(base.size - 1, i)
        }
        lemmaAt(base.toList, mask.toList, x.toList, includeX, forMask, BigInt(i), BigInt(j))
        check(selected == selector(BigInt(i)))
      }
      // Keep the packet read and cursor increment under the same bounds check.
      val (value, next) =
        if selected && read then {
          if pos >= packet.size then (false, Errors.ErrMalformed)
          else (packet(pos) != forMask, pos + 1)
        } else (if selected then forMask else base(j), pos)
      if next < 0 then {
        ghostExpr(lemmaShort(selector, BigInt(i), BigInt(pos)))
        Errors.ErrMalformed
      } else {
        ghostExpr {
          Utils.additionIntPreservedByToBigInt(i, 1)
          if selected && read then {
            Utils.additionIntPreservedByToBigInt(pos, 1)
            lemmaBitAt(packet, pos)
          } else if !selected then lemmaBitAt(base, j)
          lemmaOrientedUpdate(out.toList, forMask, BigInt(i), BigInt(j), value)
          lemmaStep(source, selector, packet.toList, before, read, BigInt(i), BigInt(pos), BigInt(next), value != forMask)
        }
        out(j) = value
        ghostExpr {
          check(out.valid && out.size == base.size)
          check(orient(out.toList, forMask) == before.updated(BigInt(i), value != forMask))
          check(pos <= next && next <= packet.size)
        }
        readFrom(packet, next, base, mask, x, includeX, forMask, read, out, i + 1)
      }
    }
  }.ensuring(res => {
    val selector = select(mask.toList, x.toList, includeX, forMask)
    val end = endAt(selector, read, BigInt(i), BigInt(pos))
    out.valid && out.size == old(out).size && (
      if end > BigInt(packet.size) then res == Errors.ErrMalformed
      else pos <= res && res <= packet.size && BigInt(res) == end &&
        orient(out.toList, forMask) == finish(orient(base.toList, forMask), selector,
          packet.toList, orient(old(out).toList, forMask), read, BigInt(i), BigInt(pos)))
  })

  @ghost @opaque @inlineOnce
  private def lemmaStart(base: List[Boolean], selector: List[Boolean], packet: List[Boolean],
                         out: List[Boolean], read: Boolean, pos: BigInt): Unit = {
    require(base.size == selector.size && 0 <= pos && pos <= packet.size)
    val bits = packet.drop(pos)
    unfold(endAt(selector, read, 0, pos))
    unfold(finish(base, selector, packet, out, read, 0, pos))
    lemmaWeightReverse(selector)
    if !read || bits.size >= hammingWeight(selector) then {
      lemmaInsertion(base, selector, bits, read)
      assert(finish(base, selector, packet, out, read, 0, pos) == expand(base, selector, bits, read))
    }
  }.ensuring(_ => {
    val bits = packet.drop(pos)
    val w = hammingWeight(selector.reverse)
    val n = if read then w else BigInt(0)
    val end = endAt(selector, read, 0, pos)
    end == pos + n && ((bits.size < n) == (end > packet.size)) &&
      (bits.size < n || finish(base, selector, packet, out, read, 0, pos).reverse ==
        bitInsertionFunction(base.reverse, selector.reverse, if read then bits.take(w) else List.fill(w)(false)))
  })

  @opaque @inlineOnce
  def readInput(packet: BitArray, pos: Int, base: BitArray, mask: BitArray, x: BitArray,
                includeX: Boolean, out: BitArray): Int = {
    StaticChecks.require(packet.valid && base.valid && mask.valid && x.valid && out.valid)
    require(0 <= pos && pos <= packet.size)
    require(1 <= base.size && base.size <= Layout.MaxF && mask.size == base.size && x.size == base.size && out.size == base.size)
    requireWitness(readInput(bits(8), 0, bits(8), bits(8), bits(8), false, bits(8)))
    ghostExpr {
      lemmaWidth(base, base.size)
      lemmaWidth(mask, base.size)
      lemmaWidth(x, base.size)
      lemmaWidth(packet, packet.size)
      Utils.compareIntPreservedByToBigInt(pos, 0)
      Utils.compareIntPreservedByToBigInt(pos, packet.size)
      val selector = if includeX then or(x.toList, mask.toList) else mask.toList
      ListSpecs.reverseReverse(selector)
      ListSpecs.reverseReverse(base.toList)
      lemmaStart(base.toList.reverse, selector.reverse, packet.toList, out.toList.reverse, true, BigInt(pos))
    }
    val end = readFrom(packet, pos, base, mask, x, includeX, false, true, out, 0)
    ghostExpr(ListSpecs.reverseReverse(out.toList))
    end
  }.ensuring(res => {
    val bits = packet.toList.drop(BigInt(pos))
    val selector = if includeX then or(x.toList, mask.toList) else mask.toList
    val n = hammingWeight(selector)
    out.valid && out.size == old(out).size && (
      if bits.size < n then res == Errors.ErrMalformed
      else pos <= res && res <= packet.size && BigInt(res) == BigInt(pos) + n &&
        out.toList == bitInsertionFunction(base.toList, selector, bits.take(n)))
  })

  /** The mask scan uses X_t alone. Supply a distinct vector for the shared scanner's
    * unused mask argument so that all mutable parameters are disjoint. */
  @opaque @inlineOnce
  def readMask(packet: BitArray, pos: Int, base: BitArray, x: BitArray,
               sendY: Boolean, out: BitArray, unused: BitArray): Int = {
    StaticChecks.require(packet.valid && base.valid && x.valid && out.valid && unused.valid && unused.size == base.size)
    require(0 <= pos && pos <= packet.size)
    require(1 <= base.size && base.size <= Layout.MaxF && x.size == base.size && out.size == base.size)
    requireWitness(readMask(bits(8), 0, bits(8), bits(8), true, bits(8), bits(8)))
    ghostExpr {
      lemmaWidth(base, base.size)
      lemmaWidth(x, base.size)
      lemmaWidth(packet, packet.size)
      Utils.compareIntPreservedByToBigInt(pos, 0)
      Utils.compareIntPreservedByToBigInt(pos, packet.size)
      lemmaStart(not(base.toList), x.toList, packet.toList, not(out.toList), sendY, BigInt(pos))
    }
    val end = readFrom(packet, pos, base, unused, x, false, true, sendY, out, 0)
    ghostExpr(lemmaNotReverseNotReverse(out.toList))
    end
  }.ensuring(res => {
    val bits = packet.toList.drop(BigInt(pos))
    val weight = hammingWeight(x.toList.reverse)
    val n = if sendY then weight else BigInt(0)
    out.valid && out.size == old(out).size && (
      if bits.size < n then res == Errors.ErrMalformed
      else pos <= res && res <= packet.size && BigInt(res) == BigInt(pos) + n &&
        out.toList == not(bitInsertionFunction(not(base.toList).reverse, x.toList.reverse,
          if sendY then bits.take(n) else List.fill(weight)(false))).reverse)
  })
}
