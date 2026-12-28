package pocket.refinement2

import datastructure.Utils
import datastructure.arrays.BitArray
import pocket.ListLemmas.{lemmaAppendCons, lemmaDropCons, lemmaTakeSnoc}
import pocket.PocketImperative.{Errors, Witnesses, lemmaWidth}
import pocket.imperative.RunLengthEncDecMut.{prefix, writeBit, written}
import pocket.specification.BitVectors.{not, or}
import pocket.specification.EncDecUtils.isAllZero
import pocket.specification.RunLengthEncDec.bitExtractionFunction
import scala.annotation.tailrec
import stainless.annotation.{ghost, inlineOnce, opaque, pure}
import stainless.collection.{Cons, List, ListSpecs}
import stainless.lang.{BigInt, StaticChecks, decreases, ghost => ghostExpr, old, requireWitness}
import stainless.lang.StaticChecks.Ensuring

/** BE(a, b) emits the selected bits from last to first. The arguments of BE for y_t
  * are themselves reversed, so we scan forwards for y_t and backwards for u_t. */
object Extraction {
  @ghost @opaque @inlineOnce
  private def lemmaExtractCons(a: List[Boolean], b: List[Boolean], bit: Boolean, selected: Boolean): Unit = {
    require(a.size == b.size)
  }.ensuring(_ => bitExtractionFunction(Cons(bit, a), Cons(selected, b)) ==
    (if selected then bitExtractionFunction(a, b) ++ List(bit) else bitExtractionFunction(a, b)))

  /** Appending one selected bit puts it at the front of the extraction. */
  @ghost @opaque @inlineOnce
  private[refinement2] def lemmaExtractSnoc(a: List[Boolean], b: List[Boolean], bit: Boolean, selected: Boolean): Unit = {
    require(a.size == b.size)
    decreases(a)
    if a.nonEmpty then {
      lemmaExtractCons(a.tail, b.tail, a.head, b.head)
      lemmaExtractCons(a.tail ++ List(bit), b.tail ++ List(selected), a.head, b.head)
      lemmaExtractSnoc(a.tail, b.tail, bit, selected)
    }
  }.ensuring(_ => bitExtractionFunction(a ++ List(bit), b ++ List(selected)) ==
    (if selected then Cons(bit, bitExtractionFunction(a, b)) else bitExtractionFunction(a, b)))

  @ghost @pure
  private def pendingY(mask: List[Boolean], x: List[Boolean], i: BigInt): List[Boolean] = {
    require(mask.size == x.size)
    bitExtractionFunction(not(mask.drop(i)).reverse, x.drop(i).reverse)
  }

  @ghost @opaque @inlineOnce
  private def lemmaPendingY(mask: List[Boolean], x: List[Boolean], i: BigInt): Unit = {
    require(mask.size == x.size && 0 <= i && i < mask.size)
    lemmaDropCons(mask, i)
    lemmaDropCons(x, i)
    lemmaExtractSnoc(not(mask.drop(i + 1)).reverse, x.drop(i + 1).reverse, !mask(i), x(i))
  }.ensuring(_ => pendingY(mask, x, i) ==
    (if x(i) then Cons(!mask(i), pendingY(mask, x, i + 1)) else pendingY(mask, x, i + 1)))

  @tailrec
  private def zeroYFrom(mask: BitArray, x: BitArray, i: Int): Boolean = {
    StaticChecks.require(mask.valid && x.valid && mask.size == x.size)
    require(0 <= i && i <= x.size)
    requireWitness(zeroYFrom(Witnesses.bits(8), Witnesses.bits(8), 0))
    decreases(x.size - i)
    ghostExpr {
      lemmaWidth(mask, x.size)
      lemmaWidth(x, x.size)
      Utils.compareIntPreservedByToBigInt(i, 0)
      Utils.compareIntPreservedByToBigInt(i, x.size)
    }
    if i >= x.size then true
    else {
      ghostExpr {
        Utils.additionIntPreservedByToBigInt(i, 1)
        lemmaPendingY(mask.toList, x.toList, BigInt(i))
      }
      if x(i) && !mask(i) then false else zeroYFrom(mask, x, i + 1)
    }
  }.ensuring(res => res == isAllZero(pendingY(mask.toList, x.toList, BigInt(i))))

  @opaque @inlineOnce
  def zeroY(mask: BitArray, x: BitArray): Boolean = {
    StaticChecks.require(mask.valid && x.valid && mask.size == x.size)
    requireWitness(zeroY(Witnesses.bits(8), Witnesses.bits(8)))
    ghostExpr(assert(pendingY(mask.toList, x.toList, 0) == bitExtractionFunction(not(mask.toList).reverse, x.toList.reverse)))
    zeroYFrom(mask, x, 0)
  }.ensuring(res => res == isAllZero(bitExtractionFunction(not(mask.toList).reverse, x.toList.reverse)))

  @ghost @opaque @inlineOnce
  private def lemmaWrittenAll(before: List[Boolean], rest: List[Boolean]): Unit = {
    require(rest.isEmpty)
    ListSpecs.rightUnitAppend(before)
    ()
  }.ensuring(_ => before ++ rest == before)

  /** Write the selected bit, if any. The written prefix followed by the pending extraction
    * stays constant, both in content and length. */
  @opaque @inlineOnce
  private def writeSelected(out: BitArray, pos: Int, selected: Boolean, bit: Boolean,
                            @ghost todo: List[Boolean], @ghost rest: List[Boolean]): Int = {
    StaticChecks.require(out.valid && todo == (if selected then Cons(bit, rest) else rest))
    require(0 <= pos && pos <= out.size)
    requireWitness(writeSelected(Witnesses.bits(8), 0, true, true, List(true), List[Boolean]()))
    ghostExpr(assert(todo.size == (if selected then rest.size + 1 else rest.size)))
    if !selected then pos
    else if pos == out.size then Errors.ErrCapacity
    else {
      ghostExpr {
        Utils.additionIntPreservedByToBigInt(pos, 1)
        lemmaAppendCons(prefix(out, pos), bit, rest)
      }
      @ghost val before = prefix(out, pos)
      writeBit(out, pos, bit)
      ghostExpr {
        assert(out.valid && prefix(out, pos + 1) ++ rest == before ++ todo)
      }
      pos + 1
    }
  }.ensuring(res => out.valid && out.size == old(out).size &&
    (if res == Errors.ErrCapacity then BigInt(pos) + todo.size > BigInt(out.size)
     else pos <= res && res <= out.size && BigInt(pos) + todo.size == BigInt(res) + rest.size &&
       prefix(out, res) ++ rest == prefix(old(out), pos) ++ todo))

  @tailrec
  @opaque @inlineOnce
  private def writeYFrom(mask: BitArray, x: BitArray, i: Int, out: BitArray, pos: Int): Int = {
    StaticChecks.require(mask.valid && x.valid && mask.size == x.size && out.valid)
    require(0 <= i && i <= x.size && 0 <= pos && pos <= out.size)
    requireWitness(writeYFrom(Witnesses.bits(8), Witnesses.bits(8), 0, Witnesses.bits(8), 0))
    decreases(x.size - i)
    ghostExpr {
      lemmaWidth(mask, x.size)
      lemmaWidth(x, x.size)
      Utils.compareIntPreservedByToBigInt(i, 0)
      Utils.compareIntPreservedByToBigInt(i, x.size)
    }
    if i >= x.size then {
      ghostExpr(lemmaWrittenAll(prefix(out, pos), pendingY(mask.toList, x.toList, BigInt(i))))
      pos
    } else {
      ghostExpr {
        Utils.additionIntPreservedByToBigInt(i, 1)
        lemmaPendingY(mask.toList, x.toList, BigInt(i))
      }
      val next = writeSelected(out, pos, x(i), !mask(i),
        pendingY(mask.toList, x.toList, BigInt(i)), pendingY(mask.toList, x.toList, BigInt(i + 1)))
      if next < 0 then next else writeYFrom(mask, x, i + 1, out, next)
    }
  }.ensuring(res => written(old(out), out, pos, res, pendingY(mask.toList, x.toList, BigInt(i))))

  @opaque @inlineOnce
  def writeY(mask: BitArray, x: BitArray, out: BitArray, pos: Int): Int = {
    StaticChecks.require(mask.valid && x.valid && mask.size == x.size && out.valid)
    require(0 <= pos && pos <= out.size)
    requireWitness(writeY(Witnesses.bits(8), Witnesses.bits(8), Witnesses.bits(8), 0))
    ghostExpr(assert(pendingY(mask.toList, x.toList, 0) == bitExtractionFunction(not(mask.toList).reverse, x.toList.reverse)))
    writeYFrom(mask, x, 0, out, pos)
  }.ensuring(res => written(old(out), out, pos, res, bitExtractionFunction(not(mask.toList).reverse, x.toList.reverse)))

  @ghost @opaque @inlineOnce
  private[refinement2] def lemmaOrAt(x: List[Boolean], mask: List[Boolean], i: BigInt): Unit = {
    require(x.size == mask.size && 0 <= i && i < x.size)
    decreases(i)
    if i > 0 then lemmaOrAt(x.tail, mask.tail, i - 1)
  }.ensuring(_ => or(x, mask)(i) == (x(i) || mask(i)))

  @ghost @pure
  private def pendingInput(input: List[Boolean], mask: List[Boolean], x: List[Boolean],
                           includeX: Boolean, n: BigInt): List[Boolean] = {
    require(input.size == mask.size && x.size == mask.size)
    val selector = if includeX then or(x, mask) else mask
    bitExtractionFunction(input.take(n), selector.take(n))
  }

  @ghost @opaque @inlineOnce
  private def lemmaPendingInput(input: List[Boolean], mask: List[Boolean], x: List[Boolean],
                                includeX: Boolean, i: BigInt): Unit = {
    require(input.size == mask.size && x.size == mask.size && 0 <= i && i < input.size)
    val selector = if includeX then or(x, mask) else mask
    if includeX then lemmaOrAt(x, mask, i)
    lemmaTakeSnoc(input, i)
    lemmaTakeSnoc(selector, i)
    lemmaExtractSnoc(input.take(i), selector.take(i), input(i), selector(i))
  }.ensuring(_ => pendingInput(input, mask, x, includeX, i + 1) ==
    (if mask(i) || (includeX && x(i)) then Cons(input(i), pendingInput(input, mask, x, includeX, i))
     else pendingInput(input, mask, x, includeX, i)))

  @tailrec
  @opaque @inlineOnce
  private def writeInputFrom(input: BitArray, mask: BitArray, x: BitArray, includeX: Boolean,
                             n: Int, out: BitArray, pos: Int): Int = {
    StaticChecks.require(input.valid && mask.valid && x.valid && out.valid && input.size == mask.size && x.size == mask.size)
    require(0 <= n && n <= input.size && 0 <= pos && pos <= out.size)
    requireWitness(writeInputFrom(Witnesses.bits(8), Witnesses.bits(8), Witnesses.bits(8), false, 8, Witnesses.bits(8), 0))
    decreases(n)
    ghostExpr {
      lemmaWidth(input, input.size)
      lemmaWidth(mask, input.size)
      lemmaWidth(x, input.size)
    }
    if n == 0 then {
      ghostExpr(lemmaWrittenAll(prefix(out, pos), pendingInput(input.toList, mask.toList, x.toList, includeX, 0)))
      pos
    } else {
      val i = n - 1
      ghostExpr {
        Utils.subtractionIntPreservedByToBigInt(n, 1)
        Utils.compareIntPreservedByToBigInt(i, 0)
        Utils.compareIntPreservedByToBigInt(i, input.size)
        lemmaPendingInput(input.toList, mask.toList, x.toList, includeX, BigInt(i))
      }
      val next = writeSelected(out, pos, mask(i) || (includeX && x(i)), input(i),
        pendingInput(input.toList, mask.toList, x.toList, includeX, BigInt(n)),
        pendingInput(input.toList, mask.toList, x.toList, includeX, BigInt(i)))
      if next < 0 then next else writeInputFrom(input, mask, x, includeX, i, out, next)
    }
  }.ensuring(res => written(old(out), out, pos, res, pendingInput(input.toList, mask.toList, x.toList, includeX, BigInt(n))))

  @opaque @inlineOnce
  def writeInput(input: BitArray, mask: BitArray, x: BitArray, includeX: Boolean, out: BitArray, pos: Int): Int = {
    StaticChecks.require(input.valid && mask.valid && x.valid && out.valid && input.size == mask.size && x.size == mask.size)
    require(0 <= pos && pos <= out.size)
    requireWitness(writeInput(Witnesses.bits(8), Witnesses.bits(8), Witnesses.bits(8), false, Witnesses.bits(8), 0))
    ghostExpr {
      val selector = if includeX then or(x.toList, mask.toList) else mask.toList
      ListSpecs.appendTakeDrop(input.toList, List[Boolean](), BigInt(input.size))
      ListSpecs.rightUnitAppend(input.toList)
      ListSpecs.appendTakeDrop(selector, List[Boolean](), BigInt(input.size))
      ListSpecs.rightUnitAppend(selector)
      assert(pendingInput(input.toList, mask.toList, x.toList, includeX, BigInt(input.size)) ==
        bitExtractionFunction(input.toList, selector))
    }
    writeInputFrom(input, mask, x, includeX, input.size, out, pos)
  }.ensuring(res => written(old(out), out, pos, res,
    bitExtractionFunction(input.toList, if includeX then or(x.toList, mask.toList) else mask.toList)))
}
