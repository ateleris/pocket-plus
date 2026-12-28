package pocket.refinement2

import datastructure.Utils.{additionIntPreservedByToBigInt, compareIntPreservedByToBigInt, subtractionIntPreservedByToBigInt}
import datastructure.arrays.BitArray
import pocket.ListLemmas.{lemmaDropCons, lemmaOverwritePreservesDisjointSlice, lemmaReadOverwrite, overwrite}
import pocket.PocketImperative.{Layout, Witnesses, copyBitsFrom, lemmaWidth}
import pocket.specification.BitVectors.or
import scala.annotation.tailrec
import stainless.annotation.{ghost, inlineOnce, opaque, pure}
import stainless.collection.{Cons, List, ListSpecs, Nil}
import stainless.lang.{BigInt, StaticChecks, decreases, ghost => ghostExpr, old, requireWitness, unfold}
import stainless.lang.StaticChecks.Ensuring
import stainless.proof.check

/** The last seven changes. The next write moves the head forward by one slot.
  * Read backwards from the head to recover R1's newest-first history.
  */
object ChangeHistory {
  import Layout.{HistoryVectors, MaxF, bitsPerSlot}

  @pure
  def previous(head: Int): Int = {
    require(0 <= head && head < HistoryVectors)
    if head == 0 then HistoryVectors - 1 else head - 1
  }.ensuring(res => 0 <= res && res < HistoryVectors)

  /** The slot at a precedes that at b, even when b is the end of the buffer. */
  @ghost @opaque @inlineOnce
  def lemmaSlotsDisjoint(a: Int, b: Int, stride: Int, f: Int): Unit = {
    require(0 <= a && a < b && b <= HistoryVectors && 1 <= f && f <= stride && stride <= 65536)
    assert(a * stride + f <= b * stride)
    compareIntPreservedByToBigInt(a * stride, 0)
    compareIntPreservedByToBigInt(a * stride + f, b * stride)
    additionIntPreservedByToBigInt(a * stride, f)
  }.ensuring(_ => 0 <= a * stride && a * stride <= b * stride - f &&
    0 <= BigInt(a * stride) && BigInt(a * stride) + BigInt(f) <= BigInt(b * stride))

  @ghost @pure
  def read(bits: List[Boolean], head: Int, stride: Int, f: Int, n: Int): List[List[Boolean]] = {
    require(0 <= head && head < HistoryVectors && 1 <= f && f <= stride && stride <= 65536)
    require(0 <= n && n <= HistoryVectors && bits.size == BigInt(HistoryVectors * stride))
    decreases(n)
    if n == 0 then Nil[List[Boolean]]()
    else {
      lemmaSlotsDisjoint(head, HistoryVectors, stride, f)
      subtractionIntPreservedByToBigInt(n, 1)
      Cons(bits.drop(BigInt(head * stride)).take(BigInt(f)), read(bits, previous(head), stride, f, n - 1))
    }
  }.ensuring(res => res.size == BigInt(n) && res.forall(v => v.size == BigInt(f)))

  @ghost @pure
  def view(history: BitArray, head: Int, f: Int, n: Int): List[List[Boolean]] = {
    require(history.valid && 1 <= f && f <= MaxF && history.size == HistoryVectors * bitsPerSlot(f))
    require(0 <= head && head < HistoryVectors && 0 <= n && n <= HistoryVectors)
    requireWitness(view(Witnesses.bits(HistoryVectors * BitArray.WordBits), 0, 8, 0))
    read(history.toList, head, bitsPerSlot(f), f, n)
  }.ensuring(res => res.size == BigInt(n) && res.forall(v => v.size == BigInt(f)) && (n != 0 || res.isEmpty))

  /** There are k slots between head (included) and target (excluded) in read order. */
  @ghost @opaque @inlineOnce
  def lemmaPreserveRecent(bits: List[Boolean], head: Int, stride: Int, f: Int, n: Int,
                          target: Int, k: Int, change: List[Boolean]): Unit = {
    require(0 <= head && head < HistoryVectors && 1 <= f && f <= stride && stride <= 65536)
    require(0 <= n && n <= HistoryVectors && bits.size == BigInt(HistoryVectors * stride))
    require(0 <= target && target < HistoryVectors && change.size == BigInt(f))
    require(k == (if target <= head then head - target else HistoryVectors + head - target))
    decreases(n)
    lemmaSlotsDisjoint(target, HistoryVectors, stride, f)
    if n > 0 && k > 0 then {
      if head < target then lemmaSlotsDisjoint(head, target, stride, f)
      else lemmaSlotsDisjoint(target, head, stride, f)
      lemmaSlotsDisjoint(head, HistoryVectors, stride, f)
      lemmaOverwritePreservesDisjointSlice(bits, BigInt(target * stride), change, BigInt(head * stride), BigInt(f))
      subtractionIntPreservedByToBigInt(k, 1)
      lemmaPreserveRecent(bits, previous(head), stride, f, n - 1, target, k - 1, change)
    }
  }.ensuring(_ => read(overwrite(bits, BigInt(target * stride), change), head, stride, f, if n < k then n else k) ==
                  read(bits, head, stride, f, n).take(BigInt(k)))

  /** The new head contains D_t and the next six slots still contain the six most recent changes. */
  @ghost @opaque @inlineOnce
  def lemmaPush(bits: List[Boolean], head: Int, stride: Int, f: Int, n: Int,
                target: Int, change: List[Boolean]): Unit = {
    require(0 <= head && head < HistoryVectors && 1 <= f && f <= stride && stride <= 65536)
    require(0 <= n && n <= HistoryVectors && bits.size == BigInt(HistoryVectors * stride))
    require(target == (if head + 1 == HistoryVectors then 0 else head + 1) && change.size == BigInt(f))
    assert(previous(target) == head)
    lemmaSlotsDisjoint(target, HistoryVectors, stride, f)
    lemmaReadOverwrite(bits, BigInt(target * stride), change)
    lemmaPreserveRecent(bits, head, stride, f, n, target, HistoryVectors - 1, change)
  }.ensuring(_ => read(overwrite(bits, BigInt(target * stride), change), target, stride, f,
    if n < HistoryVectors then n + 1 else HistoryVectors) ==
    Cons(change, read(bits, head, stride, f, n)).take(HistoryVectors))

  /** Store D_t and return the new head. Only the proof needs the number of live slots. */
  def push(history: BitArray, head: Int, change: BitArray, @ghost n: Int): Int = {
    StaticChecks.require(history.valid && change.valid)
    require(1 <= change.size && change.size <= MaxF && history.size == HistoryVectors * bitsPerSlot(change.size))
    require(0 <= head && head < HistoryVectors)
    StaticChecks.require(0 <= n && n <= HistoryVectors)
    requireWitness(push(Witnesses.bits(HistoryVectors * BitArray.WordBits), 0, Witnesses.bits(8), 0))
    ghostExpr {
      assert(history.toList.size == BigInt(history.size))
      assert(change.toList.size == BigInt(change.size))
    }
    val target = if head + 1 == HistoryVectors then 0 else head + 1
    val stride = bitsPerSlot(change.size)
    val start = target * stride
    ghostExpr {
      assert(change.size <= stride && stride <= 65536)
      lemmaSlotsDisjoint(target, HistoryVectors, stride, change.size)
      unfold(view(history, head, change.size, n))
      lemmaPush(history.toList, head, stride, change.size, n, target, change.toList)
    }
    copyBitsFrom(history, start, change, 0)
    ghostExpr(unfold(view(history, target, change.size, if n < HistoryVectors then n + 1 else HistoryVectors)))
    target
  }.ensuring(res => history.valid && history.size == old(history).size && 0 <= res && res < HistoryVectors &&
    view(history, res, change.size, if n < HistoryVectors then n + 1 else HistoryVectors) ==
      Cons(change.toList, view(old(history), head, change.size, n)).take(HistoryVectors))

  /** The first i bits of X have already been updated. OR the rest with the next bits of this slot. */
  @ghost @pure @opaque
  private def finishSlot(x: List[Boolean], i: BigInt, bits: List[Boolean]): List[Boolean] = {
    require(0 <= i && i <= x.size && x.size - i <= bits.size)
    decreases(i)
    if i == 0 then or(bits.take(x.size), x)
    else Cons(x.head, finishSlot(x.tail, i - 1, bits))
  }.ensuring(res => i < x.size || res == x)

  @ghost @opaque @inlineOnce
  private def lemmaFinishSlotAfterWrite(x: List[Boolean], i: BigInt, bits: List[Boolean]): Unit = {
    require(0 <= i && i < x.size && x.size - i <= bits.size)
    decreases(i)
    unfold(finishSlot(x, i, bits))
    unfold(finishSlot(x.updated(i, bits.head || x(i)), i + 1, bits.tail))
    if i > 0 then lemmaFinishSlotAfterWrite(x.tail, i - 1, bits)
    else unfold(finishSlot(x.tail, 0, bits.tail))
  }.ensuring(_ => finishSlot(x.updated(i, bits.head || x(i)), i + 1, bits.tail) == finishSlot(x, i, bits))

  @tailrec
  private def includeSlot(history: BitArray, pos: Int, xt: BitArray, i: Int): Unit = {
    StaticChecks.require(history.valid && xt.valid)
    require(0 <= i && i <= xt.size && 0 <= pos && pos <= history.size - (xt.size - i))
    StaticChecks.require(0 <= BigInt(i) && BigInt(i) <= xt.toList.size &&
      0 <= BigInt(pos) && BigInt(pos) + xt.toList.size - BigInt(i) <= history.toList.size)
    requireWitness(includeSlot(Witnesses.bits(32), 0, Witnesses.bits(8), 0))
    decreases(xt.size - i)
    @ghost val f = xt.size
    ghostExpr {
      lemmaWidth(xt, f)
      lemmaWidth(history, history.size)
    }
    if i < xt.size && pos < history.size then {
      ghostExpr {
        assert(pos + 1 <= history.size - (f - (i + 1)))
        compareIntPreservedByToBigInt(i, xt.size)
        compareIntPreservedByToBigInt(pos, history.size)
        additionIntPreservedByToBigInt(i, 1)
        additionIntPreservedByToBigInt(pos, 1)
        lemmaDropCons(history.toList, BigInt(pos))
        lemmaFinishSlotAfterWrite(xt.toList, BigInt(i), history.toList.drop(BigInt(pos)))
      }
      @ghost val before = xt.toList
      xt(i) = history(pos) || xt(i)
      ghostExpr {
        check(xt.valid && xt.size == f)
        lemmaWidth(xt, f)
        assert(xt.toList == before.updated(BigInt(i), history.toList(BigInt(pos)) || before(BigInt(i))))
        check(finishSlot(xt.toList, BigInt(i + 1), history.toList.drop(BigInt(pos + 1))) ==
          finishSlot(before, BigInt(i), history.toList.drop(BigInt(pos))))
      }
      includeSlot(history, pos + 1, xt, i + 1)
    } else ghostExpr {
      assert(xt.toList.size == BigInt(i))
      check(finishSlot(xt.toList, BigInt(i), history.toList.drop(BigInt(pos))) == xt.toList)
    }
  }.ensuring(_ => xt.valid && xt.size == old(xt).size &&
    xt.toList == finishSlot(old(xt).toList, BigInt(i), history.toList.drop(BigInt(pos))))

  @ghost @opaque @inlineOnce
  private def lemmaSwapOr(a: List[Boolean], b: List[Boolean], x: List[Boolean]): Unit = {
    require(a.size == x.size && b.size == x.size)
    decreases(x)
    if !x.isEmpty then lemmaSwapOr(a.tail, b.tail, x.tail)
  }.ensuring(_ => or(a, or(b, x)) == or(b, or(a, x)))

  /** Folding from the newest slot first gives the same X as the specification's right fold. */
  @ghost @opaque @inlineOnce
  private def lemmaAccumulate(f: BigInt, d: List[Boolean], rest: List[List[Boolean]], x: List[Boolean]): Unit = {
    require(f >= 1 && d.size == f && x.size == f)
    require((rest ++ List(x)).forall(v => v.size == f))
    decreases(rest)
    rest match {
      case Nil() => ()
      case Cons(h, tl) =>
        lemmaAccumulate(f, d, tl, x)
        lemmaSwapOr(d, h, or(f, tl ++ List(x)))
    }
  }.ensuring(_ => (rest ++ List(or(d, x))).forall(v => v.size == f) &&
    or(f, rest ++ List(or(d, x))) == or(f, Cons(d, rest ++ List(x))))

  /** Starting with D_t in xt, form X_t by including the last min(n, R_t) changes, skipping slot padding. */
  @tailrec
  @inlineOnce @opaque
  def includeRecent(history: BitArray, head: Int, n: Int, r: Int, xt: BitArray): Unit = {
    StaticChecks.require(history.valid && xt.valid)
    require(1 <= xt.size && xt.size <= MaxF && history.size == HistoryVectors * bitsPerSlot(xt.size))
    require(0 <= head && head < HistoryVectors && 0 <= n && n <= HistoryVectors && 0 <= r && r <= Layout.MaxR)
    requireWitness(includeRecent(Witnesses.bits(HistoryVectors * BitArray.WordBits), 0, 1, 1, Witnesses.bits(8)))
    decreases(n)
    val f = xt.size
    @ghost val recent = view(history, head, f, n).take(BigInt(r))
    ghostExpr {
      lemmaWidth(xt, f)
      compareIntPreservedByToBigInt(f, 1)
      compareIntPreservedByToBigInt(r, 0)
      ListSpecs.contentSubsetPreservesForall(view(history, head, f, n), recent, (v: List[Boolean]) => v.size == BigInt(f))
      ListSpecs.listAppendValidProp(List(xt.toList), recent, (v: List[Boolean]) => v.size == BigInt(f))
      assert((recent ++ List(xt.toList)).forall(v => v.size == BigInt(f)))
    }
    if n > 0 && r > 0 then {
      val stride = bitsPerSlot(f)
      val start = head * stride
      @ghost val x = xt.toList
      @ghost val slot = history.toList.drop(BigInt(start)).take(BigInt(f))
      @ghost val rest = view(history, previous(head), f, n - 1).take(BigInt(r - 1))
      ghostExpr {
        lemmaSlotsDisjoint(head, HistoryVectors, stride, f)
        lemmaWidth(history, HistoryVectors * stride)
        subtractionIntPreservedByToBigInt(r, 1)
        unfold(view(history, head, f, n))
        unfold(read(history.toList, head, stride, f, n))
        unfold(view(history, previous(head), f, n - 1))
        assert(view(history, head, f, n) == Cons(slot, view(history, previous(head), f, n - 1)))
        assert(recent == Cons(slot, rest))
        unfold(finishSlot(xt.toList, 0, history.toList.drop(BigInt(start))))
      }
      includeSlot(history, start, xt, 0)
      ghostExpr {
        check(xt.valid && xt.size == f)
        assert(xt.toList == or(slot, x))
        lemmaAccumulate(BigInt(f), slot, rest, x)
        check(or(BigInt(f), rest ++ List(xt.toList)) == or(BigInt(f), recent ++ List(x)))
      }
      includeRecent(history, previous(head), n - 1, r - 1, xt)
    } else ghostExpr {
      assert(recent.isEmpty)
      check(or(BigInt(f), recent ++ List(xt.toList)) == xt.toList)
    }
  }.ensuring(_ => xt.valid && xt.size == old(xt).size &&
    xt.toList == or(BigInt(old(xt).size), view(history, head, old(xt).size, n).take(BigInt(r)) ++ List(old(xt).toList)))
}
