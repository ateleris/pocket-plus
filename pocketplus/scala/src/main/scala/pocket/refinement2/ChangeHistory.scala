package pocket.refinement2

import datastructure.Utils.{additionIntPreservedByToBigInt, compareIntPreservedByToBigInt, subtractionIntPreservedByToBigInt}
import datastructure.arrays.BitArray
import pocket.ListLemmas.{lemmaOverwritePreservesDisjointSlice, lemmaReadOverwrite, overwrite}
import pocket.PocketImperative.{Layout, Witnesses, copyBitsFrom}
import stainless.annotation.{ghost, inlineOnce, opaque, pure}
import stainless.collection.{Cons, List, Nil}
import stainless.lang.{BigInt, StaticChecks, decreases, ghost => ghostExpr, old, requireWitness, unfold}
import stainless.lang.StaticChecks.Ensuring

/** The last seven changes. The next write moves the head forward by one slot.
  * Read backwards from the head to recover R1's newest-first history.
  */
object ChangeHistory {
  import Layout.{HistoryVectors, MaxF, bitsPerSlot}

  @ghost @pure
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
}
