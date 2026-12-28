package pocket.refinement2

import scala.annotation.tailrec
import stainless.annotation.{ghost, inlineOnce, opaque, pure}
import stainless.collection.{Cons, List}
import stainless.lang.{BigInt, StaticChecks, decreases, ghost => ghostExpr, old, requireWitness, unfold}
import stainless.lang.StaticChecks.Ensuring
import datastructure.Utils
import datastructure.arrays.BitArray
import pocket.PocketImperative.{Layout, Witnesses, lemmaWidth}
import pocket.specification.{Encoder, RunLengthEncDec}

/** The build, mask and change vectors of blue book sections 4.2.1 to 4.2.3. */
object EncoderVectors {
  /** Keep the first i bits already written. On the untouched suffix the equations are
    * pointwise, so we can apply the specification directly to the shorter vectors. */
  @ghost @pure @opaque
  def finish(i: BigInt, last: List[Boolean], build: List[Boolean], mask: List[Boolean],
             input: List[Boolean], pt: Boolean, change: List[Boolean]): (List[Boolean], List[Boolean], List[Boolean]) = {
    require(0 <= i && i <= input.size && input.size <= RunLengthEncDec.MAX_F)
    require(last.size == input.size && build.size == input.size && mask.size == input.size && change.size == input.size)
    decreases(i)
    if i == input.size then (build, mask, change)
    else if i == 0 then {
      val (bt, mt) = Encoder.updateVectors(input.size, true, last, build, mask, input, pt)
      (bt, mt, Encoder.changeVector(true, mask, mt))
    } else {
      val (bt, mt, dt) = finish(i - 1, last.tail, build.tail, mask.tail, input.tail, pt, change.tail)
      (Cons(build.head, bt), Cons(mask.head, mt), Cons(change.head, dt))
    }
  }.ensuring(res => i < input.size || res == (build, mask, change))

  /** Updating bit i in all three vectors preserves the result of the remaining scan. */
  @ghost @inlineOnce @opaque
  def lemmaFinishAfterWrite(i: BigInt, last: List[Boolean], build: List[Boolean], mask: List[Boolean],
                            input: List[Boolean], pt: Boolean, change: List[Boolean], b: Boolean, m: Boolean): Unit = {
    require(0 <= i && i < input.size && input.size <= RunLengthEncDec.MAX_F)
    require(last.size == input.size && build.size == input.size && mask.size == input.size && change.size == input.size)
    require(b == (!pt && (input(i) != last(i) || build(i))))
    require(m == (input(i) != last(i) || (if pt then build(i) else mask(i))))
    decreases(i)
    unfold(finish(i, last, build, mask, input, pt, change))
    unfold(finish(i + 1, last, build.updated(i, b), mask.updated(i, m), input, pt, change.updated(i, m != mask(i))))
    if i > 0 then
      lemmaFinishAfterWrite(i - 1, last.tail, build.tail, mask.tail, input.tail, pt, change.tail, b, m)
    else if input.size > 1 then
      unfold(finish(0, last.tail, build.tail, mask.tail, input.tail, pt, change.tail))
  }.ensuring(_ => {
    finish(i + 1, last, build.updated(i, b), mask.updated(i, m), input, pt, change.updated(i, m != mask(i))) ==
      finish(i, last, build, mask, input, pt, change)
  })

  @ghost @pure @inline
  def valid(last: BitArray, build: BitArray, mask: BitArray, input: BitArray, change: BitArray): Boolean =
    last.valid && build.valid && mask.valid && input.valid && change.valid &&
      1 <= input.size && input.size <= Layout.MaxF && last.size == input.size &&
      build.size == input.size && mask.size == input.size && change.size == input.size

  @ghost @inline
  private def lemmaWidths(last: BitArray, build: BitArray, mask: BitArray, input: BitArray, change: BitArray): Unit = {
    require(valid(last, build, mask, input, change))
    requireWitness(lemmaWidths(Witnesses.bits(8), Witnesses.bits(8), Witnesses.bits(8),
      Witnesses.bits(8), Witnesses.bits(8)))
    lemmaWidth(input, input.size)
    lemmaWidth(last, input.size)
    lemmaWidth(build, input.size)
    lemmaWidth(mask, input.size)
    lemmaWidth(change, input.size)
    Utils.compareIntPreservedByToBigInt(input.size, 0)
    Utils.compareIntPreservedByToBigInt(input.size, Layout.MaxF)
  }

  @tailrec
  private def updateFrom(i: Int, last: BitArray, build: BitArray, mask: BitArray,
                         input: BitArray, pt: Boolean, change: BitArray): Unit = {
    StaticChecks.require(valid(last, build, mask, input, change))
    require(0 <= i && i <= input.size)
    requireWitness(updateFrom(0, Witnesses.bits(8), Witnesses.bits(8), Witnesses.bits(8),
      Witnesses.bits(8), false, Witnesses.bits(8)))
    decreases(input.size - i)
    ghostExpr {
      lemmaWidths(last, build, mask, input, change)
      Utils.compareIntPreservedByToBigInt(i, 0)
      Utils.compareIntPreservedByToBigInt(i, input.size)
    }
    if i < input.size then {
      val diff = input(i) != last(i)
      val b = !pt && (diff || build(i))
      val m = diff || (if pt then build(i) else mask(i))
      ghostExpr {
        Utils.additionIntPreservedByToBigInt(i, 1)
        lemmaFinishAfterWrite(BigInt(i), last.toList, build.toList, mask.toList, input.toList, pt, change.toList, b, m)
      }
      change(i) = m != mask(i)
      build(i) = b
      mask(i) = m
      updateFrom(i + 1, last, build, mask, input, pt, change)
    }
  }.ensuring(_ => valid(last, build, mask, input, change) &&
    (build.toList, mask.toList, change.toList) ==
      finish(BigInt(i), last.toList, old(build).toList, old(mask).toList, input.toList, pt, old(change).toList))

  /** Compute B_t, M_t and D_t in one pass. At startup the mask is M_0 and both other vectors are zero. */
  def update(started: Boolean, last: BitArray, build: BitArray, mask: BitArray,
             input: BitArray, pt: Boolean, change: BitArray): Unit = {
    StaticChecks.require(valid(last, build, mask, input, change))
    requireWitness(update(true, Witnesses.bits(8), Witnesses.bits(8), Witnesses.bits(8),
      Witnesses.bits(8), false, Witnesses.bits(8)))
    ghostExpr(lemmaWidths(last, build, mask, input, change))
    if started then {
      ghostExpr(unfold(finish(0, last.toList, build.toList, mask.toList, input.toList, pt, change.toList)))
      updateFrom(0, last, build, mask, input, pt, change)
      ghostExpr(lemmaWidth(mask, input.size))
    } else {
      build.clear()
      change.clear()
    }
  }.ensuring(_ => valid(last, build, mask, input, change) &&
    (build.toList, mask.toList) == Encoder.updateVectors(BigInt(input.size), started, last.toList,
      old(build).toList, old(mask).toList, input.toList, pt) &&
    change.toList == Encoder.changeVector(started, old(mask).toList, mask.toList))
}
