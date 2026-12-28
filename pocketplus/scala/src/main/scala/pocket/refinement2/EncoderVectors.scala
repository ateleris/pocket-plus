package pocket.refinement2

import scala.annotation.tailrec
import stainless.annotation.{ghost, inlineOnce, opaque, pure}
import stainless.collection.{Cons, List}
import stainless.lang.{BigInt, StaticChecks, decreases, ghost => ghostExpr, old, requireWitness, unfold}
import stainless.lang.StaticChecks.Ensuring
import datastructure.Utils
import datastructure.arrays.BitArray
import pocket.PocketImperative.{Layout, Witnesses, copyBits, lemmaWidth}
import pocket.specification.{Encoder, RoundTripProof, RunLengthEncDec}
import pocket.specification.BitVectors.{leftShift, maskFromDiff, xor}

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

  /** Both scans write the new mask and the change. Only the commit scan also updates
    * the build vector. Its prefix has no effect on the remaining mask or change bits. */
  @ghost @inlineOnce @opaque
  def lemmaFinishAfterWrite(i: BigInt, last: List[Boolean], build: List[Boolean], mask: List[Boolean],
                            input: List[Boolean], pt: Boolean, change: List[Boolean], b: Boolean, m: Boolean, commit: Boolean): Unit = {
    require(0 <= i && i < input.size && input.size <= RunLengthEncDec.MAX_F)
    require(last.size == input.size && build.size == input.size && mask.size == input.size && change.size == input.size)
    require(!commit || b == (!pt && (input(i) != last(i) || build(i))))
    require(m == (input(i) != last(i) || (if pt then build(i) else mask(i))))
    decreases(i)
    unfold(finish(i, last, build, mask, input, pt, change))
    unfold(finish(i + 1, last, if commit then build.updated(i, b) else build, mask.updated(i, m), input, pt, change.updated(i, m != mask(i))))
    if i > 0 then
      lemmaFinishAfterWrite(i - 1, last.tail, build.tail, mask.tail, input.tail, pt, change.tail, b, m, commit)
    else if input.size > 1 then
      unfold(finish(0, last.tail, build.tail, mask.tail, input.tail, pt, change.tail))
  }.ensuring(_ => {
    val after = finish(i + 1, last, if commit then build.updated(i, b) else build, mask.updated(i, m), input, pt, change.updated(i, m != mask(i)))
    val before = finish(i, last, build, mask, input, pt, change)
    (!commit || after._1 == before._1) && after._2 == before._2 && after._3 == before._3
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
                         input: BitArray, pt: Boolean, change: BitArray, commit: Boolean): Unit = {
    StaticChecks.require(valid(last, build, mask, input, change))
    require(0 <= i && i <= input.size)
    requireWitness(updateFrom(0, Witnesses.bits(8), Witnesses.bits(8), Witnesses.bits(8),
      Witnesses.bits(8), false, Witnesses.bits(8), true))
    decreases(input.size - i)
    ghostExpr {
      lemmaWidths(last, build, mask, input, change)
      Utils.compareIntPreservedByToBigInt(i, 0)
      Utils.compareIntPreservedByToBigInt(i, input.size)
    }
    if i < input.size then {
      val diff = input(i) != last(i)
      val b = commit && !pt && (diff || build(i))
      val m = diff || (if pt then build(i) else mask(i))
      ghostExpr {
        Utils.additionIntPreservedByToBigInt(i, 1)
        lemmaFinishAfterWrite(BigInt(i), last.toList, build.toList, mask.toList, input.toList, pt, change.toList, b, m, commit)
      }
      change(i) = m != mask(i)
      if commit then build(i) = b
      mask(i) = m
      updateFrom(i + 1, last, build, mask, input, pt, change, commit)
    }
  }.ensuring(_ => valid(last, build, mask, input, change) && {
    val result = finish(BigInt(i), last.toList, old(build).toList, old(mask).toList, input.toList, pt, old(change).toList)
    build.toList == (if commit then result._1 else old(build).toList) &&
    mask.toList == result._2 && change.toList == result._3
  })

  /** Compute B_t, M_t and D_t in one pass. At startup the mask is M_0 and both other vectors are zero. */
  def update(started: Boolean, last: BitArray, build: BitArray, mask: BitArray,
             input: BitArray, pt: Boolean, change: BitArray): Unit = {
    StaticChecks.require(valid(last, build, mask, input, change))
    requireWitness(update(true, Witnesses.bits(8), Witnesses.bits(8), Witnesses.bits(8),
      Witnesses.bits(8), false, Witnesses.bits(8)))
    ghostExpr(lemmaWidths(last, build, mask, input, change))
    if started then {
      ghostExpr(unfold(finish(0, last.toList, build.toList, mask.toList, input.toList, pt, change.toList)))
      updateFrom(0, last, build, mask, input, pt, change, true)
      ghostExpr(lemmaWidth(mask, input.size))
    } else {
      build.clear()
      change.clear()
    }
  }.ensuring(_ => valid(last, build, mask, input, change) &&
    (build.toList, mask.toList) == Encoder.updateVectors(BigInt(input.size), started, last.toList,
      old(build).toList, old(mask).toList, input.toList, pt) &&
    change.toList == Encoder.changeVector(started, old(mask).toList, mask.toList))

  /** Compute M_t and D_t in scratch space, keeping the previous vectors for a retry
    * if the packet does not fit. At startup M_t is the initial mask. */
  @opaque @inlineOnce
  def preview(started: Boolean, last: BitArray, build: BitArray, mask: BitArray,
              input: BitArray, pt: Boolean, nextMask: BitArray, change: BitArray): Unit = {
    StaticChecks.require(valid(last, build, mask, input, change) && nextMask.valid && nextMask.size == input.size)
    requireWitness(preview(true, Witnesses.bits(8), Witnesses.bits(8), Witnesses.bits(8),
      Witnesses.bits(8), false, Witnesses.bits(8), Witnesses.bits(8)))
    ghostExpr(lemmaWidths(last, build, mask, input, change))
    copyBits(mask, nextMask)
    if started then {
      ghostExpr(unfold(finish(0, last.toList, build.toList, mask.toList, input.toList, pt, change.toList)))
      updateFrom(0, last, build, nextMask, input, pt, change, false)
      ghostExpr(lemmaWidth(nextMask, input.size))
    } else change.clear()
  }.ensuring(_ => valid(last, build, mask, input, change) && nextMask.valid && nextMask.size == input.size &&
    build.toList == old(build).toList &&
    nextMask.toList == Encoder.updateVectors(BigInt(input.size), started, last.toList,
      build.toList, mask.toList, input.toList, pt)._2 &&
    change.toList == Encoder.changeVector(started, mask.toList, nextMask.toList))

  /** Leave the first i bits alone and take the difference on the suffix.
    * The last bit is always unchanged, since the shift fills it with zero. */
  @ghost @pure @opaque
  private def suffixDifference(bits: List[Boolean], i: BigInt): List[Boolean] = {
    require(0 <= i && i < bits.size)
    decreases(i)
    if i == 0 then xor(bits, leftShift(bits))
    else Cons(bits.head, suffixDifference(bits.tail, i - 1))
  }.ensuring(res => i + 1 < bits.size || res == bits)

  /** XOR with the next bit is its own inverse. The same step moves the boundary
    * forward when encoding the mask and backward when restoring it. */
  @ghost @opaque @inlineOnce
  private def lemmaMaskDifferenceStep(bits: List[Boolean], i: BigInt): Unit = {
    require(0 <= i && i + 1 < bits.size)
    decreases(i)
    val updated = bits.updated(i, bits(i) != bits(i + 1))
    unfold(suffixDifference(bits, i))
    unfold(suffixDifference(updated, i))
    unfold(suffixDifference(bits, i + 1))
    unfold(suffixDifference(updated, i + 1))
    if i > 0 then lemmaMaskDifferenceStep(bits.tail, i - 1)
    else unfold(suffixDifference(bits.tail, 0))
  }.ensuring(_ => {
    val updated = bits.updated(i, bits(i) != bits(i + 1))
    suffixDifference(bits, i) == suffixDifference(updated, i + 1) && suffixDifference(bits, i + 1) == suffixDifference(updated, i)
  })

  private def xorNext(mask: BitArray, i: Int): Unit = {
    StaticChecks.require(mask.valid && mask.size <= Layout.MaxF)
    require(0 <= i && i < mask.size - 1)
    requireWitness(xorNext(Witnesses.bits(8), 0))
    ghostExpr {
      lemmaWidth(mask, mask.size)
      Utils.compareIntPreservedByToBigInt(i, 0)
      Utils.additionIntPreservedByToBigInt(i, 1)
      Utils.compareIntPreservedByToBigInt(i + 1, mask.size)
      lemmaMaskDifferenceStep(mask.toList, BigInt(i))
    }
    mask(i) = mask(i) != mask(i + 1)
  }.ensuring(_ => mask.valid && mask.size == old(mask).size &&
    suffixDifference(mask.toList, BigInt(i) + 1) == suffixDifference(old(mask).toList, BigInt(i)) &&
    suffixDifference(mask.toList, BigInt(i)) == suffixDifference(old(mask).toList, BigInt(i) + 1))

  /** Visit each bit before its right neighbour is overwritten. */
  @tailrec
  private def differenceFrom(mask: BitArray, i: Int): Unit = {
    StaticChecks.require(mask.valid && mask.size <= Layout.MaxF)
    require(0 <= i && i < mask.size)
    requireWitness(differenceFrom(Witnesses.bits(8), 0))
    decreases(mask.size - i)
    ghostExpr {
      lemmaWidth(mask, mask.size)
      Utils.compareIntPreservedByToBigInt(i, 0)
      Utils.compareIntPreservedByToBigInt(i, mask.size)
      Utils.additionIntPreservedByToBigInt(i, 1)
      Utils.compareIntPreservedByToBigInt(i + 1, mask.size)
    }
    if i < mask.size - 1 then {
      xorNext(mask, i)
      differenceFrom(mask, i + 1)
    }
  }.ensuring(_ => mask.valid && mask.size == old(mask).size &&
    mask.toList == suffixDifference(old(mask).toList, BigInt(i)))

  /** In reverse order the right neighbour has already been restored. */
  @tailrec
  private def restoreFrom(mask: BitArray, i: Int): Unit = {
    StaticChecks.require(mask.valid && mask.size <= Layout.MaxF)
    require(0 <= i && i < mask.size)
    requireWitness(restoreFrom(Witnesses.bits(8), 0))
    decreases(i)
    ghostExpr {
      lemmaWidth(mask, mask.size)
      Utils.compareIntPreservedByToBigInt(i, 0)
      Utils.compareIntPreservedByToBigInt(i, mask.size)
    }
    if i > 0 then {
      ghostExpr(Utils.subtractionIntPreservedByToBigInt(i, 1))
      xorNext(mask, i - 1)
      restoreFrom(mask, i - 1)
    }
  }.ensuring(_ => mask.valid && mask.size == old(mask).size &&
    suffixDifference(mask.toList, 0) == suffixDifference(old(mask).toList, BigInt(i)))

  /** Prepare the mask for the run-length encoding in q_t. */
  def maskDifference(mask: BitArray): Unit = {
    StaticChecks.require(mask.valid && 1 <= mask.size && mask.size <= Layout.MaxF)
    requireWitness(maskDifference(Witnesses.bits(8)))
    ghostExpr(unfold(suffixDifference(mask.toList, 0)))
    differenceFrom(mask, 0)
  }.ensuring(_ => mask.valid && mask.size == old(mask).size &&
    mask.toList == xor(old(mask).toList, leftShift(old(mask).toList)))

  /** Recover M_t in the same scratch buffer for the input extraction in u_t. */
  def restoreMask(mask: BitArray): Unit = {
    StaticChecks.require(mask.valid && 1 <= mask.size && mask.size <= Layout.MaxF)
    requireWitness(restoreMask(Witnesses.bits(8)))
    ghostExpr {
      lemmaWidth(mask, mask.size)
      Utils.subtractionIntPreservedByToBigInt(mask.size, 1)
    }
    restoreFrom(mask, mask.size - 1)
    ghostExpr {
      unfold(suffixDifference(mask.toList, 0))
      RoundTripProof.lemmaMaskFromDiff(mask.toList)
    }
  }.ensuring(_ => mask.valid && mask.size == old(mask).size &&
    mask.toList == maskFromDiff(old(mask).toList))
}
