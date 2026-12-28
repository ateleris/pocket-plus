package pocket.refinement2

import datastructure.Utils.{additionIntPreservedByToBigInt, compareIntPreservedByToBigInt, subtractionIntPreservedByToBigInt}
import datastructure.arrays.BitArray
import pocket.ListLemmas.{lemmaDropCons, lemmaOverwriteAll, lemmaOverwriteEmpty, lemmaOverwriteStep, overwrite}
import pocket.PocketImperative.{Witnesses, lemmaWidth}
import pocket.specification.BitVectors.xor
import scala.annotation.tailrec
import stainless.annotation.{ghost, inlineOnce, opaque, pure}
import stainless.collection.{Cons, List, Nil}
import stainless.lang.{BigInt, StaticChecks, decreases, ghost => ghostExpr, old, requireWitness, unfold}
import stainless.lang.StaticChecks.Ensuring
import stainless.proof.check

/** A fixed-width field in natural order, either a raw input or the changes to apply to a mask. */
object DecoderVectors {
  @ghost @pure @opaque
  private def remaining(src: List[Boolean], pos: BigInt, base: List[Boolean], i: BigInt,
                        toggle: Boolean): List[Boolean] = {
    require(0 <= i && i <= base.size && 0 <= pos && pos + base.size - i <= src.size)
    val bits = src.drop(pos).take(base.size - i)
    if toggle then xor(bits, base.drop(i)) else bits
  }.ensuring(_.size == base.size - i)

  @ghost @opaque @inlineOnce
  private def lemmaRemaining(src: List[Boolean], pos: BigInt, base: List[Boolean], i: BigInt,
                             toggle: Boolean): Unit = {
    require(0 <= i && i < base.size && 0 <= pos && pos + base.size - i <= src.size)
    lemmaDropCons(src, pos)
    lemmaDropCons(base, i)
    unfold(remaining(src, pos, base, i, toggle))
    unfold(remaining(src, pos + 1, base, i + 1, toggle))
  }.ensuring(_ => remaining(src, pos, base, i, toggle) ==
    Cons(src(pos) != (toggle && base(i)), remaining(src, pos + 1, base, i + 1, toggle)))

  @tailrec
  private def readFrom(src: BitArray, pos: Int, base: BitArray, i: Int, toggle: Boolean, out: BitArray): Unit = {
    StaticChecks.require(src.valid && base.valid && out.valid && base.size == out.size)
    require(0 <= i && i <= out.size && 0 <= pos && pos <= src.size - (out.size - i))
    requireWitness(readFrom(Witnesses.bits(8), 0, Witnesses.bits(8), 0, true, Witnesses.bits(8)))
    decreases(out.size - i)
    ghostExpr {
      lemmaWidth(src, src.size)
      lemmaWidth(base, out.size)
      lemmaWidth(out, out.size)
      compareIntPreservedByToBigInt(i, 0)
      compareIntPreservedByToBigInt(i, out.size)
      compareIntPreservedByToBigInt(pos, 0)
      subtractionIntPreservedByToBigInt(out.size, i)
      subtractionIntPreservedByToBigInt(src.size, out.size - i)
      compareIntPreservedByToBigInt(pos, src.size - (out.size - i))
    }
    @ghost val before = out.toList
    if i < out.size && pos < src.size then {
      val b = src(pos) != (toggle && base(i))
      ghostExpr {
        additionIntPreservedByToBigInt(i, 1)
        additionIntPreservedByToBigInt(pos, 1)
        lemmaRemaining(src.toList, BigInt(pos), base.toList, BigInt(i), toggle)
        val tail = remaining(src.toList, BigInt(pos + 1), base.toList, BigInt(i + 1), toggle)
        lemmaOverwriteStep(before, BigInt(i), b, tail)
      }
      out(i) = b
      ghostExpr {
        val tail = remaining(src.toList, BigInt(pos + 1), base.toList, BigInt(i + 1), toggle)
        check(overwrite(out.toList, BigInt(i + 1), tail) ==
          overwrite(before, BigInt(i), remaining(src.toList, BigInt(pos), base.toList, BigInt(i), toggle)))
      }
      readFrom(src, pos + 1, base, i + 1, toggle, out)
    } else ghostExpr {
      assert(i == out.size)
      check(remaining(src.toList, BigInt(pos), base.toList, BigInt(i), toggle) == Nil[Boolean]())
      lemmaOverwriteEmpty(before, BigInt(i))
    }
  }.ensuring(_ => out.valid && out.size == old(out).size &&
    out.toList == overwrite(old(out).toList, BigInt(i), remaining(src.toList, BigInt(pos), base.toList, BigInt(i), toggle)))

  @opaque @inlineOnce
  def readVector(src: BitArray, pos: Int, base: BitArray, toggle: Boolean, out: BitArray): Unit = {
    StaticChecks.require(src.valid && base.valid && out.valid && base.size == out.size)
    require(0 <= pos && pos <= src.size - out.size)
    requireWitness(readVector(Witnesses.bits(8), 0, Witnesses.bits(8), false, Witnesses.bits(8)))
    ghostExpr {
      lemmaWidth(src, src.size)
      lemmaWidth(base, out.size)
      lemmaWidth(out, out.size)
      compareIntPreservedByToBigInt(pos, 0)
      subtractionIntPreservedByToBigInt(src.size, out.size)
      compareIntPreservedByToBigInt(pos, src.size - out.size)
      unfold(remaining(src.toList, BigInt(pos), base.toList, 0, toggle))
      lemmaOverwriteAll(out.toList, remaining(src.toList, BigInt(pos), base.toList, 0, toggle))
    }
    readFrom(src, pos, base, 0, toggle, out)
  }.ensuring(_ => out.valid && out.size == old(out).size && {
    val bits = src.toList.drop(BigInt(pos)).take(base.toList.size)
    out.toList == (if toggle then xor(bits, base.toList) else bits)
  })
}
