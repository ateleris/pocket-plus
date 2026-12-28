package pocket.refinement2

import datastructure.Utils
import pocket.specification.EncoderState
import scala.annotation.tailrec
import stainless.annotation.{ghost, inlineOnce, opaque, pure}
import stainless.collection.{Cons, List, Nil}
import stainless.lang.{BigInt, decreases, ghost => ghostExpr}
import stainless.lang.StaticChecks.Ensuring
import stainless.math.Unsigned.{UShort, toUShort}

/** The last 15 flags of either R1 history (zero changes or new masks), newest in bit 0. */
object FlagHistory {
  @pure
  private def at(bits: UShort, i: Int): Boolean = {
    require(0 <= i && i < 15)
    (bits & (1.toUShort << i.toUShort)) != 0.toUShort
  }

  /** The flags of ages i through n - 1. Unused bits do not contribute, even at startup. */
  @ghost @pure
  private def from(bits: UShort, n: Int, i: Int): List[Boolean] = {
    require(0 <= n && n <= 15 && 0 <= i && i <= 15)
    decreases(15 - i)
    if i >= n then Nil[Boolean]()
    else {
      Utils.additionIntPreservedByToBigInt(i, 1)
      Cons(at(bits, i), from(bits, n, i + 1))
    }
  }.ensuring(res => res.size == (if i >= n then BigInt(0) else BigInt(n) - BigInt(i)))

  @ghost @pure
  def view(bits: UShort, n: Int): List[Boolean] = {
    require(0 <= n && n <= 15)
    from(bits, n, 0)
  }.ensuring(res => res.size == BigInt(n) && (n != 0 || res == Nil[Boolean]()))

  def push(bits: UShort, b: Boolean): UShort =
    ((bits & 0x3fff.toUShort) << 1.toUShort) | (if b then 1.toUShort else 0.toUShort)

  /** Pushing shifts the retained flags one position toward the oldest end. */
  @ghost @opaque @inlineOnce
  private def lemmaPushShiftsFlags(bits: UShort, b: Boolean, n: Int, i: Int): Unit = {
    require(0 <= n && n <= 15 && 0 <= i && i <= 14)
    decreases(14 - i)
    if i < n && i < 14 then {
      assert(at(push(bits, b), i + 1) == at(bits, i))
      Utils.additionIntPreservedByToBigInt(i, 1)
      lemmaPushShiftsFlags(bits, b, n, i + 1)
    }
  }.ensuring(_ => from(push(bits, b), if n < 15 then n + 1 else 15, i + 1) ==
    from(bits, n, i).take(14 - BigInt(i)))

  @ghost @opaque @inlineOnce
  def lemmaPush(bits: UShort, b: Boolean, n: Int): Unit = {
    require(0 <= n && n <= 15)
    lemmaPushShiftsFlags(bits, b, n, 0)
  }.ensuring(_ => view(push(bits, b), if n < 15 then n + 1 else 15) ==
    Cons(b, view(bits, n)).take(15))

  @ghost @opaque @inlineOnce
  private def lemmaDropFlags(bits: UShort, n: Int, i: Int, r: Int): Unit = {
    require(0 <= n && n <= 15 && 0 <= i && i <= r && r <= 7)
    decreases(r - i)
    if i < r && i < n then {
      Utils.additionIntPreservedByToBigInt(i, 1)
      lemmaDropFlags(bits, n, i + 1, r)
    }
  }.ensuring(_ => from(bits, n, i).drop(BigInt(r) - BigInt(i)) == from(bits, n, r))

  /** Skip the run of all-zero changes starting at age i. */
  @tailrec
  private def skipZeros(bits: UShort, n: Int, i: Int): Int = {
    require(0 <= n && n <= 15 && 0 <= i && i <= 15)
    decreases(15 - i)
    if i < n && at(bits, i) then {
      ghostExpr(Utils.additionIntPreservedByToBigInt(i, 1))
      skipZeros(bits, n, i + 1)
    } else i
  }.ensuring(res => i <= res && res <= 15 &&
    BigInt(res) == BigInt(i) + from(bits, n, i).takeWhile(b => b).size)

  /** V_t (blue book equation 14), with n = min(t, 15) and the zero flags as in R1Encoder. */
  def compVt(bits: UShort, n: Int, r: Int): Int = {
    require(0 <= n && n <= 15 && 0 <= r && r <= 7)
    ghostExpr(lemmaDropFlags(bits, n, 0, r))
    skipZeros(bits, n, r)
  }.ensuring(res => r <= res && res <= 15 &&
    BigInt(res) == BigInt(r) + view(bits, n).drop(BigInt(r)).takeWhile(b => b).size)

  @ghost @opaque @inlineOnce
  private def lemmaTwoFlags(seen: Boolean, flag: Boolean, rest: List[Boolean]): Unit = {
    assert(rest.count(b => b == true) >= 0)
  }.ensuring(_ => (Cons(seen, Cons(flag, rest)).count(b => b == true) > 1) ==
    ((seen && flag) || Cons(seen || flag, rest).count(b => b == true) > 1))

  /** Count p_t and the first V_t live history flags. Two set bits suffice for c_t. */
  @tailrec
  @opaque @inlineOnce
  private def repeated(bits: UShort, n: Int, i: Int, limit: Int, seen: Boolean): Boolean = {
    require(0 <= n && n <= 15 && 0 <= i && i <= limit && limit <= 15)
    decreases(limit - i)
    ghostExpr(Utils.compareIntPreservedByToBigInt(i, limit))
    if i >= n || i == limit then false
    else {
      ghostExpr(Utils.additionIntPreservedByToBigInt(i, 1))
      val flag = at(bits, i)
      ghostExpr {
        val tail = from(bits, n, i + 1).take(BigInt(limit) - BigInt(i + 1))
        assert(from(bits, n, i).take(BigInt(limit) - BigInt(i)) == Cons(flag, tail))
        lemmaTwoFlags(seen, flag, tail)
      }
      if seen && flag then true
      else repeated(bits, n, i + 1, limit, seen || flag)
    }
  }.ensuring(res => res == (Cons(seen, from(bits, n, i).take(BigInt(limit) - BigInt(i))).count(b => b == true) > 1))

  def repeatedMask(bits: UShort, n: Int, pt: Boolean, vt: Int): Boolean = {
    require(0 <= n && n <= 15 && 0 <= vt && vt <= 15)
    ghostExpr(Utils.compareIntPreservedByToBigInt(vt, 0))
    repeated(bits, n, 0, vt, pt)
  }.ensuring(res => res == EncoderState.ptSetMoreThanOnce(view(bits, n), pt, BigInt(vt) + 1))
}
