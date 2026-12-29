package pocket.specification

import stainless.lang.{ghost => ghostExpr, Option, None, Some, *}
import stainless.annotation.*
import stainless.collection.*
import stainless.lang.StaticChecks.*

/** Bit-vector operations on List[Boolean], shared by the whole specification. */
object BitVectors {
  def xor(a: Boolean, b: Boolean): Boolean = (a && !b) || (!a && b)
  def xor(aa: List[Boolean], bb: List[Boolean]): List[Boolean] = {
    require(aa.size == bb.size)
    aa match {
      case Nil() => Nil()
      case Cons(a, atl) => {
        val (b, btl) = (bb.head, bb.tail)
        xor(a, b) :: xor(atl, btl)
      }
    }
  }.ensuring(res => res.size == aa.size && res.size == bb.size)

  def or(aa: List[Boolean], bb: List[Boolean]): List[Boolean] = {
    require(aa.size == bb.size)
    aa match {
      case Nil() => Nil()
      case Cons(a, atl) => {
        val (b, btl) = (bb.head, bb.tail)
        (a || b) :: or(atl, btl)
      }
    }
  }.ensuring(res => res.size == aa.size && res.size == bb.size)

  def or(bitwidth: BigInt, aas: List[List[Boolean]]): List[Boolean] = {
    require(bitwidth >= 1 && aas.forall(l => l.size == bitwidth))
    decreases(aas)
    aas match {
      case Nil() => Nil()
      case Cons(hd, Nil()) => hd
      case Cons(hd, tl) => or(hd, or(bitwidth, tl))
    }
  }.ensuring(res => if aas.isEmpty then res.isEmpty else res.size == bitwidth)

  def not(aa: List[Boolean]): List[Boolean] = {
    aa match {
      case Nil() => Nil()
      case Cons(a, atl) => (!a) :: not(atl)
    }
  }.ensuring(res => res.size == aa.size)

  def leftShift(aa: List[Boolean]): List[Boolean] = {
    aa match {
      case Nil() => Nil()
      case Cons(a, tl) => tl ++ List(false)
    }
  }.ensuring(res => res.size == aa.size)

  /** Inverse of `xor(m, leftShift(m))`: m_{f-1} = d_{f-1} and m_i = d_i XOR m_{i+1}. */
  def maskFromDiff(dd: List[Boolean]): List[Boolean] = {
    dd match {
      case Nil() => Nil()
      case Cons(d, Nil()) => List(d)
      case Cons(d, dtl) => {
        val mtl = maskFromDiff(dtl)
        xor(d, mtl.head) :: mtl
      }
    }
  }.ensuring(res => res.size == dd.size)

  /** a and b differ at an index where the selector is one. */
  def differWhereSelectIsOne(a: List[Boolean], b: List[Boolean], selector: List[Boolean]): Boolean = {
    require(a.size == selector.size && b.size == selector.size)
    decreases(selector)
    selector match {
      case Nil() => false
      case Cons(sh, stl) => (sh && a.head != b.head) || differWhereSelectIsOne(a.tail, b.tail, stl)
    }
  }

  /** a and b coincide at every index where the selector is zero. */
  @ghost
  def equalWhereSelectIsZero(a: List[Boolean], b: List[Boolean], selector: List[Boolean]): Boolean = {
    require(a.size == selector.size && b.size == selector.size)
    decreases(selector)
    selector match {
      case Nil() => true
      case Cons(sh, stl) => (sh || a.head == b.head) && equalWhereSelectIsZero(a.tail, b.tail, stl)
    }
  }

  /** Every bit set in a is set in b. */
  @ghost
  def subBits(a: List[Boolean], b: List[Boolean]): Boolean = {
    require(a.size == b.size)
    decreases(a)
    a match {
      case Nil() => true
      case Cons(h, tl) => (!h || b.head) && subBits(tl, b.tail)
    }
  }

  /** H(a), the number of '1' bits in a (bluebook section 5.2.4). Named for the same reason as EncDecUtils.isAllZero. */
  def hammingWeight(aa: List[Boolean]): BigInt = aa.count(b => b == true)

  def boolToBigInt(b: Boolean): BigInt = if b then 1 else 0
  def min(a: BigInt, b: BigInt): BigInt = if a < b then a else b
}
