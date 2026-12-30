package pocket.refinement2

import datastructure.Utils.compareIntPreservedByToBigInt
import datastructure.arrays.BitArray
import pocket.PocketImperative.{Layout, lemmaNextBit, lemmaWidth}
import pocket.PocketImperative.Witnesses.bits
import pocket.specification.Decoder
import pocket.specification.BitVectors.{differWhereSelectIsOne, hammingWeight}
import scala.annotation.tailrec
import stainless.annotation.{ghost, inlineOnce, opaque, pure}
import stainless.collection.{Cons, List, Nil}
import stainless.lang.{BigInt, StaticChecks, decreases, ghost => ghostExpr, old, requireWitness, unfold}
import stainless.lang.StaticChecks.Ensuring

/** What the rule on missed vectors reads of a packet besides I_t, M_t and X_t. A packet with f_t = 1 gives the mask
  * twice, as changes in h_t and in full in q_t, and the two must be compatible. Without q_t both flags are true. */
case class PacketHeader(
    var vt: Int,               // V_t
    var ft: Boolean,           // f_t
    var rt: Boolean,           // r_t
    var maskAgrees: Boolean,   // the mask that h_t gives is the one of q_t
    var changesAgree: Boolean  // they are the same at the positions of X_t
)

object PacketHeader {
  /** `header` is Decoder.Header `h` for a packet with these M_t and X_t (in natural order). */
  @ghost @pure @opaque
  def describes(header: PacketHeader, h: Decoder.Header, mt: List[Boolean], x: List[Boolean]): Boolean =
    BigInt(header.vt) == h.vt && header.ft == h.ft && header.rt == h.rt &&
      h.changed == x && h.xtOnes == hammingWeight(x.reverse) &&
      h.maskFromHt.size == x.size && mt.size == x.size &&
      header.maskAgrees == (!h.ft || h.maskFromHt == mt) &&
      header.changesAgree == (!h.ft || !differWhereSelectIsOne(h.maskFromHt, mt, x))

  /** The header that PacketHeader(0, false, false, true, true) describes for zero vectors, for requireWitness. */
  @ghost
  def witness(): Decoder.Header = {
    val zero = bits(8).toList
    val h = Decoder.Header(0, false, false, hammingWeight(zero.reverse), zero, zero)
    lemmaWidth(bits(8), 8)
    unfold(describes(PacketHeader(0, false, false, true, true), h, zero, zero))
    h
  }.ensuring(h => describes(PacketHeader(0, false, false, true, true), h, bits(8).toList, bits(8).toList))

  /** Compare the mask from h_t with the one from q_t. */
  @opaque @inlineOnce
  def compareMasks(header: PacketHeader, fromHeader: BitArray, sent: BitArray, x: BitArray): Unit = {
    StaticChecks.require(fromHeader.valid && sent.valid && x.valid)
    require(sent.size == fromHeader.size && x.size == fromHeader.size && 1 <= x.size && x.size <= Layout.MaxF)
    requireWitness(compareMasks(PacketHeader(0, false, false, true, true), bits(8), bits(8), bits(8)))
    ghostExpr {
      lemmaWidth(fromHeader, x.size)
      lemmaWidth(sent, x.size)
      lemmaWidth(x, x.size)
      if fromHeader.toList == sent.toList then lemmaNoDifference(sent.toList, x.toList)
    }
    header.maskAgrees = equalFrom(fromHeader, sent, 0)
    header.changesAgree = header.maskAgrees || !differFrom(fromHeader, sent, x, 0)
  }.ensuring(_ => header.vt == old(header).vt && header.ft == old(header).ft && header.rt == old(header).rt &&
    header.maskAgrees == (fromHeader.toList == sent.toList) &&
    header.changesAgree == !differWhereSelectIsOne(fromHeader.toList, sent.toList, x.toList))

  @ghost @opaque @inlineOnce
  def lemmaNoDifference(a: List[Boolean], selector: List[Boolean]): Unit = {
    require(a.size == selector.size)
    decreases(selector)
    selector match {
      case Nil() => ()
      case Cons(_, tail) => lemmaNoDifference(a.tail, tail)
    }
  }.ensuring(_ => !differWhereSelectIsOne(a, a, selector))

  @ghost @opaque @inlineOnce
  private def lemmaIndex(a: BitArray, i: Int): Unit = {
    require(a.valid && 0 <= i && i <= a.size)
    requireWitness(lemmaIndex(bits(8), 0))
    lemmaWidth(a, a.size)
    compareIntPreservedByToBigInt(i, 0)
    compareIntPreservedByToBigInt(i, a.size)
    if i < a.size then lemmaNextBit(a, i)
  }.ensuring(_ => (i == a.size) == a.toList.drop(BigInt(i)).isEmpty &&
    a.toList.drop(BigInt(i)).size == BigInt(a.size) - BigInt(i) &&
    (i == a.size || (BigInt(i + 1) == BigInt(i) + 1 && a.toList.drop(BigInt(i)) == Cons(a(i), a.toList.drop(BigInt(i + 1))))))

  /** a and b are the same from bit i onwards. */
  @tailrec
  @opaque @inlineOnce
  private def equalFrom(a: BitArray, b: BitArray, i: Int): Boolean = {
    StaticChecks.require(a.valid && b.valid)
    require(b.size == a.size && 0 <= i && i <= a.size)
    requireWitness(equalFrom(bits(8), bits(8), 0))
    decreases(a.size - i)
    ghostExpr {
      lemmaIndex(a, i)
      lemmaIndex(b, i)
    }
    if i >= a.size then true
    else if a(i) != b(i) then false
    else equalFrom(a, b, i + 1)
  }.ensuring(res => res == (a.toList.drop(BigInt(i)) == b.toList.drop(BigInt(i))))

  /** a and b differ at a position where x is set, from bit i onwards. */
  @tailrec
  @opaque @inlineOnce
  private def differFrom(a: BitArray, b: BitArray, x: BitArray, i: Int): Boolean = {
    StaticChecks.require(a.valid && b.valid && x.valid)
    require(b.size == a.size && x.size == a.size && 0 <= i && i <= a.size)
    requireWitness(differFrom(bits(8), bits(8), bits(8), 0))
    decreases(a.size - i)
    ghostExpr {
      lemmaIndex(a, i)
      lemmaIndex(b, i)
      lemmaIndex(x, i)
    }
    if i >= a.size then false
    else if x(i) && a(i) != b(i) then true
    else differFrom(a, b, x, i + 1)
  }.ensuring(res => {
    lemmaIndex(a, i)
    lemmaIndex(b, i)
    lemmaIndex(x, i)
    res == differWhereSelectIsOne(a.toList.drop(BigInt(i)), b.toList.drop(BigInt(i)), x.toList.drop(BigInt(i)))
  })

  /** X_t is all ones, from bit i onwards. */
  @tailrec
  @opaque @inlineOnce
  def allOnesFrom(x: BitArray, i: Int): Boolean = {
    StaticChecks.require(x.valid)
    require(0 <= i && i <= x.size)
    requireWitness(allOnesFrom(bits(8), 0))
    decreases(x.size - i)
    ghostExpr(lemmaIndex(x, i))
    if i >= x.size then true
    else if !x(i) then false
    else allOnesFrom(x, i + 1)
  }.ensuring(res => {
    val rest = x.toList.drop(BigInt(i))
    res == (hammingWeight(rest) == rest.size)
  })
}
