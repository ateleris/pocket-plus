package pocket.specification

import stainless.lang.{ghost => ghostExpr, Option, None, Some, *}
import stainless.annotation.*
import stainless.collection.*
import stainless.lang.StaticChecks.*

object ListUtils {
  // Workaround: to be replaced by l.reverse once we use a Stainless release with https://github.com/epfl-lara/stainless/pull/2134.
  /** l.reverse in linear time. The one of the library appends each element at the end, which is quadratic. */
  def reverse[A](l: List[A]): List[A] = {
    ghostExpr(ListSpecs.rightUnitAppend(l.reverse))
    reverseOnto(l, Nil[A]())
  }.ensuring(_ == l.reverse)

  /** The elements of l in reverse order, followed by acc. */
  def reverseOnto[A](l: List[A], acc: List[A]): List[A] = {
    decreases(l)
    l match {
      case Nil() => acc
      case Cons(h, tl) =>
        ghostExpr(ListSpecs.appendAssoc(tl.reverse, List(h), acc))
        reverseOnto(tl, Cons(h, acc))
    }
  }.ensuring(_ == l.reverse ++ acc)

  /** The packet as the encoder concatenates it (left-associated) is the packet as the decoder peels it off (right-associated). */
  @ghost @inlineOnce @opaque
  def lemmaPacketAssoc[A](a: List[A], b: List[A], c: List[A], d: List[A], e: List[A], f: List[A], g: List[A], h: List[A]): Unit = {
    ListSpecs.appendAssoc(g, Nil[A](), h)
    ListSpecs.appendAssoc(a ++ b ++ c ++ d ++ e ++ f, g, h)
    ListSpecs.appendAssoc(a ++ b ++ c ++ d ++ e, f, g ++ h)
    ListSpecs.appendAssoc(a ++ b ++ c ++ d, e, f ++ (g ++ h))
    ListSpecs.appendAssoc(a ++ b ++ c, d, e ++ (f ++ (g ++ h)))
    ListSpecs.appendAssoc(a ++ b, c, d ++ (e ++ (f ++ (g ++ h))))
    ListSpecs.appendAssoc(a, b, c ++ (d ++ (e ++ (f ++ (g ++ h)))))
    ()
  }.ensuring(_ => a ++ b ++ c ++ d ++ e ++ f ++ g ++ h == a ++ (b ++ (c ++ (d ++ (e ++ (f ++ (g ++ h)))))))

  @ghost @inlineOnce @opaque
  def lemmaSplitAtIndexConcatSize[A](l1: List[A], l2: List[A], index: BigInt): Unit = {
    require(l1.size == index)
    l1 match {
      case Nil() => ()
      case Cons(h, tl) => lemmaSplitAtIndexConcatSize(tl, l2, index - 1)
    }

  }.ensuring(_ => (l1 ++ l2).splitAtIndex(index) == (l1, l2))

  @ghost @inlineOnce @opaque
  def lemmaSplitAtIndexSize[A](xs: List[A]): Unit = {
    ListSpecs.rightUnitAppend(xs)
    lemmaSplitAtIndexConcatSize(xs, Nil[A](), xs.size)
  }.ensuring(_ => xs.splitAtIndex(xs.size) == (xs, Nil[A]()))

  /** Splitting inside the first list leaves the second one at the end of the right part. */
  @ghost @inlineOnce @opaque
  def lemmaSplitAtIndexAppendLeft[A](l1: List[A], l2: List[A], index: BigInt): Unit = {
    require(0 <= index && index <= l1.size)
    decreases(l1)
    l1 match {
      case Nil() => ()
      case Cons(h, tl) => if index > 0 then lemmaSplitAtIndexAppendLeft(tl, l2, index - 1)
    }
  }.ensuring(_ => (l1 ++ l2).splitAtIndex(index) == (l1.splitAtIndex(index)._1, l1.splitAtIndex(index)._2 ++ l2))
}
