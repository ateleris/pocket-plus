package pocket.specification

import stainless.lang.{ghost => ghostExpr, Option, None, Some, *}
import stainless.annotation.*
import stainless.collection.*
import stainless.lang.StaticChecks.*

object ListUtils {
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
}
