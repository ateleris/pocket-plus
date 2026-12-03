package pocket

import stainless.lang.*
import stainless.annotation.*
import stainless.collection.*
import stainless.lang.StaticChecks.*

/** Lemmas about lists, on top of those of the Stainless library (`ListSpecs`). */
object ListLemmas {

  /** Appending an element and then a list is appending the list with that element in front. */
  @ghost @inlineOnce @opaque
  def lemmaAppendCons[A](l: List[A], x: A, tl: List[A]): Unit = {
    ListSpecs.appendAssoc(l, List(x), tl)
    ()
  }.ensuring(_ => (l ++ List(x)) ++ tl == l ++ Cons(x, tl))

  /** Writing element i and taking the first i + 1 elements is taking the first i and appending the value. */
  @ghost @inlineOnce @opaque
  def lemmaUpdatedTakeSnoc[A](l: List[A], i: BigInt, v: A): Unit = {
    require(0 <= i && i < l.size)
    decreases(l)
    l match {
      case Cons(h, tl) if i > 0 => lemmaUpdatedTakeSnoc(tl, i - 1, v)
      case _ => ()
    }
  }.ensuring(_ => l.updated(i, v).take(i + 1) == l.take(i) ++ List(v))

  /** The first i + 1 elements are the first i followed by element i. */
  @ghost @inlineOnce @opaque
  def lemmaTakeSnoc[A](l: List[A], i: BigInt): Unit = {
    require(0 <= i && i < l.size)
    decreases(l)
    l match {
      case Cons(h, tl) if i > 0 => lemmaTakeSnoc(tl, i - 1)
      case _ => ()
    }
  }.ensuring(_ => l.take(i + 1) == l.take(i) ++ List(l(i)))

  /** The first i + 1 elements, reversed, are element i followed by the first i, reversed. */
  @ghost @inlineOnce @opaque
  def lemmaTakeReverseCons[A](l: List[A], i: BigInt): Unit = {
    require(0 <= i && i < l.size)
    lemmaTakeSnoc(l, i)
    ListSpecs.snocReverse(l.take(i), l(i))
    ()
  }.ensuring(_ => l.take(i + 1).reverse == Cons(l(i), l.take(i).reverse))

  // --------------------------------------------------------------- DROP AND TAKEWHILE ---------------------------------------------------------------
  // Moved from the specification, which no longer uses them.

  /** `l.drop(n).drop(m) == l.drop(n + m)`, the standard drop-composition fact. */
  @ghost @inlineOnce @opaque
  def lemmaDropDrop[A](l: List[A], n: BigInt, m: BigInt): Unit = {
    require(n >= 0 && m >= 0)
    decreases(l)
    l match {
      case Nil() => ()
      case Cons(h, t) =>
        if n > 0 then {
          lemmaDropDrop(t, n - 1, m)
          assert(t.drop(n - 1).drop(m) == t.drop(n - 1 + m))
        } else ()
    }
  }.ensuring(_ => l.drop(n).drop(m) == l.drop(n + m))

  /** Among the first k elements, the leading elements that satisfy p are at most as many as in the whole list. */
  @ghost @inlineOnce @opaque
  def lemmaTakeTakeWhileSizeLe[A](l: List[A], k: BigInt, p: A => Boolean): Unit = {
    decreases(l)
    l match {
      case Nil() => ()
      case Cons(h, t) =>
        if k <= 0 then ()
        else if p(h) then {
          lemmaTakeTakeWhileSizeLe(t, k - 1, p)
          assert(t.take(k - 1).takeWhile(p).size <= t.takeWhile(p).size)
        } else ()
    }
  }.ensuring(_ => l.take(k).takeWhile(p).size <= l.takeWhile(p).size)

  /** The same after dropping r elements: taking the first n elements before that does not lengthen the run. */
  @ghost @inlineOnce @opaque
  def lemmaTakeDropTakeWhileSizeLe[A](l: List[A], n: BigInt, r: BigInt, p: A => Boolean): Unit = {
    require(n >= 0 && r >= 0)
    decreases(l)
    l match {
      case Nil() => ()
      case Cons(h, t) =>
        if n <= 0 then ()
        else if r <= 0 then lemmaTakeTakeWhileSizeLe(l, n, p)
        else {
          lemmaTakeDropTakeWhileSizeLe(t, n - 1, r - 1, p)
          assert(t.take(n - 1).drop(r - 1).takeWhile(p).size <= t.drop(r - 1).takeWhile(p).size)
        }
    }
  }.ensuring(_ => l.take(n).drop(r).takeWhile(p).size <= l.drop(r).takeWhile(p).size)

  /** An element added in front lengthens the run of elements satisfying p that starts at index r by at most one. */
  @ghost @inlineOnce @opaque
  def lemmaConsDropTakeWhileSizeDelta[A](x: A, l: List[A], r: BigInt, p: A => Boolean): Unit = {
    require(r >= 0)
    if r > 0 then {
      lemmaDropDrop(l, r - 1, 1)
      assert(l.drop(r - 1).drop(1) == l.drop(r))
      l.drop(r - 1) match {
        case Nil() =>
          assert(l.drop(r) == Nil[A]())
        case Cons(h, t) =>
          assert(Cons(h, t).drop(1) == t)
          assert(l.drop(r) == t)
      }
    } else ()
  }.ensuring(_ => Cons(x, l).drop(r).takeWhile(p).size <= l.drop(r).takeWhile(p).size + 1)
}
