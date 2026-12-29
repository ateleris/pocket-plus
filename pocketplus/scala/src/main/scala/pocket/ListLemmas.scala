package pocket

import stainless.lang.{BigInt, decreases}
import stainless.annotation.{ghost, inlineOnce, opaque, pure}
import stainless.collection.{Cons, List, ListSpecs, Nil}
import stainless.lang.StaticChecks.{Ensuring, assert, require}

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

  /** Updating index i before reversal updates the mirrored index afterwards. */
  @ghost @inlineOnce @opaque
  def lemmaReverseUpdated[A](xs: List[A], i: BigInt, value: A): Unit = {
    require(0 <= i && i < xs.size)
    decreases(i)
    val j = xs.size - 1 - i
    ListSpecs.appendUpdate(xs.tail.reverse, List(xs.head), j, value)
    if i > 0 then lemmaReverseUpdated(xs.tail, i - 1, value)
  }.ensuring(_ => xs.updated(i, value).reverse == xs.reverse.updated(xs.size - 1 - i, value))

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

  /** Taking a prefix of length n first does not change a subsequent take(k) when k <= n. */
  @ghost @inlineOnce @opaque
  def lemmaTakeSmallerSameAsLargerThenSmaller[A](l: List[A], n: BigInt, k: BigInt): Unit = {
    require(0 <= k && k <= n)
    decreases(l)
    l match {
      case Cons(_, tail) if k > 0 => lemmaTakeSmallerSameAsLargerThenSmaller(tail, n - 1, k - 1)
      case _ => ()
    }
  }.ensuring(_ => l.take(n).take(k) == l.take(k))

  /** Taking at least the length of a list returns the whole list. */
  @ghost @inlineOnce @opaque
  def lemmaTakeAtLeastSize[A](l: List[A], n: BigInt): Unit = {
    require(l.size <= n)
    ListSpecs.appendTakeDrop(l, Nil[A](), n)
    ListSpecs.rightUnitAppend(l)
    ()
  }.ensuring(_ => l.take(n) == l)

  /** Capping n at any upper bound on the list size leaves take(n) unchanged. */
  @ghost @inlineOnce @opaque
  def lemmaTakeCappedAtSizeBound[A](l: List[A], n: BigInt, bound: BigInt): Unit = {
    require(l.size <= bound)
    if bound < n then {
      lemmaTakeAtLeastSize(l, bound)
      lemmaTakeAtLeastSize(l, n)
    }
  }.ensuring(_ => l.take(if bound < n then bound else n) == l.take(n))

  /** Mapping a prefix gives the same result as taking a prefix of the mapped list. */
  @ghost @inlineOnce @opaque
  def lemmaTakeMapCommute[A, B](l: List[A], n: BigInt, f: A => B): Unit = {
    require(n >= 0)
    decreases(l)
    l match {
      case Cons(_, tail) if n > 0 => lemmaTakeMapCommute(tail, n - 1, f)
      case _ => ()
    }
  }.ensuring(_ => l.take(n).map(f) == l.map(f).take(n))

  // --------------------------------------------------------------- DROP AND TAKEWHILE ---------------------------------------------------------------

  /** The run satisfying p at offset r has the same length as the run of true values in l.map(p). */
  @ghost @inlineOnce @opaque
  def lemmaMapPreservesDropTakeWhileSize[A](l: List[A], r: BigInt, p: A => Boolean): Unit = {
    require(r >= 0)
    decreases(l)
    l match {
      case Nil() => ()
      case Cons(h, tail) =>
        if r > 0 then lemmaMapPreservesDropTakeWhileSize(tail, r - 1, p)
        else if p(h) then lemmaMapPreservesDropTakeWhileSize(tail, 0, p)
    }
  }.ensuring(_ => l.drop(r).takeWhile(p).size == l.map(p).drop(r).takeWhile(b => b).size)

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

  /** Replace src.size elements of dst starting at pos, preserving the length. */
  @ghost @pure
  def overwrite[A](dst: List[A], pos: BigInt, src: List[A]): List[A] = {
    require(0 <= pos && pos + src.size <= dst.size)
    decreases(dst)
    if pos == 0 then src ++ dst.drop(src.size)
    else Cons(dst.head, overwrite(dst.tail, pos - 1, src))
  }.ensuring(_.size == dst.size)

  /** A copy into a destination of the same length replaces the entire list. */
  @ghost @opaque @inlineOnce
  def lemmaOverwriteAll[A](dst: List[A], src: List[A]): Unit = {
    require(dst.size == src.size)
    assert(dst.drop(src.size) == Nil[A]())
    ListSpecs.rightUnitAppend(src)
  }.ensuring(_ => overwrite(dst, 0, src) == src)

  @ghost @opaque @inlineOnce
  def lemmaOverwriteEmpty[A](dst: List[A], pos: BigInt): Unit = {
    require(0 <= pos && pos <= dst.size)
    decreases(dst)
    if pos > 0 then lemmaOverwriteEmpty(dst.tail, pos - 1)
  }.ensuring(_ => overwrite(dst, pos, Nil[A]()) == dst)

  @ghost @opaque @inlineOnce
  def lemmaOverwriteStep[A](dst: List[A], pos: BigInt, x: A, xs: List[A]): Unit = {
    require(0 <= pos && pos + xs.size < dst.size)
    decreases(dst)
    if pos > 0 then lemmaOverwriteStep(dst.tail, pos - 1, x, xs)
  }.ensuring(_ => overwrite(dst.updated(pos, x), pos + 1, xs) == overwrite(dst, pos, Cons(x, xs)))

  /** The prefix through the end of a copy consists of the old prefix and the source. */
  @ghost @opaque @inlineOnce
  def lemmaPrefixAfterOverwrite[A](dst: List[A], pos: BigInt, src: List[A]): Unit = {
    require(0 <= pos && pos + src.size <= dst.size)
    decreases(dst)
    if pos > 0 then lemmaPrefixAfterOverwrite(dst.tail, pos - 1, src)
    else ListSpecs.appendTakeDrop(src, dst.drop(src.size), src.size)
  }.ensuring(_ => overwrite(dst, pos, src).take(pos + src.size) == dst.take(pos) ++ src)

  @ghost @opaque @inlineOnce
  def lemmaReadOverwrite[A](dst: List[A], pos: BigInt, src: List[A]): Unit = {
    require(0 <= pos && pos + src.size <= dst.size)
    decreases(dst)
    if pos > 0 then lemmaReadOverwrite(dst.tail, pos - 1, src)
    else ListSpecs.appendTakeDrop(src, dst.drop(src.size), src.size)
  }.ensuring(_ => overwrite(dst, pos, src).drop(pos).take(src.size) == src)

  @ghost @opaque @inlineOnce
  def lemmaOverwritePreservesDisjointSlice[A](dst: List[A], pos: BigInt, src: List[A], start: BigInt, length: BigInt): Unit = {
    require(0 <= pos && pos + src.size <= dst.size && 0 <= start && 0 <= length && start + length <= dst.size)
    require(pos + src.size <= start || start + length <= pos)
    decreases(dst)
    if length == 0 then ()
    else if pos == 0 then {
      ListSpecs.appendTakeDrop(src, dst.drop(src.size), start)
      lemmaDropDrop(dst, src.size, start - src.size)
    } else if start > 0 then
      lemmaOverwritePreservesDisjointSlice(dst.tail, pos - 1, src, start - 1, length)
    else
      lemmaOverwritePreservesDisjointSlice(dst.tail, pos - 1, src, 0, length - 1)
  }.ensuring(_ => overwrite(dst, pos, src).drop(start).take(length) == dst.drop(start).take(length))

  @ghost @opaque @inlineOnce
  def lemmaDropCons[A](xs: List[A], i: BigInt): Unit = {
    require(0 <= i && i < xs.size)
    decreases(xs)
    if i > 0 then lemmaDropCons(xs.tail, i - 1)
  }.ensuring(_ => xs.drop(i) == Cons(xs(i), xs.drop(i + 1)))
}
