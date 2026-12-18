package pocket.refinement1

import stainless.lang.{BigInt, decreases}
import stainless.annotation.{ghost, inlineOnce, opaque}
import stainless.collection.{Cons, List, ListSpecs, Nil}
import stainless.lang.StaticChecks.{Ensuring, require}
import pocket.specification.{Encoder, EncoderState}
import pocket.specification.BitVectors.min
import pocket.specification.EncDecUtils.{MAX_R, isAllZero}
import R1EncoderState.compact
import R1Encoder.step

/** Projection preserves each emitted packet and commutes with the state transition. */
object R1EncoderProof {
  @ghost
  def lemmaTake[A](xs: List[A], n: BigInt, k: BigInt): Unit = {
    require(0 <= k && k <= n)
    decreases(xs)
    xs match {
      case Cons(_, tail) if k > 0 => lemmaTake(tail, n - 1, k - 1)
      case _ => ()
    }
  }.ensuring(_ => xs.take(n).take(k) == xs.take(k))

  @ghost
  def lemmaFlags(ds: List[List[Boolean]], n: BigInt): Unit = {
    require(n >= 0)
    decreases(ds)
    ds match {
      case Cons(_, tail) if n > 0 => lemmaFlags(tail, n - 1)
      case _ => ()
    }
  }.ensuring(_ => ds.take(n).map(isAllZero) == ds.map(isAllZero).take(n))

  /** Skipping r changes and counting the following zero run commutes with projection. */
  @ghost
  def lemmaZeroRun(ds: List[List[Boolean]], r: BigInt): Unit = {
    require(r >= 0)
    decreases(ds)
    ds match {
      case Nil() => ()
      case Cons(d, tail) =>
        if r > 0 then lemmaZeroRun(tail, r - 1)
        else if isAllZero(d) then lemmaZeroRun(tail, 0)
    }
  }.ensuring(_ => ds.drop(r).takeWhile(isAllZero).size == ds.map(isAllZero).drop(r).takeWhile(b => b).size)

  @ghost
  def lemmaHistoryLimit[A](xs: List[A], t: BigInt): Unit = {
    require(xs.size <= t)
    if t < 15 then {
      ListSpecs.appendTakeDrop(xs, Nil[A](), t)
      ListSpecs.appendTakeDrop(xs, Nil[A](), 15)
      ListSpecs.rightUnitAppend(xs)
    }
  }.ensuring(_ => xs.take(min(t, 15)) == xs.take(15))

  /** One step emits the same packet and preserves the projection, even when R_t changes. */
  @ghost @inlineOnce @opaque
  def lemmaStep(s: EncoderState, it: List[Boolean], pt: Boolean, ft: Boolean, rt: Boolean, r: BigInt): Unit = {
    require(it.size == s.f && 0 <= r && r <= MAX_R)
    require(s.t > r || (ft && rt))
    s.lemmaInvariant()
    lemmaTake(s.dts, MAX_R, r)
    lemmaZeroRun(s.dts, r)
    val (_, _, _, d) = Encoder.outputVector(s, it, pt, ft, rt, r)
    val changes = Cons(d, s.dts)
    lemmaTake(s.dts, MAX_R, MAX_R - 1)
    lemmaTake(changes, 15, MAX_R)
    lemmaFlags(changes, 15)
    lemmaHistoryLimit(changes, s.t + 1)
    lemmaHistoryLimit(Cons(pt, s.pts), s.t + 1)
  }.ensuring { _ =>
    val (packet, next) = Encoder.step(s, it, pt, ft, rt, r)
    step(compact(s), it, pt, ft, rt, r) == (packet, compact(next))
  }

  /** Saturation preserves the specification's startup constraint on every remaining step. */
  @ghost
  def lemmaTraceClock(t: BigInt, u: BigInt, ft: List[Boolean], rt: List[Boolean], rs: List[BigInt]): Unit = {
    require(min(t, 16) == min(u, 16))
    require(ft.size == rt.size && ft.size == rs.size)
    decreases(ft)
    ft match {
      case Nil() => ()
      case Cons(_, tail) =>
        lemmaTraceClock(t + 1, u + 1, tail, rt.tail, rs.tail)
    }
  }.ensuring(_ => Encoder.paramsTraceValid(t, ft, rt, rs) == Encoder.paramsTraceValid(u, ft, rt, rs))

  /** Projection preserves the entire packet sequence and commutes with the final state update. */
  @ghost @inlineOnce @opaque
  def lemmaEncodeTrace(s: EncoderState, inputs: List[List[Boolean]], pt: List[Boolean],
                       ft: List[Boolean], rt: List[Boolean], rs: List[BigInt]): Unit = {
    require(inputs.size == pt.size && inputs.size == ft.size && inputs.size == rt.size && inputs.size == rs.size)
    require(inputs.forall(it => it.size == s.f) && Encoder.paramsTraceValid(s.t, ft, rt, rs))
    decreases(inputs)
    lemmaTraceClock(s.t, compact(s).t, ft, rt, rs)
    inputs match {
      case Nil() => ()
      case Cons(it, tail) =>
        lemmaStep(s, it, pt.head, ft.head, rt.head, rs.head)
        val (_, next) = Encoder.step(s, it, pt.head, ft.head, rt.head, rs.head)
        lemmaEncodeTrace(next, tail, pt.tail, ft.tail, rt.tail, rs.tail)
    }
  }.ensuring { _ =>
    val (packets, last) = Encoder.encodeTrace(s, inputs, pt, ft, rt, rs)
    Encoder.paramsTraceValid(compact(s).t, ft, rt, rs) &&
      R1Encoder.encodeTrace(compact(s), inputs, pt, ft, rt, rs) == (packets, compact(last))
  }
}
