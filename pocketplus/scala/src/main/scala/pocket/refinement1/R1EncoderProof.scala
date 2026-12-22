package pocket.refinement1

import stainless.lang.{BigInt, decreases}
import stainless.annotation.{ghost, inlineOnce, opaque}
import stainless.collection.{Cons, List, Nil}
import stainless.lang.StaticChecks.{Ensuring, require}
import pocket.ListLemmas
import pocket.specification.{Encoder, EncoderState}
import pocket.specification.BitVectors.min
import pocket.specification.EncDecUtils.{MAX_R, isAllZero}
import R1EncoderState.compact
import R1Encoder.step

/** Projection preserves each emitted packet and commutes with the state transition. */
object R1EncoderProof {
  /** One step emits the same packet and preserves the projection, even when R_t changes. */
  @ghost @inlineOnce @opaque
  def lemmaR1StepEquivalent(s: EncoderState, it: List[Boolean], pt: Boolean, ft: Boolean, rt: Boolean, r: BigInt): Unit = {
    require(it.size == s.f && 0 <= r && r <= MAX_R)
    require(s.t > r || (ft && rt))
    s.lemmaInvariant()
    ListLemmas.lemmaTakeSmallerSameAsLargerThenSmaller(s.dts, MAX_R, r)
    ListLemmas.lemmaMapPreservesDropTakeWhileSize(s.dts, r, isAllZero)
    val (_, _, _, d) = Encoder.outputVector(s, it, pt, ft, rt, r)
    val changes = Cons(d, s.dts)
    ListLemmas.lemmaTakeSmallerSameAsLargerThenSmaller(s.dts, MAX_R, MAX_R - 1)
    ListLemmas.lemmaTakeSmallerSameAsLargerThenSmaller(changes, 15, MAX_R)
    ListLemmas.lemmaTakeMapCommute(changes, 15, isAllZero)
    ListLemmas.lemmaTakeCappedAtSizeBound(changes, 15, s.t + 1)
    ListLemmas.lemmaTakeCappedAtSizeBound(Cons(pt, s.pts), 15, s.t + 1)
  }.ensuring { _ =>
    val (packet, next) = Encoder.step(s, it, pt, ft, rt, r)
    step(compact(s), it, pt, ft, rt, r) == (packet, compact(next))
  }

  /** Saturation preserves the specification's startup constraint on every remaining step. */
  @ghost
  def lemmaClockSaturationPreservesTraceValidity(t: BigInt, u: BigInt, ft: List[Boolean],
                                                 rt: List[Boolean], rs: List[BigInt]): Unit = {
    require(min(t, 16) == min(u, 16))
    require(ft.size == rt.size && ft.size == rs.size)
    decreases(ft)
    ft match {
      case Nil() => ()
      case Cons(_, tail) =>
        lemmaClockSaturationPreservesTraceValidity(t + 1, u + 1, tail, rt.tail, rs.tail)
    }
  }.ensuring(_ => Encoder.paramsTraceValid(t, ft, rt, rs) == Encoder.paramsTraceValid(u, ft, rt, rs))

  /** Projection preserves the entire packet sequence and commutes with the final state update. */
  @ghost @inlineOnce @opaque
  def lemmaR1EncodeTraceEquivalent(s: EncoderState, inputs: List[List[Boolean]], pt: List[Boolean],
                                   ft: List[Boolean], rt: List[Boolean], rs: List[BigInt]): Unit = {
    require(inputs.size == pt.size && inputs.size == ft.size && inputs.size == rt.size && inputs.size == rs.size)
    require(inputs.forall(it => it.size == s.f) && Encoder.paramsTraceValid(s.t, ft, rt, rs))
    decreases(inputs)
    lemmaClockSaturationPreservesTraceValidity(s.t, compact(s).t, ft, rt, rs)
    inputs match {
      case Nil() => ()
      case Cons(it, tail) =>
        lemmaR1StepEquivalent(s, it, pt.head, ft.head, rt.head, rs.head)
        val (_, next) = Encoder.step(s, it, pt.head, ft.head, rt.head, rs.head)
        lemmaR1EncodeTraceEquivalent(next, tail, pt.tail, ft.tail, rt.tail, rs.tail)
    }
  }.ensuring { _ =>
    val (packets, last) = Encoder.encodeTrace(s, inputs, pt, ft, rt, rs)
    Encoder.paramsTraceValid(compact(s).t, ft, rt, rs) &&
      R1Encoder.encodeTrace(compact(s), inputs, pt, ft, rt, rs) == (packets, compact(last))
  }
}
