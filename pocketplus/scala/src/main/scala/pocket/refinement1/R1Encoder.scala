/** The first functional refinement bounds encoder history and removes the decoder clock. */
package pocket.refinement1

import stainless.lang.{BigInt, decreases, ghost => ghostExpr}
import stainless.collection.{Cons, List, ListSpecs, Nil}
import stainless.lang.StaticChecks.{Ensuring, require}
import pocket.specification.Encoder
import pocket.specification.BitVectors.min
import pocket.specification.EncDecUtils.{MAX_R, isAllZero}

/** R1 bounds the clock and history while keeping the specification's packet format. */
object R1Encoder {
  def compVt(s: R1EncoderState, r: BigInt): BigInt = {
    require(0 <= r && r <= MAX_R)
    r + s.zeros.drop(r).takeWhile(b => b).size
  }.ensuring(v => 0 <= v && v <= 15)

  def step(s: R1EncoderState, it: List[Boolean], pt: Boolean, ft: Boolean, rt: Boolean, r: BigInt): (List[Boolean], R1EncoderState) = {
    require(it.size == s.f && 0 <= r && r <= MAX_R)
    require(s.t > r || (ft && rt))
    val (bt, mt) = Encoder.updateVectors(s.f, s.t > 0, s.itMinusOne, s.btMinusOne, s.mtMinusOne, it, pt)
    val d = Encoder.changeVector(s.t > 0, s.mtMinusOne, mt)
    val recent = s.dts.take(r)
    val changes = Cons(d, s.dts)
    ghostExpr {
      ListSpecs.contentSubsetPreservesForall(s.dts, recent, (v: List[Boolean]) => v.size == s.f)
      ListSpecs.contentSubsetPreservesForall(changes, changes.take(MAX_R), (v: List[Boolean]) => v.size == s.f)
    }
    val packet = Encoder.assemblePacket(s.f, it, pt, ft, rt, mt, d, recent, compVt(s, r), s.pts)
    val next = R1EncoderState(min(s.t + 1, 16), s.f, it, bt, mt, changes.take(MAX_R),
      Cons(isAllZero(d), s.zeros).take(15), Cons(pt, s.pts).take(15))
    (packet, next)
  }.ensuring(res => res._2.f == s.f && res._2.t == min(s.t + 1, 16))

  def encodeTrace(s: R1EncoderState, inputs: List[List[Boolean]], pt: List[Boolean],
                  ft: List[Boolean], rt: List[Boolean], rs: List[BigInt]): (List[List[Boolean]], R1EncoderState) = {
    require(inputs.size == pt.size && inputs.size == ft.size && inputs.size == rt.size && inputs.size == rs.size)
    require(inputs.forall(it => it.size == s.f) && Encoder.paramsTraceValid(s.t, ft, rt, rs))
    decreases(inputs)
    inputs match {
      case Nil() => (List[List[Boolean]](), s)
      case Cons(it, tail) =>
        val (packet, next) = step(s, it, pt.head, ft.head, rt.head, rs.head)
        ghostExpr(R1EncoderProof.lemmaClockSaturationPreservesTraceValidity(s.t + 1, next.t, ft.tail, rt.tail, rs.tail))
        val (rest, last) = encodeTrace(next, tail, pt.tail, ft.tail, rt.tail, rs.tail)
        (Cons(packet, rest), last)
    }
  }
}
