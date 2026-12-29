package pocket.refinement2

import datastructure.Utils
import datastructure.arrays.BitArray
import pocket.PocketImperative.{Errors, Layout, allZeroFrom, copyBits, lemmaWidth}
import pocket.PocketImperative.Witnesses.bits
import pocket.imperative.RunLengthEncDecMut.prefix
import pocket.refinement1.R1Encoder
import pocket.refinement2.Clock.{historySize, nextTime}
import pocket.specification.{Encoder, EncoderState}
import stainless.annotation.{cCode, ghost, inlineOnce, opaque}
import stainless.collection.{List, ListSpecs}
import stainless.lang.{BigInt, StaticChecks, ghost => ghostExpr, old, requireWitness, unfold}
import stainless.lang.StaticChecks.Ensuring
import stainless.math.Unsigned.toUShort

/** GenC entry points of the encoder. Each step refines R1Encoder.step on the compacted state. */
object R2Encoder {
  /** Starts a stream: resets `st` to time step 0 with initial mask M_0 (blue book 4.1). Calling it again
    * restarts the stream.
    *
    * @param st encoder state, sized by the caller for its f; every non-scratch field is overwritten
    * @param initialMask initial mask M_0, of `st.f` bits
    */
  @cCode.`export`
  def encoderInit(st: R2EncoderState, initialMask: BitArray): Unit = {
    StaticChecks.require(initialMask.valid)
    require(initialMask.size == st.f)
    requireWitness(encoderInit(R2EncoderState.witness(), bits(8)))
    ghostExpr(st.lemmaInvariant())
    st.t = 0
    ghostExpr(lemmaWidth(st.lastInput, st.f))
    st.lastInput.clear()
    copyBits(initialMask, st.mask)
    ghostExpr(lemmaWidth(st.build, st.f))
    st.build.clear()
    st.changeHistory.clear()
    st.historyHead = 0
    st.changeHistoryZero = 0.toUShort
    st.newMaskHistory = 0.toUShort
    ghostExpr(unfold(R2EncoderState.compact(st)))
  }.ensuring(_ => {
    val s = R2EncoderState.compact(st)
    val zero = List.fill(BigInt(st.f))(false)
    initialMask.toList == old(initialMask).toList &&
      st.t == 0 && s.t == 0 && s.f == BigInt(st.f) &&
      s.itMinusOne == zero && s.btMinusOne == zero && s.mtMinusOne == initialMask.toList &&
      s.dts.isEmpty && s.zeros.isEmpty && s.pts.isEmpty
  })

  /** Read V_t before committing the current change. */
  def computeVt(st: R2EncoderState, robustnessT: Int): Int = {
    require(0 <= robustnessT && robustnessT <= Layout.MaxR)
    requireWitness(computeVt(R2EncoderState.witness(), 0))
    ghostExpr {
      st.lemmaInvariant()
      Utils.compareIntPreservedByToBigInt(robustnessT, 0)
      Utils.compareIntPreservedByToBigInt(robustnessT, Layout.MaxR)
    }
    FlagHistory.compVt(st.changeHistoryZero, historySize(st.t, 15), robustnessT)
  }.ensuring(v => robustnessT <= v && v <= 15 && BigInt(v) == R1Encoder.compVt(R2EncoderState.compact(st), BigInt(robustnessT)))

  /** Commit the state part of an encoding step after the packet fits. Only the proof
    * needs f_t, r_t and R_t, since none of them affects the next state.
    *
    * With pt = false this is also the mask-update-only step: when an input vector is sent raw
    * instead of o_t, the encoder still updates its mask, with p_t = 0 (red book 6.2, case 2).
    * The export is part of the generated C API for this reason. */
  @cCode.`export`
  @opaque @inlineOnce
  def advanceEncoder(st: R2EncoderState, input: BitArray, pt: Boolean,
                     @ghost ft: Boolean, @ghost rt: Boolean, @ghost r: BigInt): Unit = {
    StaticChecks.require(input.valid)
    require(input.size == st.f)
    StaticChecks.require(0 <= r && r <= Layout.MaxR && (BigInt(st.t) > r || (ft && rt)))
    requireWitness(advanceEncoder(R2EncoderState.witness(), bits(8), false, true, true, BigInt(0)))
    @ghost val before = R2EncoderState.compact(st)
    ghostExpr {
      st.lemmaInvariant()
      Utils.compareIntPreservedByToBigInt(st.t, 0)
      Clock.lemmaHistorySizeAfterStep(st.t, Layout.HistoryVectors)
      Clock.lemmaHistorySizeAfterStep(st.t, 15)
    }
    EncoderVectors.update(st.t > 0, st.lastInput, st.build, st.mask, input, pt, st.xt)
    val zero = allZeroFrom(st.xt, 0)
    ghostExpr {
      FlagHistory.lemmaPush(st.changeHistoryZero, zero, historySize(st.t, 15))
      FlagHistory.lemmaPush(st.newMaskHistory, pt, historySize(st.t, 15))
    }
    st.historyHead = ChangeHistory.push(st.changeHistory, st.historyHead, st.xt, historySize(st.t, Layout.HistoryVectors))
    st.changeHistoryZero = FlagHistory.push(st.changeHistoryZero, zero)
    st.newMaskHistory = FlagHistory.push(st.newMaskHistory, pt)
    copyBits(input, st.lastInput)
    st.t = nextTime(st.t)
    ghostExpr(unfold(R1Encoder.step(before, input.toList, pt, ft, rt, r)))
  }.ensuring(_ => input.toList == old(input).toList &&
    R2EncoderState.compact(st) == R1Encoder.step(R2EncoderState.compact(old(st)), input.toList, pt, ft, rt, r)._2)

  /** One compression step (blue book sections 4 and 5.3): writes o_t into `out` and returns its length
    * in bits, or [[Errors.ErrCapacity]] if `out` is too small, in which case only scratch and output bits may change.
    *
    * @param st encoder state at time step t, updated in place to the state at t+1
    * @param input input vector I_t, of `st.f` bits
    * @param newMaskFlag p_t, new-mask flag (blue book 3.3.2)
    * @param sendMaskFlag f_t, send-mask flag (blue book 3.3.2); must be set while t <= R_t
    * @param uncompressedFlag r_t, uncompressed flag (blue book 3.3.2); must be set while t <= R_t
    * @param robustnessT R_t, robustness level of this step (blue book 3.3.2), free to change at every step
    * @param out output buffer receiving o_t from bit 0; its size is the number of bits the call may write
    */
  @cCode.`export`
  def encodeStep(
      st: R2EncoderState,
      input: BitArray,
      newMaskFlag: Boolean,
      sendMaskFlag: Boolean,
      uncompressedFlag: Boolean,
      robustnessT: Int,
      out: BitArray
  ): Int = {
    StaticChecks.require(input.valid && out.valid)
    require(input.size == st.f)
    require(0 <= robustnessT && robustnessT <= Layout.MaxR)
    require(st.t > robustnessT || (sendMaskFlag && uncompressedFlag)) // blue book 3.3.2 c) and d); exact, as t saturates above MaxR
    require(out.size <= Layout.maxOutputBits(Layout.MaxF))
    requireWitness(encodeStep(R2EncoderState.witness(), bits(8), false, true, true, 0, bits(128)))
    @ghost val before = R2EncoderState.compact(st)
    @ghost val r = BigInt(robustnessT)
    ghostExpr {
      st.lemmaInvariant()
      lemmaWidth(input, st.f)
      Utils.compareIntPreservedByToBigInt(robustnessT, 0)
      Utils.compareIntPreservedByToBigInt(robustnessT, Layout.MaxR)
      Utils.compareIntPreservedByToBigInt(st.t, robustnessT)
      Utils.compareIntPreservedByToBigInt(st.t, 0)
      unfold(R2EncoderState.compact(st))
    }
    val vt = computeVt(st, robustnessT)
    val repeated = FlagHistory.repeatedMask(st.newMaskHistory, historySize(st.t, 15), newMaskFlag, vt)
    ghostExpr {
      assert(BigInt(vt) == R1Encoder.compVt(before, r))
      assert(repeated == EncoderState.ptSetMoreThanOnce(before.pts, newMaskFlag, BigInt(vt) + 1))
    }
    // Preview M_t and D_t without committing. Accumulating the recent changes in
    // D_t gives X_t in natural order, ready for the backwards RLE scan.
    EncoderVectors.preview(st.t > 0, st.lastInput, st.build, st.mask, input, newMaskFlag, st.yt, st.xt)
    @ghost val recent = before.dts.take(r)
    ghostExpr {
      lemmaWidth(st.xt, st.f)
      lemmaWidth(st.yt, st.f)
      val mt = Encoder.updateVectors(before.f, before.t > 0, before.itMinusOne,
        before.btMinusOne, before.mtMinusOne, input.toList, newMaskFlag)._2
      assert(st.yt.toList == mt)
      assert(st.xt.toList == Encoder.changeVector(before.t > 0, before.mtMinusOne, mt))
      ListSpecs.contentSubsetPreservesForall(before.dts, recent, (v: List[Boolean]) => v.size == before.f)
      PacketWriter.lemmaPacketEquivalent(input.toList, newMaskFlag, sendMaskFlag, uncompressedFlag,
        st.yt.toList, st.xt.toList, recent, BigInt(vt), before.pts)
      unfold(R1Encoder.step(before, input.toList, newMaskFlag, sendMaskFlag, uncompressedFlag, r))
    }
    ChangeHistory.includeRecent(st.changeHistory, st.historyHead, historySize(st.t, Layout.HistoryVectors), robustnessT, st.xt)
    @ghost val packet = R1Encoder.step(before, input.toList, newMaskFlag, sendMaskFlag, uncompressedFlag, r)._1
    ghostExpr {
      lemmaWidth(st.xt, st.f)
      Utils.compareIntPreservedByToBigInt(vt, 0)
      Utils.compareIntPreservedByToBigInt(vt, 15)
      assert(PacketWriter.packet(input.toList, st.yt.toList, st.xt.toList, BigInt(vt), repeated, sendMaskFlag, uncompressedFlag) == packet)
    }
    val end = PacketWriter.writePacket(input, st.yt, st.xt, vt, repeated, sendMaskFlag, uncompressedFlag, out)
    ghostExpr {
      unfold(R2EncoderState.compact(st))
      assert(R2EncoderState.compact(st) == before)
      if end < 0 then assert(end == Errors.ErrCapacity && packet.size > BigInt(out.size))
      else assert(end <= out.size && prefix(out, end) == packet)
    }
    if end >= 0 then advanceEncoder(st, input, newMaskFlag, sendMaskFlag, uncompressedFlag, r)
    end
  }.ensuring(res => {
    val before = R2EncoderState.compact(old(st))
    val (packet, next) = R1Encoder.step(before, old(input).toList, newMaskFlag, sendMaskFlag, uncompressedFlag, BigInt(robustnessT))
    out.valid && out.size == old(out).size && input.toList == old(input).toList &&
      (if res == Errors.ErrCapacity then packet.size > BigInt(out.size) && R2EncoderState.compact(st) == before
       else 0 <= res && res <= out.size && prefix(out, res) == packet && R2EncoderState.compact(st) == next)
  })
}
