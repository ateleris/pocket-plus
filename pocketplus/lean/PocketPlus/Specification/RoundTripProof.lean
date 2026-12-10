import PocketPlus.Specification.Encoder
import PocketPlus.Specification.Decoder

namespace PocketPlus.Specification.RoundTripProof

open BitVectors

/-- Positions outside the difference mask already agree. -/
theorem equalWhereSelectIsZero_xor (a b : Bits) (width : a.length = b.length) :
    equalWhereSelectIsZero a b (xor a b width) (by simp [width]) := by
  intro i hi h
  have hxor : Bool.xor (a[i]'(by simpa using hi)) (b[i]'(by simpa [← width] using hi)) =
      false := by
    simpa [BitVectors.xor] using h
  cases ha : a[i]'(by simpa using hi) <;>
    cases hb : b[i]'(by simpa [← width] using hi) <;>
    simp_all

/-- Widening a selector preserves agreement outside it. -/
theorem equalWhereSelectIsZero_or (a b x selector : Bits)
    (widths : a.length = selector.length ∧ b.length = selector.length)
    (hx : x.length = selector.length)
    (agrees : equalWhereSelectIsZero a b selector widths) :
    equalWhereSelectIsZero a b (BitVectors.or x selector hx) (by simp [hx, widths]) := by
  intro i hi h
  have hi' : i < selector.length := by simpa [hx] using hi
  have hz : (x[i]'(by simpa [hx] using hi') || selector[i]) = false := by
    simpa [BitVectors.or] using h
  exact agrees i hi' ((Bool.or_eq_false_iff.mp hz).2)

theorem xor_cancel (a b : Bits) (width : a.length = b.length) :
    xor (xor a b width) b (by simpa using width) = a := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp at width
  | cons head tail ih =>
    cases b with
    | nil => simp at width
    | cons head' tail' =>
      have tailWidth : tail.length = tail'.length := by simpa using width
      simp [BitVectors.xor] at ih ⊢
      simp [ih tail' tailWidth]

theorem not_not (bits : Bits) : BitVectors.not (BitVectors.not bits) = bits := by
  induction bits with
  | nil => rfl
  | cons bit rest ih => cases bit <;> simp_all [BitVectors.not]

theorem not_reverse (bits : Bits) :
    BitVectors.not bits.reverse = (BitVectors.not bits).reverse := by
  simp [BitVectors.not]

/-- The decoder's mask reconstruction inverts the encoder's full-mask transform. -/
theorem maskFromDiff_xor_leftShift (mask : Bits) :
    maskFromDiff (xor mask (leftShift mask) (by simp)) = mask := by
  induction mask with
  | nil => rfl
  | cons bit rest ih =>
    cases rest with
    | nil => cases bit <;> rfl
    | cons next rest =>
      simp only [BitVectors.xor] at ih
      change
        maskFromDiff (Bool.xor bit next ::
          List.zipWith Bool.xor (next :: rest) (leftShift (next :: rest))) =
          bit :: next :: rest
      simp [maskFromDiff, ih]

open RunLengthEncDec (countEncode encodeNBits runLengthEncode)

private theorem allZero_build0 (f : Nat) :
    EncDecUtils.isAllZero (EncoderState.build0 f) = true := by
  simp [EncDecUtils.isAllZero, EncoderState.build0]

/-- The first packet sends the full mask and the raw input, with no optional h_t fields. -/
theorem initial_output_packet (s : EncoderState) (it : Bits) (pt : Bool) (robustness : Nat)
    (initial : s.t = 0) (hInput : it.length = s.f) (hRobustness : robustness ≤ EncDecUtils.maxR) :
    (Encoder.outputVector s it pt true true robustness hInput hRobustness).packet =
      runLengthEncode (EncoderState.build0 s.f) (by simpa [EncoderState.build0] using s.width.2) ++
      encodeNBits robustness 4 (by unfold EncDecUtils.maxR at hRobustness; omega) ++
      [false, true] ++
      runLengthEncode (xor s.m0 (leftShift s.m0) (by simp)).reverse
        (by simpa [s.m0Width] using s.width.2) ++
      [true] ++ countEncode s.f s.width ++ it := by
  have history : s.dts = [] := by simpa [initial] using s.changeHistoryLength
  have reverseZero : (EncoderState.build0 s.f).reverse = EncoderState.build0 s.f := by
    simp [EncoderState.build0]
  simp [Encoder.outputVector, Encoder.updateMaskAndBuild, Encoder.updateChangeVector,
    Encoder.compVt, Encoder.compDt, initial, history, reverseZero, allZero_build0,
    List.append_assoc]

private theorem decodeRunLengthField_append (bits suffix : Bits) (width : Nat)
    (bound : bits.length ≤ RunLengthEncDec.maxF) (h : bits.length = width) :
    Decoder.decodeRunLengthField width (runLengthEncode bits bound ++ suffix) =
      some (⟨bits, h⟩, suffix) := by
  subst width
  unfold Decoder.decodeRunLengthField
  have decoded := RunLengthEncDec.runLengthDecodePrefix_runLengthEncode bits bound suffix
  split
  · next hNone => rw [decoded] at hNone; contradiction
  · next field rest hSome =>
      rw [decoded] at hSome
      cases hSome
      rfl

private theorem takeField_encodeNBits (n width : Nat) (fits : n < 2 ^ width) (suffix : Bits) :
    Decoder.takeField width (encodeNBits n width fits ++ suffix) =
      some (⟨encodeNBits n width fits, RunLengthEncDec.encodeNBits_length n width fits⟩, suffix) := by
  unfold Decoder.takeField
  have taken := RunLengthEncDec.takeBits_encodeNBits n width fits suffix
  split
  · next hNone => rw [taken] at hNone; contradiction
  · next field rest hSome =>
      rw [taken] at hSome
      cases hSome
      rfl

/-- The first packet reconstructs both the input and the mask of the encoder. -/
theorem initial_decode_output (s : EncoderState) (it : Bits) (pt : Bool) (robustness : Nat)
    (initial : s.t = 0) (hInput : it.length = s.f) (hRobustness : robustness ≤ EncDecUtils.maxR)
    (decoder : DecoderState) (width : decoder.f = s.f) :
    Decoder.decodeOutputVector decoder
      (Encoder.outputVector s it pt true true robustness hInput hRobustness).packet =
      some (it, s.m0) := by
  rw [initial_output_packet s it pt robustness initial hInput hRobustness]
  simp [Decoder.decodeOutputVector, Decoder.decodeOutput, Decoder.decodeHeader, Decoder.decodeMask,
    Decoder.decodeInput, Decoder.takeFlag, List.append_assoc, width,
    decodeRunLengthField_append, takeField_encodeNBits, EncoderState.length_build0, allZero_build0,
    RunLengthEncDec.countDecodePrefix_countEncode, maskFromDiff_xor_leftShift, hInput, s.m0Width]

/-- The first packet synchronizes a decoder even if its initial input and mask differ. -/
theorem initial_roundTrip (s : EncoderState) (it : Bits) (pt : Bool) (robustness : Nat)
    (initial : s.t = 0) (hInput : it.length = s.f) (hRobustness : robustness ≤ EncDecUtils.maxR)
    (decoder : DecoderState) (time : decoder.t = 0) (width : decoder.f = s.f) :
    let encoded := Encoder.step s it pt true true robustness hInput hRobustness
      (Or.inr ⟨rfl, rfl⟩)
    Decoder.step decoder encoded.1 =
      (some it, DecoderState.decoderView encoded.2) := by
  dsimp only [Encoder.step]
  rw [Decoder.step_of_decodeOutputVector (initial_decode_output s it pt robustness initial hInput
    hRobustness decoder width)]
  simp [DecoderState.decoderView, Encoder.outputVector, Encoder.updateMaskAndBuild, initial, time,
    width]

/-- Lifts single-step round-trip and state synchronization to a valid trace. -/
theorem roundTripTrace_of_step
    (singleStep : ∀ (s : EncoderState) (it : Bits) (pt ft rt : Bool) (robustness : Nat)
      (hInput : it.length = s.f) (hR : robustness ≤ EncDecUtils.maxR)
      (hFlags : robustness < s.t ∨ (ft = true ∧ rt = true)),
      let result := Encoder.step s it pt ft rt robustness hInput hR hFlags
      Decoder.step (DecoderState.decoderView s) result.1 =
        (some it, DecoderState.decoderView result.2))
    (s : EncoderState) (inputs : List Encoder.Input)
    (h : Encoder.traceValid s.f s.t inputs) :
    let (packets, finalState) := Encoder.encodeTrace s inputs h
    Decoder.decodeTrace (DecoderState.decoderView s) packets =
      (inputs.map fun i => some i.vector, DecoderState.decoderView finalState) := by
  induction inputs generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [Encoder.encodeTrace, Decoder.decodeTrace, List.map_cons]
    rw [singleStep]
    have tail := ih (Encoder.step s i.vector i.pt i.ft i.rt i.robustness h.1 h.2.1 h.2.2.1).2 h.2.2.2
    simp only [] at tail
    rw [tail]

end PocketPlus.Specification.RoundTripProof
