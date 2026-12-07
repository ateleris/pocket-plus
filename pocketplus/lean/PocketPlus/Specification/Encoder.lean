import PocketPlus.Specification.EncDecUtils

namespace PocketPlus.Specification.Encoder

open BitVectors (xor or orMany not leftShift)
open EncoderState (build0)
open EncDecUtils (isAllZero maxR)
open RunLengthEncDec (bitExtractionFunction countEncode encodeNBits runLengthEncode)

/-- Compute the build and mask vectors (CCSDS 124.0-B-1, section 4.2). -/
def updateMaskAndBuild (s : EncoderState) (it : Bits) (pt : Bool)
    (hInput : it.length = s.f) : Bits × Bits :=
  if s.t = 0 then
    (build0 s.f, s.m0)
  else
    let change := xor it s.itMinusOne (hInput.trans s.inputWidth.symm)
    have changeWidth : change.length = s.f := by simp [change, hInput]
    let build := or change s.btMinusOne (changeWidth.trans s.buildWidth.symm)
    let mask := or change s.mtMinusOne (changeWidth.trans s.maskWidth.symm)
    if pt then (build0 s.f, build) else (build, mask)

theorem updateMaskAndBuild_widths (s : EncoderState) (it : Bits) (pt : Bool)
    (hInput : it.length = s.f) :
    (updateMaskAndBuild s it pt hInput).1.length = s.f ∧
    (updateMaskAndBuild s it pt hInput).2.length = s.f := by
  unfold updateMaskAndBuild
  split
  · simp [EncoderState.length_build0, s.m0Width]
  · cases pt <;> simp [EncoderState.length_build0, hInput]

/-- The change vector D_t (section 4.2.3). -/
def updateChangeVector (s : EncoderState) (mask : Bits) (hMask : mask.length = s.f) : Bits :=
  if s.t = 0 then build0 s.f else xor mask s.mtMinusOne (hMask.trans s.maskWidth.symm)

theorem updateChangeVector_width (s : EncoderState) (mask : Bits) (hMask : mask.length = s.f) :
    (updateChangeVector s mask hMask).length = s.f := by
  unfold updateChangeVector
  split <;> simp [EncoderState.length_build0, hMask]

def compDt (ft rt : Bool) : Bool :=
  !ft && !rt

/-- V_t adds the unchanged cycles immediately preceding the robustness window. -/
def compVt (s : EncoderState) (robustness : Nat) (_h : robustness ≤ maxR) : Nat :=
  if s.t ≤ robustness then robustness
  else robustness + ((s.dts.drop robustness).takeWhile isAllZero).length

theorem compVt_bound (s : EncoderState) (robustness : Nat) (h : robustness ≤ maxR) :
    compVt s robustness h ≤ 15 := by
  unfold compVt
  unfold maxR at h
  split
  · omega
  · have hTake := (List.takeWhile_sublist (l := s.dts.drop robustness) isAllZero).length_le
    rw [List.length_drop, s.changeHistoryLength] at hTake
    omega

theorem compVt_history (s : EncoderState) (robustness : Nat) (h : robustness ≤ maxR) :
    compVt s robustness h ≤ s.pts.length ∨ s.pts.length = s.t := by
  have hBound := compVt_bound s robustness h
  rw [s.ptHistoryLength]
  omega

/-- The wire packet and the vectors needed to advance the encoder by one step. -/
structure Output (width : Nat) where
  packet : Bits
  build : Bits
  mask : Bits
  change : Bits
  buildWidth : build.length = width
  maskWidth : mask.length = width
  changeWidth : change.length = width

/-- Construct the three fields h_t, q_t, and u_t (section 5.3.3). -/
def outputVector (s : EncoderState) (it : Bits) (pt ft rt : Bool) (robustness : Nat)
    (hInput : it.length = s.f) (hRobustness : robustness ≤ maxR) : Output s.f :=
  let buildMask := updateMaskAndBuild s it pt hInput
  let build := buildMask.1
  let mask := buildMask.2
  have widths : build.length = s.f ∧ mask.length = s.f :=
    updateMaskAndBuild_widths s it pt hInput
  let change := updateChangeVector s mask widths.2
  have hChange := updateChangeVector_width s mask widths.2
  let changes := s.dts.take robustness ++ [change]
  have hChanges : ∀ v ∈ changes, v.length = s.f := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact s.changeWidths v (List.mem_of_mem_take hv)
    · simpa [List.mem_singleton.mp hv] using hChange
  let xt := (orMany s.f changes s.width.1 hChanges).reverse
  have hXt : xt.length = s.f := by
    have nonempty : changes ≠ [] := by simp [changes]
    simpa [xt] using BitVectors.length_orMany_of_ne_nil (width := s.f) (vectors := changes)
      (positive := s.width.1) (widths := hChanges) nonempty
  let yt := bitExtractionFunction (not mask).reverse xt (by simp [widths.2, hXt])
  let vt := compVt s robustness hRobustness
  have hVt := compVt_bound s robustness hRobustness
  have vtFits : vt < 2 ^ 4 := by change compVt s robustness hRobustness < 16; omega
  let useExtra := (vt != 0) && !isAllZero xt
  let et := if useExtra then [!isAllZero yt] else []
  let kt := if useExtra && !isAllZero yt then yt else []
  have hHistory := compVt_history s robustness hRobustness
  let ctSet := !kt.isEmpty && s.ptSetMoreThanOnceInHistory pt (vt + 1) (by omega)
  let ct := if kt.isEmpty then [] else [ctSet]
  let dt := compDt ft rt
  let ht := runLengthEncode xt (hXt ▸ s.width.2) ++ encodeNBits vt 4 vtFits ++
    et ++ kt ++ ct ++ [dt]
  let qt := if dt then [] else if ft then
    true :: runLengthEncode (xor mask (leftShift mask) (by simp)).reverse (by
      simpa [widths.2] using s.width.2)
    else [false]
  let selector := if ctSet && (dt || ft) then
    or xt.reverse mask (by simp [hXt, widths.2])
    else mask
  have hSelector : selector.length = s.f := by
    dsimp only [selector]
    split <;> simp [hXt, widths.2]
  let selected := bitExtractionFunction it selector (hInput.trans hSelector.symm)
  let ut := if dt then selected
    else if rt then true :: countEncode s.f s.width ++ it
    else false :: selected
  ⟨ht ++ qt ++ ut, build, mask, change, widths.1, widths.2, hChange⟩

/-- The history holds the newest 15 entries or every entry if fewer have elapsed. -/
private theorem nextHistoryLength {α : Type} (t : Nat) (item : α) (history : List α)
    (h : history.length = min t 15) :
    ((item :: history).take (min (t + 1) 15)).length = min (t + 1) 15 := by
  rw [List.length_take, List.length_cons, h]
  omega

/-- Encode one input and advance the state, with the early-packet rule of section 3.3.2. -/
def step (s : EncoderState) (it : Bits) (pt ft rt : Bool) (robustness : Nat)
    (hInput : it.length = s.f) (hRobustness : robustness ≤ maxR)
    (_hFlags : robustness < s.t ∨ (ft = true ∧ rt = true)) : Bits × EncoderState :=
  let out := outputVector s it pt ft rt robustness hInput hRobustness
  let nextTime := s.t + 1
  (out.packet, {
    t := nextTime
    f := s.f
    m0 := s.m0
    pts := (pt :: s.pts).take (min nextTime 15)
    itMinusOne := it
    btMinusOne := out.build
    mtMinusOne := out.mask
    dts := (out.change :: s.dts).take (min nextTime 15)
    width := s.width
    m0Width := s.m0Width
    ptHistoryLength := nextHistoryLength s.t pt s.pts s.ptHistoryLength
    inputWidth := hInput
    buildWidth := out.buildWidth
    initialBuild := by simp [nextTime]
    maskWidth := out.maskWidth
    initialMask := by simp [nextTime]
    changeWidths := by
      intro v hv
      rcases List.mem_cons.mp (List.mem_of_mem_take hv) with h | h
      · exact h ▸ out.changeWidth
      · exact s.changeWidths v h
    changeHistoryLength := nextHistoryLength s.t out.change s.dts s.changeHistoryLength
  })

/-- Validate runtime inputs before invoking the proof-requiring encoder step. -/
def step? (s : EncoderState) (it : Bits) (pt ft rt : Bool) (robustness : Nat) :
    Option (Bits × EncoderState) :=
  if hInput : it.length = s.f then
    if hRobustness : robustness ≤ maxR then
      if hFlags : robustness < s.t ∨ (ft = true ∧ rt = true) then
        some (step s it pt ft rt robustness hInput hRobustness hFlags)
      else none
    else none
  else none

theorem step_spec (s : EncoderState) (it : Bits) (pt ft rt : Bool) (robustness : Nat)
    (hInput : it.length = s.f) (hRobustness : robustness ≤ maxR)
    (hFlags : robustness < s.t ∨ (ft = true ∧ rt = true)) :
    let next := (step s it pt ft rt robustness hInput hRobustness hFlags).2
    next.t = s.t + 1 ∧ next.itMinusOne = it ∧ next.f = s.f :=
  ⟨rfl, rfl, rfl⟩

/-- Group each input with its flags instead of keeping parallel trace lists. -/
structure Input where
  vector : Bits
  pt : Bool
  ft : Bool
  rt : Bool
  robustness : Nat

def traceValid (width : Nat) (t : Nat) : List Input → Prop
  | [] => True
  | input :: rest =>
    input.vector.length = width ∧ input.robustness ≤ maxR ∧
    (input.robustness < t ∨ (input.ft = true ∧ input.rt = true)) ∧
    traceValid width (t + 1) rest

/-- Encode a valid trace, returning the packets in order and the final state. -/
def encodeTrace (s : EncoderState) (inputs : List Input)
    (h : traceValid s.f s.t inputs) : List Bits × EncoderState :=
  match inputs with
  | [] => ([], s)
  | input :: rest =>
    let result :=
      step s input.vector input.pt input.ft input.rt input.robustness h.1 h.2.1 h.2.2.1
    let (packets, finalState) := encodeTrace result.2 rest h.2.2.2
    (result.1 :: packets, finalState)

theorem encodeTrace_length (s : EncoderState) (inputs : List Input)
    (h : traceValid s.f s.t inputs) : (encodeTrace s inputs h).1.length = inputs.length := by
  induction inputs generalizing s with
  | nil => rfl
  | cons input rest ih =>
    simp only [encodeTrace, List.length_cons, Nat.succ.injEq]
    apply ih

end PocketPlus.Specification.Encoder
