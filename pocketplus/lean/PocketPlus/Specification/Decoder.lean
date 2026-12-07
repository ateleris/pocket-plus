import PocketPlus.Specification.EncDecUtils

namespace PocketPlus.Specification.Decoder

open BitVectors (xor or not maskFromDiff hammingWeight)
open EncDecUtils (isAllZero)
open RunLengthEncDec (bitInsertionFunction bitInsertionFunction_length countDecodePrefix
  decodeNBits runLengthDecodePrefix runLengthDecodePrefix_length takeBits takeBits_length)

abbrev SizedBits (width : Nat) := {bits : Bits // bits.length = width}

/-- Split a complete fixed-width field from the remaining packet. -/
def takeField (width : Nat) (packet : Bits) : Option (SizedBits width × Bits) :=
  match h : takeBits width packet with
  | none => none
  | some (field, rest) => some (⟨field, takeBits_length h⟩, rest)

/-- Decode an RLE field and retain the suffix for the other fields. -/
def decodeRunLengthField (width : Nat) (packet : Bits) : Option (SizedBits width × Bits) :=
  match h : runLengthDecodePrefix packet width with
  | none => none
  | some (field, rest) => some (⟨field, runLengthDecodePrefix_length h⟩, rest)

structure Header (width : Nat) where
  changes : SizedBits width
  mask : SizedBits width
  ct : Bool
  dt : Bool

def takeFlag : Bits → Option (Bool × Bits)
  | [] => none
  | flag :: rest => some (flag, rest)

/-- Recover the mask from h_t if the packet has no explicit mask. -/
def recoverMask (st : DecoderState) (xt : SizedBits st.f)
    (vt : Nat) (yt : SizedBits (hammingWeight xt.val)) : SizedBits st.f :=
  if vt = 0 ∨ isAllZero xt.val = true then
    ⟨xor st.mtMinusOne xt.val.reverse (by simp [st.maskWidth, xt.property]), by
      simp [st.maskWidth]⟩
  else
    let oldMask := (not st.mtMinusOne).reverse
    have hOld : oldMask.length = xt.val.length := by
      simp [oldMask, st.maskWidth, xt.property]
    let invertedMask := bitInsertionFunction oldMask xt.val yt.val hOld yt.property
    ⟨(not invertedMask).reverse, by
      simp [invertedMask, bitInsertionFunction_length, oldMask, st.maskWidth]⟩

/-- Decode the variable-width fields of h_t. -/
def decodeHeader (st : DecoderState) (packet : Bits) : Option (Header st.f × Bits) := do
  let (xt, afterXt) ← decodeRunLengthField st.f packet
  let (vtBits, afterVt) ← takeField 4 afterXt
  let vt := decodeNBits vtBits.val
  let (et, afterEt) ←
    if vt = 0 ∨ isAllZero xt.val = true then some (false, afterVt) else takeFlag afterVt
  let (yt, afterKt) ←
    if et then takeField (hammingWeight xt.val) afterEt
    else some (⟨List.replicate (hammingWeight xt.val) false, by simp⟩, afterEt)
  let (ct, afterCt) ←
    if et && !yt.val.isEmpty then takeFlag afterKt else some (false, afterKt)
  let (dt, afterHt) ← takeFlag afterCt
  return (⟨xt, recoverMask st xt vt yt, ct, dt⟩, afterHt)

/-- Read an explicit mask from q_t when f_t is set. -/
def decodeMask (header : Header width) (packet : Bits) :
    Option (Bool × SizedBits width × Bits) := do
  if header.dt then
    return (false, header.mask, packet)
  let (ft, rest) ← takeFlag packet
  if ft then
    let (difference, afterQt) ← decodeRunLengthField width rest
    let mask := maskFromDiff difference.val.reverse
    return (true, ⟨mask, by simp [mask, difference.property]⟩, afterQt)
  else
    return (false, header.mask, rest)

/-- Read u_t and require that it consumes the remaining bits of the packet. -/
def decodeInput (st : DecoderState) (header : Header st.f) (ft : Bool)
    (mask : SizedBits st.f) (packet : Bits) : Option (SizedBits st.f) := do
  let (rt, rest) ← if header.dt then some (false, packet) else takeFlag packet
  if rt then
    let (count, it) ← countDecodePrefix rest
    if h : count = st.f ∧ it.length = st.f then return ⟨it, h.2⟩ else none
  else
    let selector : SizedBits st.f :=
      if (header.dt || ft) && header.ct then
        ⟨or header.changes.val.reverse mask.val (by
          simp [header.changes.property, mask.property]), by simp [header.changes.property]⟩
      else mask
    if hCount : rest.length = hammingWeight selector.val then
      have hWidth : st.itMinusOne.length = selector.val.length :=
        st.inputWidth.trans selector.property.symm
      let it := bitInsertionFunction st.itMinusOne selector.val rest hWidth hCount
      return ⟨it, by simp [it, bitInsertionFunction_length, st.inputWidth]⟩
    else
      none

/-- Parse one whole packet and retain the size proofs for the reconstructed vectors. -/
def decodeOutput (st : DecoderState) (packet : Bits) :
    Option (SizedBits st.f × SizedBits st.f) := do
  let (header, afterHt) ← decodeHeader st packet
  let (ft, mask, afterQt) ← decodeMask header afterHt
  let it ← decodeInput st header ft mask afterQt
  return (it, mask)

/-- Parse o_t = h_t ++ q_t ++ u_t, returning I_t and M_t. -/
def decodeOutputVector (st : DecoderState) (packet : Bits) : Option (Bits × Bits) :=
  (decodeOutput st packet).map fun (it, mask) => (it.val, mask.val)

theorem decodeOutputVector_lengths {st : DecoderState} {packet it mask : Bits}
    (h : decodeOutputVector st packet = some (it, mask)) :
    it.length = st.f ∧ mask.length = st.f := by
  unfold decodeOutputVector at h
  cases hOutput : decodeOutput st packet with
  | none => simp [hOutput] at h
  | some out =>
    rcases out with ⟨decoded, newMask⟩
    simp [hOutput] at h
    exact ⟨h.1 ▸ decoded.property, h.2 ▸ newMask.property⟩

/-- Consume one packet. A malformed packet leaves the original state unchanged. -/
def step (st : DecoderState) (packet : Bits) : Option Bits × DecoderState :=
  match decodeOutput st packet with
  | none => (none, st)
  | some (it, mask) =>
    (some it.val, ⟨st.t + 1, st.f, it.val, mask.val, st.width, it.property, mask.property⟩)

theorem step_spec (st : DecoderState) (packet : Bits) :
    match step st packet with
    | (none, next) => next = st
    | (some it, next) =>
      next.t = st.t + 1 ∧ next.f = st.f ∧ next.itMinusOne = it ∧ it.length = st.f := by
  cases h : decodeOutput st packet with
  | none => simp [step, h]
  | some out =>
    rcases out with ⟨it, mask⟩
    simpa [step, h] using it.property

theorem step_preserves_width (st : DecoderState) (packet : Bits) :
    (step st packet).2.f = st.f := by
  unfold step
  split <;> rfl

theorem step_of_decodeOutputVector {st : DecoderState} {packet it mask : Bits}
    (h : decodeOutputVector st packet = some (it, mask)) :
    step st packet = (some it,
      ⟨st.t + 1, st.f, it, mask, st.width, (decodeOutputVector_lengths h).1,
        (decodeOutputVector_lengths h).2⟩) := by
  unfold decodeOutputVector at h
  unfold step
  cases hOutput : decodeOutput st packet with
  | none => simp [hOutput] at h
  | some out =>
    rcases out with ⟨decoded, newMask⟩
    simp [hOutput] at h
    rcases h with ⟨rfl, rfl⟩
    rfl

/-- Decode one result per packet and continue after malformed packets. -/
def decodeTrace (st : DecoderState) : List Bits → List (Option Bits) × DecoderState
  | [] => ([], st)
  | packet :: rest =>
    let (it, next) := step st packet
    let (decoded, finalState) := decodeTrace next rest
    (it :: decoded, finalState)

theorem decodeTrace_spec (st : DecoderState) (packets : List Bits) :
    (decodeTrace st packets).1.length = packets.length ∧
    (decodeTrace st packets).2.f = st.f := by
  induction packets generalizing st with
  | nil => exact ⟨rfl, rfl⟩
  | cons packet rest ih =>
    have hTail := ih (step st packet).2
    have hWidth := step_preserves_width st packet
    exact ⟨congrArg Nat.succ hTail.1, hTail.2.trans hWidth⟩

end PocketPlus.Specification.Decoder
