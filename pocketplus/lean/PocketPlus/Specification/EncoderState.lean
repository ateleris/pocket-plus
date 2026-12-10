import PocketPlus.Specification.RunLengthEncDec

namespace PocketPlus.Specification

/-- The zero build vector in CCSDS 124.0-B-1, section 4.1. -/
def EncoderState.build0 (f : Nat) : Bits :=
  List.replicate f false

/-- Encoder parameters and state. Both histories are newest first. -/
structure EncoderState where
  t : Nat
  f : Nat
  m0 : Bits
  pts : Bits
  itMinusOne : Bits
  btMinusOne : Bits
  mtMinusOne : Bits
  dts : List Bits
  width : 1 ≤ f ∧ f ≤ RunLengthEncDec.maxF
  m0Width : m0.length = f
  ptHistoryLength : pts.length = min t 15
  inputWidth : itMinusOne.length = f
  buildWidth : btMinusOne.length = f
  initialBuild : t = 0 → btMinusOne = EncoderState.build0 f
  maskWidth : mtMinusOne.length = f
  initialMask : t = 0 → mtMinusOne = m0
  changeWidths : ∀ v ∈ dts, v.length = f
  changeHistoryLength : dts.length = min t 15

namespace EncoderState

def initial (f : Nat) (m0 previous : Bits)
    (hF : 1 ≤ f ∧ f ≤ RunLengthEncDec.maxF)
    (hM0 : m0.length = f) (hPrevious : previous.length = f) : EncoderState where
  t := 0
  f := f
  m0 := m0
  pts := []
  itMinusOne := previous
  btMinusOne := build0 f
  mtMinusOne := m0
  dts := []
  width := hF
  m0Width := hM0
  ptHistoryLength := rfl
  inputWidth := hPrevious
  buildWidth := by simp [build0]
  initialBuild := fun _ => rfl
  maskWidth := hM0
  initialMask := fun _ => rfl
  changeWidths := by simp
  changeHistoryLength := rfl

/-- The current flag and the most recent available flags count toward the window. -/
def ptSetMoreThanOnceInHistory (s : EncoderState) (pt : Bool) (historyLength : Nat)
    (_window : 1 ≤ historyLength ∧ (historyLength ≤ s.pts.length + 1 ∨ s.pts.length = s.t)) :
    Bool :=
  decide (1 < ((pt :: s.pts).take historyLength).count true)

theorem length_build0 (f : Nat) : (build0 f).length = f := by
  simp [build0]

end EncoderState

end PocketPlus.Specification
