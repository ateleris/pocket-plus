import PocketPlus.Specification.EncoderState

namespace PocketPlus.Specification

/-- The decoder remembers the previous reconstructed input and the previous mask. -/
structure DecoderState where
  t : Nat
  f : Nat
  itMinusOne : Bits
  mtMinusOne : Bits
  width : 1 ≤ f ∧ f ≤ RunLengthEncDec.maxF
  inputWidth : itMinusOne.length = f
  maskWidth : mtMinusOne.length = f

namespace DecoderState

def initial (f : Nat) (previous mask : Bits)
    (hF : 1 ≤ f ∧ f ≤ RunLengthEncDec.maxF)
    (hPrevious : previous.length = f) (hMask : mask.length = f) : DecoderState :=
  ⟨0, f, previous, mask, hF, hPrevious, hMask⟩

/-- The part of the encoder state that can be recovered from the wire. -/
def decoderView (s : EncoderState) : DecoderState :=
  ⟨s.t, s.f, s.itMinusOne, s.mtMinusOne, s.width, s.inputWidth, s.maskWidth⟩

end DecoderState

end PocketPlus.Specification
