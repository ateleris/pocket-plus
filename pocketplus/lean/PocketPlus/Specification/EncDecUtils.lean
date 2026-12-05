import PocketPlus.Specification.DecoderState

namespace PocketPlus.Specification.EncDecUtils

def isAllZero (bits : Bits) : Bool :=
  bits.all (! ·)

/-- Maximum robustness level in CCSDS 124.0-B-1, section 3.3.2. -/
def maxR : Nat := 7

/-- The first packet transmits both the full mask and the uncompressed input. -/
def inSync (s : EncoderState) (st : DecoderState) : Prop :=
  s.t = st.t ∧ s.f = st.f ∧ (s.t = 0 ∨ DecoderState.decoderView s = st)

theorem inSync_decoderView (s : EncoderState) : inSync s (DecoderState.decoderView s) :=
  ⟨rfl, rfl, Or.inr rfl⟩

end PocketPlus.Specification.EncDecUtils
