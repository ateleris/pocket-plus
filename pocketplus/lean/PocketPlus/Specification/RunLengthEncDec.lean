import PocketPlus.Specification.BitVectors

namespace PocketPlus.Specification.RunLengthEncDec

open BitVectors (hammingWeight)

def maxF : Nat := 65535

private def bitExtractionMsbFirst : Bits → Bits → Bits
  | a :: as, true :: mask => a :: bitExtractionMsbFirst as mask
  | _ :: as, false :: mask => bitExtractionMsbFirst as mask
  | _, _ => []

/-- BE selects bits in order from the least significant selected position to the most significant. -/
def bitExtractionFunction (a mask : Bits) (_width : a.length = mask.length) : Bits :=
  (bitExtractionMsbFirst a mask).reverse

private theorem bitExtractionMsbFirst_length (a mask : Bits) (h : a.length = mask.length) :
    (bitExtractionMsbFirst a mask).length = hammingWeight mask := by
  induction a generalizing mask with
  | nil =>
    cases mask <;> simp_all [bitExtractionMsbFirst, hammingWeight]
  | cons bit bits ih =>
    cases mask with
    | nil => simp at h
    | cons select rest =>
      have hRest : bits.length = rest.length := by simpa using h
      cases select <;> simp [bitExtractionMsbFirst, ih rest hRest]

theorem bitExtractionFunction_length (a mask : Bits) (h : a.length = mask.length) :
    (bitExtractionFunction a mask h).length = hammingWeight mask := by
  simpa [bitExtractionFunction] using bitExtractionMsbFirst_length a mask h

private def bitInsertionMsbFirst : Bits → Bits → Bits → Bits
  | _ :: base, true :: mask, bit :: bits => bit :: bitInsertionMsbFirst base mask bits
  | bit :: base, false :: mask, bits => bit :: bitInsertionMsbFirst base mask bits
  | _, _, _ => []

/-- BI writes the extracted bits back into the selected positions, preserving the other positions. -/
def bitInsertionFunction (base mask bits : Bits) (_width : base.length = mask.length)
    (_count : bits.length = hammingWeight mask) : Bits :=
  bitInsertionMsbFirst base mask bits.reverse

private theorem bitInsertionMsbFirst_length (base mask bits : Bits)
    (h : base.length = mask.length) (hc : bits.length = hammingWeight mask) :
    (bitInsertionMsbFirst base mask bits).length = base.length := by
  induction base generalizing mask bits with
  | nil => simp [bitInsertionMsbFirst]
  | cons bit base ih =>
    cases mask with
    | nil => simp at h
    | cons select mask =>
      have hRest : base.length = mask.length := by simpa using h
      cases select with
      | false =>
        have hcRest : bits.length = hammingWeight mask := by simpa using hc
        simp [bitInsertionMsbFirst, ih mask bits hRest hcRest]
      | true =>
        cases bits with
        | nil => simp at hc
        | cons selected bits =>
          have hcRest : bits.length = hammingWeight mask := by simpa using hc
          simp [bitInsertionMsbFirst, ih mask bits hRest hcRest]

theorem bitInsertionFunction_length (base mask bits : Bits)
    (h : base.length = mask.length) (hc : bits.length = hammingWeight mask) :
    (bitInsertionFunction base mask bits h hc).length = base.length := by
  exact bitInsertionMsbFirst_length base mask bits.reverse h (by simpa using hc)

private theorem bitInsertionMsbFirst_extract
    (input base mask : Bits) (hInput : input.length = mask.length)
    (hBase : base.length = mask.length)
    (hEqual : BitVectors.equalWhereSelectIsZero input base mask ⟨hInput, hBase⟩) :
    bitInsertionMsbFirst base mask (bitExtractionMsbFirst input mask) = input := by
  induction mask generalizing input base with
  | nil =>
    cases input with
    | nil => cases base <;> simp [bitInsertionMsbFirst]
    | cons => simp at hInput
  | cons selected mask ih =>
    cases input with
    | nil => simp at hInput
    | cons bit input =>
      cases base with
      | nil => simp at hBase
      | cons old base =>
        have hInputTail : input.length = mask.length := by simpa using hInput
        have hBaseTail : base.length = mask.length := by simpa using hBase
        have hTail : BitVectors.equalWhereSelectIsZero input base mask
            ⟨hInputTail, hBaseTail⟩ := by
          intro i hi h
          exact hEqual (i + 1) (by simp; omega) h
        cases selected with
        | false =>
          have hHead : bit = old := hEqual 0 (by simp) rfl
          simp [bitInsertionMsbFirst, bitExtractionMsbFirst,
            ih input base hInputTail hBaseTail hTail, hHead]
        | true =>
          simp [bitInsertionMsbFirst, bitExtractionMsbFirst,
            ih input base hInputTail hBaseTail hTail]

/-- Inserting the selected bits of `input` into `base` reconstructs `input` when the
unselected positions already agree. -/
theorem bitInsertionFunction_extract
    (input base mask : Bits) (hInput : input.length = mask.length)
    (hBase : base.length = mask.length)
    (hEqual : BitVectors.equalWhereSelectIsZero input base mask ⟨hInput, hBase⟩) :
    bitInsertionFunction base mask (bitExtractionFunction input mask hInput) hBase
      (bitExtractionFunction_length input mask hInput) = input := by
  simpa [bitInsertionFunction, bitExtractionFunction] using
    bitInsertionMsbFirst_extract input base mask hInput hBase hEqual

/-- Read a fixed-width field and return the remaining packet. -/
def takeBits (n : Nat) (bits : Bits) : Option (Bits × Bits) :=
  let field := bits.take n
  if field.length = n then some (field, bits.drop n) else none

theorem takeBits_length {n : Nat} {bits first rest : Bits}
    (h : takeBits n bits = some (first, rest)) : first.length = n := by
  dsimp only [takeBits] at h
  split at h
  next hn =>
    cases h
    exact hn
  next => contradiction

theorem takeBits_append (field rest : Bits) :
    takeBits field.length (field ++ rest) = some (field, rest) := by
  simp [takeBits]

private def encodeNBitsCore (n : Nat) : Nat → Bits
  | 0 => []
  | k + 1 =>
    if n < 2 ^ k then
      false :: encodeNBitsCore n k
    else
      true :: encodeNBitsCore (n - 2 ^ k) k

/-- Encode a natural number in a fixed number of bits, most significant bit first. -/
def encodeNBits (n width : Nat) (_fits : n < 2 ^ width) : Bits :=
  encodeNBitsCore n width

/-- Decode a most-significant-bit-first natural number. -/
def decodeNBits : Bits → Nat
  | [] => 0
  | bit :: bits => (if bit then 2 ^ bits.length else 0) + decodeNBits bits

theorem decodeNBits_lt (bits : Bits) : decodeNBits bits < 2 ^ bits.length := by
  induction bits with
  | nil => decide
  | cons bit bits ih =>
    cases bit <;> simp [decodeNBits, Nat.pow_succ] <;> omega

@[simp] private theorem encodeNBitsCore_length (n width : Nat) :
    (encodeNBitsCore n width).length = width := by
  induction width generalizing n with
  | zero => rfl
  | succ width ih =>
    by_cases h : n < 2 ^ width <;> simp [encodeNBitsCore, h, ih]

@[simp] theorem encodeNBits_length (n width : Nat) (h : n < 2 ^ width) :
    (encodeNBits n width h).length = width :=
  encodeNBitsCore_length n width

private theorem decodeNBits_encodeNBitsCore (n width : Nat) (h : n < 2 ^ width) :
    decodeNBits (encodeNBitsCore n width) = n := by
  induction width generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [encodeNBitsCore, decodeNBits, hn]
  | succ width ih =>
    by_cases hSmall : n < 2 ^ width
    · simp [encodeNBitsCore, hSmall, decodeNBits, ih n hSmall]
    · rw [Nat.pow_succ] at h
      have hRemainder : n - 2 ^ width < 2 ^ width := by omega
      simp [encodeNBitsCore, hSmall, decodeNBits, ih (n - 2 ^ width) hRemainder]
      omega

theorem decodeNBits_encodeNBits (n width : Nat) (h : n < 2 ^ width) :
    decodeNBits (encodeNBits n width h) = n :=
  decodeNBits_encodeNBitsCore n width h

private theorem takeBits_encodeNBitsCore (n width : Nat) (rest : Bits) :
    takeBits width (encodeNBitsCore n width ++ rest) = some (encodeNBitsCore n width, rest) := by
  simpa using takeBits_append (encodeNBitsCore n width) rest

theorem takeBits_encodeNBits (n width : Nat) (h : n < 2 ^ width) (rest : Bits) :
    takeBits width (encodeNBits n width h ++ rest) = some (encodeNBits n width h, rest) :=
  takeBits_encodeNBitsCore n width rest

/-- The COUNT extended payload's width, including any leading zeros. -/
def countE (n : Nat) : Nat :=
  2 * (n.log2 + 1) - 6

private def countEncodeCore (n : Nat) : Bits :=
  if n == 1 then [false]
  else if n ≤ 33 then [true, true, false] ++ encodeNBitsCore (n - 2) 5
  else [true, true, true] ++ encodeNBitsCore (n - 2) (countE (n - 2))

/-- COUNT encoding (Blue Book § 5.2.2). -/
def countEncode (n : Nat) (_bound : 1 ≤ n ∧ n ≤ maxF) : Bits :=
  countEncodeCore n

theorem countEncode_length (n : Nat) (h : 1 ≤ n ∧ n ≤ maxF) :
    (countEncode n h).length = if n = 1 then 1 else if n ≤ 33 then 8 else 3 + countE (n - 2) := by
  by_cases hOne : n = 1
  · simp [countEncode, countEncodeCore, hOne]
  · by_cases hSmall : n ≤ 33 <;> simp [countEncode, countEncodeCore, hOne, hSmall] <;> omega

/-- Read a COUNT field, including the self-delimiting width of the extended form. -/
def countDecodePrefix : Bits → Option (Nat × Bits)
  | false :: rest => some (1, rest)
  | true :: true :: false :: rest => do
    let (field, suffix) ← takeBits 5 rest
    pure (decodeNBits field + 2, suffix)
  | true :: true :: true :: rest => do
    let leadingZeros := (rest.takeWhile (! ·)).length
    if leadingZeros > 10 then none else
      let (field, suffix) ← takeBits (6 + 2 * leadingZeros) rest
      pure (decodeNBits field + 2, suffix)
  | _ => none

private theorem encodeNBitsCore_pad (n width padding : Nat) (h : n < 2 ^ width) :
    encodeNBitsCore n (width + padding) =
      List.replicate padding false ++ encodeNBitsCore n width := by
  induction padding with
  | zero => simp
  | succ padding ih =>
    have hBig : n < 2 ^ (width + padding) :=
      Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))
    simp [encodeNBitsCore, hBig, ih, List.replicate_succ]

private theorem countPayload_leadingZeros (n : Nat) (h : 32 ≤ n) (suffix : Bits) :
    ((encodeNBitsCore n (countE n) ++ suffix).takeWhile (! ·)).length = n.log2 - 5 := by
  have hPos : n ≠ 0 := by omega
  have hMin : 5 ≤ n.log2 := (Nat.le_log2 hPos).2 (by omega)
  have hWidth : countE n = (n.log2 + 1) + (n.log2 - 5) := by
    unfold countE
    omega
  calc
    _ = ((List.replicate (n.log2 - 5) false ++ encodeNBitsCore n (n.log2 + 1) ++
        suffix).takeWhile (! ·)).length := by
          rw [hWidth, encodeNBitsCore_pad n (n.log2 + 1) (n.log2 - 5) Nat.lt_log2_self]
    _ = n.log2 - 5 := by
      rw [List.append_assoc, List.takeWhile_append_of_pos]
      · have hHead := Nat.log2_self_le hPos
        simp [encodeNBitsCore, Nat.not_lt_of_ge hHead]
      · simp

private theorem countEncodeCore_roundTrip (n : Nat) (h : 1 ≤ n ∧ n ≤ maxF) (suffix : Bits) :
    countDecodePrefix (countEncodeCore n ++ suffix) = some (n, suffix) := by
  by_cases hOne : n = 1
  · subst n
    rfl
  by_cases hSmall : n ≤ 33
  · have hFits : n - 2 < 2 ^ 5 := by omega
    have hValue : n - 2 + 2 = n := by omega
    simp [countEncodeCore, hOne, hSmall, countDecodePrefix, takeBits_encodeNBitsCore,
      decodeNBits_encodeNBitsCore _ _ hFits, hValue]
  · have hMin : 32 ≤ n - 2 := by omega
    have hPos : n - 2 ≠ 0 := by omega
    have hLogMin : 5 ≤ (n - 2).log2 := (Nat.le_log2 hPos).2 (by omega)
    have hLogMax : (n - 2).log2 < 16 := (Nat.log2_lt hPos).2 (by
      have hMax := h.2
      unfold maxF at hMax
      omega)
    have hZeros : ¬ (n - 2).log2 - 5 > 10 := by omega
    have hWidth : 6 + 2 * ((n - 2).log2 - 5) = countE (n - 2) := by
      unfold countE
      omega
    have hFits : n - 2 < 2 ^ countE (n - 2) :=
      Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by
        unfold countE
        omega))
    have hValue : n - 2 + 2 = n := by omega
    simp [countEncodeCore, hOne, hSmall, countDecodePrefix, countPayload_leadingZeros _ hMin,
      hZeros, hWidth, takeBits_encodeNBitsCore, decodeNBits_encodeNBitsCore _ _ hFits, hValue]

/-- The COUNT decoder consumes just the encoded field, preserving any following bits. -/
theorem countDecodePrefix_countEncode (n : Nat) (h : 1 ≤ n ∧ n ≤ maxF) (suffix : Bits) :
    countDecodePrefix (countEncode n h ++ suffix) = some (n, suffix) :=
  countEncodeCore_roundTrip n h suffix

/-- Decode a complete COUNT field. -/
def countDecode (bits : Bits) : Option Nat := do
  let (count, rest) ← countDecodePrefix bits
  if rest.isEmpty then some count else none

private def runLengthEncodeAux : Bits → Nat → Bits
  | [], _ => [true, false]
  | false :: bits, zeros => runLengthEncodeAux bits (zeros + 1)
  | true :: bits, zeros => countEncodeCore (zeros + 1) ++ runLengthEncodeAux bits 0

/-- RLE (Blue Book § 5.2.3) encodes each run up to a one, then ends with `10`. -/
def runLengthEncode (bits : Bits) (_bound : bits.length ≤ maxF) : Bits :=
  runLengthEncodeAux bits 0

private theorem runLengthEncodeAux_length (bits : Bits) (zeros : Nat) :
    2 ≤ (runLengthEncodeAux bits zeros).length := by
  induction bits generalizing zeros with
  | nil => simp [runLengthEncodeAux]
  | cons bit bits ih =>
    cases bit with
    | false => exact ih (zeros + 1)
    | true =>
      simp [runLengthEncodeAux]
      have h := ih 0
      omega

theorem runLengthEncode_length (bits : Bits) (h : bits.length ≤ maxF) :
    2 ≤ (runLengthEncode bits h).length :=
  runLengthEncodeAux_length bits 0

-- The fuel is the number of positions left for runs of positive length, plus their terminator.
private def runLengthDecodeAux : Nat → Bits → Nat → Option (Bits × Bits)
  | 0, _, _ => none
  | fuel + 1, bits, width =>
    match countDecodePrefix bits with
    | some (count, suffix) => do
      if 0 < count ∧ count ≤ width then
        let (decoded, rest) ← runLengthDecodeAux fuel suffix (width - count)
        pure (List.replicate (count - 1) false ++ true :: decoded, rest)
      else none
    | none =>
      match bits with
      | true :: false :: rest => some (List.replicate width false, rest)
      | _ => none

/-- Read a complete RLE field and return its suffix. The width determines the trailing zero count. -/
def runLengthDecodePrefix (bits : Bits) (expectedSize : Nat) : Option (Bits × Bits) :=
  runLengthDecodeAux (expectedSize + 1) bits expectedSize

private theorem runLengthDecodeAux_length {fuel : Nat} {bits decoded rest : Bits} {width : Nat}
    (h : runLengthDecodeAux fuel bits width = some (decoded, rest)) :
    decoded.length = width := by
  induction fuel generalizing bits decoded rest width with
  | zero => simp [runLengthDecodeAux] at h
  | succ fuel ih =>
    cases hCount : countDecodePrefix bits with
    | none =>
      simp only [runLengthDecodeAux, hCount] at h
      split at h
      · cases h
        simp
      · contradiction
    | some result =>
      obtain ⟨count, suffix⟩ := result
      by_cases hc : 0 < count ∧ count ≤ width
      · cases hRest : runLengthDecodeAux fuel suffix (width - count) with
        | none => simp [runLengthDecodeAux, hCount, hc, hRest] at h
        | some result =>
          obtain ⟨decodedSuffix, finalRest⟩ := result
          simp [runLengthDecodeAux, hCount, hc, hRest] at h
          obtain ⟨rfl, rfl⟩ := h
          have hLength := ih hRest
          simp [hLength]
          omega
      · simp [runLengthDecodeAux, hCount, hc] at h

theorem runLengthDecodePrefix_length {bits decoded rest : Bits} {expectedSize : Nat}
    (h : runLengthDecodePrefix bits expectedSize = some (decoded, rest)) :
    decoded.length = expectedSize :=
  runLengthDecodeAux_length h

private theorem runLengthDecodeAux_roundTrip (bits : Bits) (zeros fuel : Nat)
    (h : zeros + bits.length ≤ maxF) (hFuel : bits.length ≤ fuel) (suffix : Bits) :
    runLengthDecodeAux (fuel + 1) (runLengthEncodeAux bits zeros ++ suffix)
      (zeros + bits.length) = some (List.replicate zeros false ++ bits, suffix) := by
  induction bits generalizing zeros fuel with
  | nil => simp [runLengthEncodeAux, runLengthDecodeAux, countDecodePrefix]
  | cons bit bits ih =>
    cases bit with
    | false =>
      have width : zeros + (false :: bits).length = (zeros + 1) + bits.length := by simp; omega
      have hBound : (zeros + 1) + bits.length ≤ maxF := width ▸ h
      have hNext : bits.length ≤ fuel := by simp at hFuel; omega
      rw [runLengthEncodeAux, width, ih (zeros + 1) fuel hBound hNext]
      simp [List.replicate_succ', List.append_assoc]
    | true =>
      cases fuel with
      | zero => simp at hFuel
      | succ fuel =>
        have hCount : 1 ≤ zeros + 1 ∧ zeros + 1 ≤ maxF := by simp at h; omega
        have hWidth : zeros + (true :: bits).length - (zeros + 1) = bits.length := by
          simp
          omega
        have hCountWidth : 0 < zeros + 1 ∧ zeros + 1 ≤ zeros + (true :: bits).length := by simp
        have hBound : 0 + bits.length ≤ maxF := by simp at h ⊢; omega
        have hNext : bits.length ≤ fuel := by simpa using hFuel
        simp only [runLengthEncodeAux, List.append_assoc]
        unfold runLengthDecodeAux
        rw [countEncodeCore_roundTrip _ hCount]
        have hDecode := ih 0 fuel hBound hNext
        simp only [Nat.zero_add, List.replicate_zero, List.nil_append] at hDecode
        simp only [hCountWidth, hWidth, hDecode]
        simp

/-- The RLE decoder recovers the vector and leaves the following packet fields intact. -/
theorem runLengthDecodePrefix_runLengthEncode (bits : Bits) (h : bits.length ≤ maxF)
    (suffix : Bits) :
    runLengthDecodePrefix (runLengthEncode bits h ++ suffix) bits.length = some (bits, suffix) := by
  simpa [runLengthDecodePrefix, runLengthEncode] using
    runLengthDecodeAux_roundTrip bits 0 bits.length (by simpa using h) (Nat.le_refl _) suffix

end PocketPlus.Specification.RunLengthEncDec
