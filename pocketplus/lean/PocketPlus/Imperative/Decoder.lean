import PocketPlus.Imperative.Wire

namespace PocketPlus.Imperative.Decoder

open Workspace

private theorem predToNat_lt (remaining : USize) (h : 0 < remaining) :
    (remaining - 1).toNat < remaining.toNat := by
  have hNat : 0 < remaining.toNat := by simpa [USize.lt_iff_toNat_lt] using h
  have hOne : 1 ≤ remaining := by
    simpa [USize.le_iff_toNat_le] using Nat.succ_le_of_lt hNat
  rw [USize.toNat_sub_of_le _ _ hOne]
  simpa using Nat.sub_lt hNat (by decide : 0 < 1)

/-- Read a bit of the decoder's payload selector in original vector order. -/
@[inline] private def selected (arena : @& ByteArray) (mask changes index : USize)
    (wide : Bool) : Bool :=
  getBit arena (mask + index) || (wide && getBit arena (changes + index))

private def weight (arena : @& ByteArray) (mask changes remaining count : USize)
    (wide : Bool) : USize :=
  if _h : 0 < remaining then
    let index := remaining - 1
    let count := if selected arena mask changes index wide then count + 1 else count
    weight arena mask changes index count wide
  else
    count
termination_by remaining.toNat
decreasing_by exact predToNat_lt remaining _h

-- For a changed position, K_t gives the complement of the new mask bit.
-- Although X_t is sent in reverse, K_t is in original vector order.
private def recoverHeaderMask (arena : ByteArray)
    (previous changes target k remaining : USize) (toggle hasK : Bool) : ByteArray :=
  if _h : 0 < remaining then
    let changed := getBit arena changes
    let value := if !changed || toggle then getBit arena previous != changed
      else !hasK || !getBit arena k
    let nextK := if changed && hasK then k + 1 else k
    let arena := setBit arena target value
    recoverHeaderMask arena (previous + 1) (changes + 1) (target + 1) nextK
      (remaining - 1) toggle hasK
  else
    arena
termination_by remaining.toNat
decreasing_by exact predToNat_lt remaining _h

-- Invert M_t XOR leftShift(M_t) right to left, overwriting the staged differences.
private def undoMaskDifference (arena : ByteArray) (mask remaining : USize) (next : Bool) :
    ByteArray :=
  if _h : 0 < remaining then
    let index := remaining - 1
    let value := getBit arena (mask + index) != next
    let arena := setBit arena (mask + index) value
    undoMaskDifference arena mask index value
  else
    arena
termination_by remaining.toNat
decreasing_by exact predToNat_lt remaining _h

private def copyVector (arena : ByteArray) (source target remaining : USize) : ByteArray :=
  if _h : 0 < remaining then
    let bit := getBit arena source
    let arena := setBit arena target bit
    copyVector arena (source + 1) (target + 1) (remaining - 1)
  else
    arena
termination_by remaining.toNat
decreasing_by exact predToNat_lt remaining _h

-- U_t lists its selected input bits from the last vector position to the first.
private def copySelected (arena : ByteArray) (source target mask changes remaining : USize)
    (wide : Bool) : ByteArray :=
  if _h : 0 < remaining then
    let index := remaining - 1
    if selected arena mask changes index wide then
      let bit := getBit arena source
      let arena := setBit arena (target + index) bit
      copySelected arena (source + 1) target mask changes index wide
    else
      copySelected arena source target mask changes index wide
  else
    arena
termination_by remaining.toNat
decreasing_by all_goals exact predToNat_lt remaining _h

@[inline] private def malformed (arena : ByteArray) : ByteArray :=
  setWord arena resultWord errMalformed

private def commit (arena : ByteArray) (width packet startAfter : USize) : ByteArray :=
  let time := getWord arena timeWord
  let arena := copyVector arena (slot width 4) (slot width 1) width
  let arena := setWord arena timeWord (if time < timeLimit then time + 1 else time)
  setWord arena resultWord (startAfter - packet)

private def decodeInput (arena : ByteArray) (width position limit : USize)
    (dt ft ct exact : Bool) : ByteArray :=
  if position > limit || (!dt && position == limit) then malformed arena
  else
    let packet := decoderPacket width
    let rt := !dt && getBit arena position
    let payload := if dt then position else position + 1
    let output := slot width 0
    if rt then
      let count := Wire.readCount arena payload limit
      let start := Wire.countPosition count
      if start > limit || Wire.countValue count != width then malformed arena
      else
        let endOfInput := start + width
        if endOfInput > limit || (exact && endOfInput != limit) then malformed arena
        else commit (copyVector arena start output width) width packet endOfInput
    else
      let wide := (dt || ft) && ct
      let mask := slot width 4
      let changes := slot width 3
      let endOfInput := payload + weight arena mask changes width 0 wide
      if endOfInput > limit || (exact && endOfInput != limit) then malformed arena
      else
        let arena := copySelected arena payload output mask changes width wide
        commit arena width packet endOfInput

private def decodeFields (arena : ByteArray) (width position limit : USize)
    (exact : Bool) : ByteArray :=
  -- Four bits of V_t and at least the final D_t flag must remain.
  if position > limit || limit - position < 5 then malformed arena
  else
    let vt := Wire.readBits arena position limit 4
    let afterVt := position + 4
    let changes := slot width 3
    let changeCount := weight arena changes changes width 0 false
    let toggle := vt == 0 || changeCount == 0
    let et := !toggle && getBit arena afterVt
    let startK := if toggle then afterVt else afterVt + 1
    let positionCt := if et then startK + changeCount else startK
    let positionDt := if et then positionCt + 1 else positionCt
    if positionDt >= limit then malformed arena
    else
      let ct := et && getBit arena positionCt
      let dt := getBit arena positionDt
      let positionFt := positionDt + 1
      if !dt && positionFt >= limit then malformed arena
      else
        let ft := !dt && getBit arena positionFt
        let afterFt := if dt then positionFt else positionFt + 1
        let mask := slot width 4
        if ft then
          let arena := Wire.readRunLengthReversed arena afterFt limit mask width
          let afterMask := Wire.cursor arena
          if afterMask > limit then malformed arena
          else
            let arena := undoMaskDifference arena mask width false
            decodeInput arena width afterMask limit dt ft ct exact
        else
          let arena := recoverHeaderMask arena (slot width 1) changes mask startK width toggle et
          decodeInput arena width afterFt limit dt ft ct exact

/-- Decode one vector into the previous-input/output slot. In prefix mode the result is
the number of bits consumed. Exact mode rejects any remaining bits. On failure the previous
input, mask, and time are unchanged. The packet and scratch regions are kept separate. -/
def decodeStep (arena : ByteArray) (packetBits : USize) (exact : Bool) : ByteArray :=
  let width := getWord arena widthWord
  if !validWidth width || packetBits > maxPacketBits width then
    setWord arena resultWord errArgument
  else
    let packet := decoderPacket width
    let limit := packet + packetBits
    let arena := Wire.readRunLengthReversed arena packet limit (slot width 3) width
    decodeFields arena width (Wire.cursor arena) limit exact

end PocketPlus.Imperative.Decoder
