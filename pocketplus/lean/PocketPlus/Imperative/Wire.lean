import PocketPlus.Imperative.Workspace

namespace PocketPlus.Imperative.Wire

open Workspace (getBit setBit getWord setWord errMalformed)

/-- Workspace scratch word for the cursor of a run-length field. -/
def cursorWord : USize := 28

@[inline] def cursor (arena : @& ByteArray) : USize :=
  getWord arena cursorWord

private theorem sub_lt {n amount : USize} (positive : 0 < amount) (fits : amount ≤ n) :
    (n - amount).toNat < n.toNat := by
  rw [USize.toNat_sub_of_le _ _ fits]
  have h := USize.lt_iff_toNat_lt.mp positive
  have hFits := USize.le_iff_toNat_le.mp fits
  simp only [USize.toNat_zero] at h
  omega

private theorem pred_lt {n : USize} (positive : 0 < n) : (n - 1).toNat < n.toNat := by
  apply sub_lt USize.zero_lt_one
  apply USize.le_iff_toNat_le.mpr
  have h := USize.lt_iff_toNat_lt.mp positive
  simp only [USize.toNat_zero] at h
  simp only [USize.toNat_one]
  omega

/-- Write the low bits of a value, most significant first. The caller has checked capacity. -/
def writeBits (arena : ByteArray) (position value width : USize) : ByteArray :=
  if positive : 0 < width then
    let shift := width - 1
    let bit := ((value >>> shift) &&& 1) != 0
    writeBits (setBit arena position bit) (position + 1) value shift
  else
    arena
termination_by width.toNat
decreasing_by exact pred_lt positive

/-- Total COUNT field width for counts in the supported range 1–65535. -/
@[inline] def countWidth (count : USize) : USize :=
  if count == 1 then 1
  else if count ≤ 33 then 8
  else 2 * ((count - 2).log2 + 1) - 3

/-- Write COUNT(count). The caller has checked the count range and output capacity. -/
@[inline] def writeCount (arena : ByteArray) (position count : USize) : ByteArray :=
  if count == 1 then setBit arena position false
  else if count ≤ 33 then
    let arena := writeBits arena position 6 3
    writeBits arena (position + 3) (count - 2) 5
  else
    let arena := writeBits arena position 7 3
    writeBits arena (position + 3) (count - 2) (countWidth count - 3)

private def runLengthWidthLoop (arena : @& ByteArray) (srcBit remaining zeros width : USize) :
    USize :=
  if positive : 0 < remaining then
    let index := remaining - 1
    if getBit arena (srcBit + index) then
      runLengthWidthLoop arena srcBit index 0 (width + countWidth (zeros + 1))
    else
      runLengthWidthLoop arena srcBit index (zeros + 1) width
  else
    width + 2
termination_by remaining.toNat
decreasing_by all_goals exact pred_lt positive

/-- Length of the RLE field for the source bits read from last to first. -/
def runLengthWidth (arena : @& ByteArray) (srcBit sourceWidth : USize) : USize :=
  runLengthWidthLoop arena srcBit sourceWidth 0 0

private def writeRunLengthLoop (arena : ByteArray) (srcBit remaining zeros position : USize) :
    ByteArray :=
  if positive : 0 < remaining then
    let index := remaining - 1
    if getBit arena (srcBit + index) then
      let count := zeros + 1
      let arena := writeCount arena position count
      writeRunLengthLoop arena srcBit index 0 (position + countWidth count)
    else
      writeRunLengthLoop arena srcBit index (zeros + 1) position
  else
    let arena := writeBits arena position 2 2
    setWord arena cursorWord (position + 2)
termination_by remaining.toNat
decreasing_by all_goals exact pred_lt positive

/-- Reverse-scan a vector and write its RLE field. The caller has checked output capacity. -/
def writeRunLengthReversed (arena : ByteArray) (srcBit sourceWidth position : USize) : ByteArray :=
  writeRunLengthLoop arena srcBit sourceWidth 0 position

private def readBitsLoop (arena : @& ByteArray) (position remaining value : USize) : USize :=
  if _positive : 0 < remaining then
    let bit : USize := if getBit arena position then 1 else 0
    readBitsLoop arena (position + 1) (remaining - 1) ((value <<< 1) ||| bit)
  else
    value
termination_by remaining.toNat
decreasing_by exact pred_lt _positive

/-- Read a fixed-width field or return `errMalformed`. The limit is exclusive. -/
def readBits (arena : @& ByteArray) (position limit width : USize) : USize :=
  if position ≤ limit && width ≤ limit - position && width ≤ 31 then
    readBitsLoop arena position width 0
  else
    errMalformed

private def leadingZeros (arena : @& ByteArray) (position limit remaining : USize) : USize :=
  if _positive : 0 < remaining then
    if position ≥ limit then errMalformed
    else if getBit arena position then 11 - remaining
    else leadingZeros arena (position + 1) limit (remaining - 1)
  else
    errMalformed
termination_by remaining.toNat
decreasing_by exact pred_lt _positive

-- Pack the two results into one unboxed machine value. Workspace offsets fit in 32 bits.
@[inline] private def packCount (count position : USize) : UInt64 :=
  (count.toUInt64 <<< 32) ||| position.toUInt64

@[inline] def countValue (result : UInt64) : USize :=
  (result >>> 32).toUSize

@[inline] def countPosition (result : UInt64) : USize :=
  (result &&& 0xffffffff).toUSize

/-- Read COUNT and return the count and next cursor. A malformed count sets the cursor to
    `errMalformed`; its count value is zero. -/
def readCount (arena : @& ByteArray) (position limit : USize) : UInt64 :=
  if position ≥ limit then packCount 0 errMalformed
  else if !getBit arena position then packCount 1 (position + 1)
  else if limit - position < 3 || !getBit arena (position + 1) then packCount 0 errMalformed
  else
    let start := position + 3
    let width :=
      if getBit arena (position + 2) then
        let zeros := leadingZeros arena start limit 11
        if zeros == errMalformed then 0 else 6 + 2 * zeros
      else
        5
    if width == 0 then packCount 0 errMalformed
    else
      let value := readBits arena start limit width
      if value == errMalformed then packCount 0 errMalformed
      else packCount (value + 2) (start + width)

private def clearBits (arena : ByteArray) (position width : USize) : ByteArray :=
  if positive : 0 < width then
    clearBits (setBit arena position false) (position + 1) (width - 1)
  else
    arena
termination_by width.toNat
decreasing_by exact pred_lt positive

private def readRunLengthLoop (arena : ByteArray) (position limit targetBit remaining : USize) :
    ByteArray :=
  if position ≤ limit && 2 ≤ limit - position &&
      getBit arena position && !getBit arena (position + 1) then
    let arena := clearBits arena targetBit remaining
    setWord arena cursorWord (position + 2)
  else
    let result := readCount arena position limit
    let next := countPosition result
    let count := countValue result
    if next == errMalformed then
      setWord arena cursorWord errMalformed
    else if fits : 0 < count ∧ count ≤ remaining then
      let index := remaining - count
      let arena := setBit arena (targetBit + index) true
      let arena := clearBits arena (targetBit + index + 1) (count - 1)
      readRunLengthLoop arena next limit targetBit index
    else
      setWord arena cursorWord errMalformed
termination_by remaining.toNat
decreasing_by exact sub_lt fits.1 fits.2

/-- Read an RLE field into a disjoint vector in reverse wire order. The scratch cursor records
    the next packet position on success or `errMalformed` on failure. -/
def readRunLengthReversed (arena : ByteArray) (position limit targetBit expectedWidth : USize) :
    ByteArray :=
  readRunLengthLoop arena position limit targetBit expectedWidth

end PocketPlus.Imperative.Wire
