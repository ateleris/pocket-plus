import PocketPlus.Imperative.Wire

namespace PocketPlus.Imperative.Encoder

open Workspace

-- Slots 0–2 hold the previous input, mask, and build. Slots 3–7 hold X_t,
-- the next mask, the mask difference, the next input, and D_t.
-- Slots 8–14 form the change history ring.
@[inline] private def byteSlot (f index : USize) : USize :=
  slot f index >>> 3

@[inline] private def remainingMask (f : USize) : UInt8 :=
  (0xff : UInt8) <<< ((8 - (f &&& 7)) &&& 7).toUInt8

@[inline] private def minWord (a b : USize) : USize :=
  if a < b then a else b

private theorem countdown (n : USize) (h : 0 < n) : (n - 1).toNat < n.toNat :=
  USize.lt_iff_toNat_lt.mp (USize.sub_lt
    (USize.lt_iff_toNat_lt.mpr (by simp))
    (USize.le_iff_toNat_le.mpr (by
      have h' : 0 < n.toNat := by simpa using USize.lt_iff_toNat_lt.mp h
      simpa using Nat.succ_le_of_lt h')))

/-- The newest ring entry has age zero. There are at most seven entries to look back. -/
@[inline] private def historySlot (head age : USize) : USize :=
  if age ≤ head then head - age else head + 7 - age

private def recentChanges (b : @& ByteArray) (f head i age remaining : USize)
    (acc : UInt8) : UInt8 :=
  if _h : 0 < remaining then
    let change := getByte b (byteSlot f (8 + historySlot head age) + i)
    recentChanges b f head i (age + 1) (remaining - 1) (acc ||| change)
  else
    acc
termination_by remaining.toNat
decreasing_by exact countdown remaining _h

/-- Derive M_t, D_t and X_t in scratch before committing any persistent state. -/
private def prepare (b : ByteArray) (f t head r i remaining : USize) (pt : Bool) : ByteArray :=
  if h : 0 < remaining then
    let input := getByte b (byteSlot f 6 + i)
    let previous := getByte b (byteSlot f 0 + i)
    let mask := getByte b (byteSlot f 1 + i)
    let base := if pt then getByte b (byteSlot f 2 + i) else mask
    let nextMask := if t == 0 then mask else base ||| (input ^^^ previous)
    let valid := if remaining == 1 then remainingMask f else 0xff
    let nextMask := nextMask &&& valid
    let change := (nextMask ^^^ mask) &&& valid
    let x := recentChanges b f head i 0 r change
    let b := setByte b (byteSlot f 4 + i) nextMask
    let b := setByte b (byteSlot f 7 + i) change
    let b := setByte b (byteSlot f 3 + i) x
    prepare b f t head r (i + 1) (remaining - 1) pt
  else
    b
termination_by remaining.toNat
decreasing_by exact countdown remaining h

/-- The mask difference for q_t uses a left shift over the whole packed vector. -/
private def prepareMaskDifference (b : ByteArray) (f i remaining : USize) : ByteArray :=
  if h : 0 < remaining then
    let mask := getByte b (byteSlot f 4 + i)
    let next := if remaining == 1 then 0 else getByte b (byteSlot f 4 + i + 1)
    let diff := mask ^^^ ((mask <<< 1) ||| (next >>> 7))
    let valid := if remaining == 1 then remainingMask f else 0xff
    let b := setByte b (byteSlot f 5 + i) (diff &&& valid)
    prepareMaskDifference b f (i + 1) (remaining - 1)
  else
    b
termination_by remaining.toNat
decreasing_by exact countdown remaining h

private def consecutiveZeros (flags head age remaining : USize) : USize :=
  if h : 0 < remaining then
    if flags &&& (1 <<< historySlot head age) == 0 then age
    else consecutiveZeros flags head (age + 1) (remaining - 1)
  else
    age
termination_by remaining.toNat
decreasing_by exact countdown remaining h

private def compVt (b : @& ByteArray) (t r head zeroFlags : USize) : USize :=
  if t ≤ r then r
  else
    let present := minWord t 7
    let through := consecutiveZeros zeroFlags head r (present - r)
    if through == 7 then through + getWord b zeroRunBeyondWord else through

private def nonzero (b : @& ByteArray) (base i remaining : USize) : Bool :=
  if h : 0 < remaining then
    getByte b (base + i) != 0 || nonzero b base (i + 1) (remaining - 1)
  else
    false
termination_by remaining.toNat
decreasing_by exact countdown remaining h

/-- Y_t consists of the complemented mask bits in forward order where X_t is set. -/
private def yNonzero (b : @& ByteArray) (f i remaining : USize) : Bool :=
  if h : 0 < remaining then
    let x := getByte b (byteSlot f 3 + i)
    let mask := getByte b (byteSlot f 4 + i)
    (x &&& ~~~mask) != 0 || yNonzero b f (i + 1) (remaining - 1)
  else
    false
termination_by remaining.toNat
decreasing_by exact countdown remaining h

@[inline] private def popcount (byte : UInt8) : USize :=
  let a : UInt8 := byte - ((byte >>> 1) &&& (0x55 : UInt8))
  let b : UInt8 := (a &&& (0x33 : UInt8)) + ((a >>> 2) &&& (0x33 : UInt8))
  ((b + (b >>> 4)) &&& (0x0f : UInt8)).toUSize

private def selectorWeight (b : @& ByteArray) (first second i remaining count : USize)
    (union : Bool) : USize :=
  if _h : 0 < remaining then
    let a := getByte b (first + i)
    let selected := if union then a ||| getByte b (second + i) else a
    selectorWeight b first second (i + 1) (remaining - 1) (count + popcount selected) union
  else
    count
termination_by remaining.toNat
decreasing_by exact countdown remaining _h

private def writeSelection (b : ByteArray) (source first second i remaining position : USize)
    (union invert reverse : Bool) : ByteArray :=
  if h : 0 < remaining then
    let index := if reverse then remaining - 1 else i
    if getBit b (first + index) || (union && getBit b (second + index)) then
      let value := getBit b (source + index) != invert
      let b := setBit b position value
      writeSelection b source first second (i + 1) (remaining - 1) (position + 1) union invert reverse
    else
      writeSelection b source first second (i + 1) (remaining - 1) position union invert reverse
  else
    setWord b Wire.cursorWord position
termination_by remaining.toNat
decreasing_by all_goals exact countdown remaining h

private def writeInput (b : ByteArray) (source position remaining : USize) : ByteArray :=
  if h : 0 < remaining then
    let bit := getBit b source
    let b := setBit b position bit
    writeInput b (source + 1) (position + 1) (remaining - 1)
  else
    setWord b Wire.cursorWord position
termination_by remaining.toNat
decreasing_by exact countdown remaining h

private def packetSize (b : @& ByteArray) (f : USize)
    (extra sendY dt ft rt wide : Bool) : USize :=
  let bytes := bytesForBits f
  let header := Wire.runLengthWidth b (slot f 3) f + 5
  let header := if extra then header + 1 else header
  let header := if sendY then
    header + selectorWeight b (byteSlot f 3) 0 0 bytes 0 false + 1
    else header
  let mask := if dt then 0 else if ft then 1 + Wire.runLengthWidth b (slot f 5) f else 1
  let input := if rt then 1 + Wire.countWidth f + f
    else (if dt then 0 else 1) + selectorWeight b (byteSlot f 4) (byteSlot f 3) 0 bytes 0 wide
  header + mask + input

private def writePacket (b : ByteArray) (f vt : USize)
    (extra sendY ct dt ft rt : Bool) : ByteArray := Id.run do
  let mut b := Wire.writeRunLengthReversed b (slot f 3) f (encoderPacket f)
  let mut position := Wire.cursor b
  b := Wire.writeBits b position vt 4
  position := position + 4
  if extra then
    b := setBit b position sendY
    position := position + 1
  if sendY then
    b := writeSelection b (slot f 4) (slot f 3) 0 0 f position false true false
    position := Wire.cursor b
    b := setBit b position ct
    position := position + 1
  b := setBit b position dt
  position := position + 1
  if !dt then
    b := setBit b position ft
    position := position + 1
    if ft then
      b := Wire.writeRunLengthReversed b (slot f 5) f position
      position := Wire.cursor b
    b := setBit b position rt
    position := position + 1
  if rt then
    b := Wire.writeCount b position f
    return writeInput b (slot f 6) (position + Wire.countWidth f) f
  return writeSelection b (slot f 6) (slot f 4) (slot f 3) 0 f position
    (ct && (dt || ft)) false true

private def commitVectors (b : ByteArray) (f head i remaining : USize) (resetBuild : Bool) :
    ByteArray :=
  if h : 0 < remaining then
    let valid := if remaining == 1 then remainingMask f else 0xff
    let input := getByte b (byteSlot f 6 + i) &&& valid
    let previous := getByte b (byteSlot f 0 + i)
    let build := if resetBuild then 0
      else (getByte b (byteSlot f 2 + i) ||| (input ^^^ previous)) &&& valid
    let mask := getByte b (byteSlot f 4 + i)
    let change := getByte b (byteSlot f 7 + i)
    let b := setByte b (byteSlot f 0 + i) input
    let b := setByte b (byteSlot f 1 + i) mask
    let b := setByte b (byteSlot f 2 + i) build
    let b := setByte b (byteSlot f (8 + head) + i) change
    commitVectors b f head (i + 1) (remaining - 1) resetBuild
  else
    b
termination_by remaining.toNat
decreasing_by exact countdown remaining h

/-- Encode the input in slot 6. The packet and written length are returned in the arena.
Capacity is in bits. On failure the stream state is unchanged. -/
def encodeStep (b : ByteArray) (pt ft rt : Bool) (robustness capacity : USize) : ByteArray :=
  let f := getWord b widthWord
  let t := getWord b timeWord
  if robustness > maxR || (t ≤ robustness && !(ft && rt)) then
    setWord b resultWord errArgument
  else
    let head := getWord b historyHeadWord
    let zeroFlags := getWord b historyZeroWord
    let ptHistory := ((getWord b newMaskHistoryWord <<< 1) ||| (if pt then 1 else 0)) &&& 0xffff
    let vt := compVt b t robustness head zeroFlags
    let bytes := bytesForBits f
    let b := prepare b f t head (minWord t robustness) 0 bytes pt
    let extra := vt != 0 && nonzero b (byteSlot f 3) 0 bytes
    let sendY := extra && yNonzero b f 0 bytes
    let window := ptHistory &&& ((1 <<< (vt + 1)) - 1)
    let ct := sendY && (window &&& (window - 1)) != 0
    let dt := !ft && !rt
    let b := if ft then prepareMaskDifference b f 0 bytes else b
    if capacity < maxPacketBits f &&
        packetSize b f extra sendY dt ft rt (ct && (dt || ft)) > capacity then
      setWord b resultWord errCapacity
    else
      let b := writePacket b f vt extra sendY ct dt ft rt
      let size := Wire.cursor b - encoderPacket f
      let newHead := if head == 6 then 0 else head + 1
      let zeroRun := if t < 7 || zeroFlags &&& (1 <<< newHead) == 0 then 0
        else minWord 8 (getWord b zeroRunBeyondWord + 1)
      let zeroFlags := if nonzero b (byteSlot f 7) 0 bytes then
        zeroFlags &&& ~~~(1 <<< newHead)
        else zeroFlags ||| (1 <<< newHead)
      let b := commitVectors b f newHead 0 bytes (t == 0 || pt)
      let b := setWord b timeWord (minWord timeLimit (t + 1))
      let b := setWord b historyHeadWord newHead
      let b := setWord b historyZeroWord zeroFlags
      let b := setWord b zeroRunBeyondWord zeroRun
      let b := setWord b newMaskHistoryWord ptHistory
      setWord b resultWord size

end PocketPlus.Imperative.Encoder
