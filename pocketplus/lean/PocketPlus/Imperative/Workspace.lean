import Std

namespace PocketPlus.Imperative.Workspace

@[inline] def maxF : USize := 65535
@[inline] def maxR : USize := 7
@[inline] def timeLimit : USize := 16

@[inline] def errCapacity : USize := 0xffffffff
@[inline] def errMalformed : USize := 0xfffffffe
@[inline] def errArgument : USize := 0xfffffffd

-- Header fields hold 32-bit unsigned values at byte offsets. Vector and packet offsets count bits.
@[inline] def widthWord : USize := 0
@[inline] def timeWord : USize := 4
@[inline] def resultWord : USize := 8
@[inline] def historyHeadWord : USize := 12
@[inline] def historyZeroWord : USize := 16
@[inline] def zeroRunBeyondWord : USize := 20
@[inline] def newMaskHistoryWord : USize := 24
@[inline] def headerBytes : USize := 32

@[inline] def bytesForBits (bits : USize) : USize := (bits + 7) >>> 3
@[inline] def vectorStride (f : USize) : USize := ((f + 31) >>> 5) <<< 5
@[inline] def slot (f index : USize) : USize := (headerBytes <<< 3) + index * vectorStride f

@[inline] def maxPacketBits (f : USize) : USize := ((19 * f + 1) >>> 1) + 44
@[inline] def encoderPacket (f : USize) : USize := slot f 15
@[inline] def decoderPacket (f : USize) : USize := slot f 5
@[inline] def encoderBytes (f : USize) : USize := bytesForBits (encoderPacket f + maxPacketBits f)
@[inline] def decoderBytes (f : USize) : USize := bytesForBits (decoderPacket f + maxPacketBits f)
@[inline] def validWidth (f : USize) : Bool := 1 ≤ f && f ≤ maxF

private theorem byteInBounds {b : ByteArray} {i : USize} (h : i < b.usize) : i.toNat < b.size := by
  apply Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h)
  exact Nat.mod_le _ _

@[inline] def getByte (b : @& ByteArray) (i : USize) : UInt8 :=
  if h : i < b.usize then b.uget i (byteInBounds h) else 0

@[inline] def setByte (b : ByteArray) (i : USize) (value : UInt8) : ByteArray :=
  if h : i < b.usize then b.uset i value (byteInBounds h) else b

@[inline] def getWord (b : @& ByteArray) (byte : USize) : USize :=
  (getByte b byte).toUSize |||
    ((getByte b (byte + 1)).toUSize <<< 8) |||
    ((getByte b (byte + 2)).toUSize <<< 16) |||
    ((getByte b (byte + 3)).toUSize <<< 24)

@[inline] def setWord (b : ByteArray) (byte value : USize) : ByteArray :=
  let b := setByte b byte value.toUInt8
  let b := setByte b (byte + 1) (value >>> 8).toUInt8
  let b := setByte b (byte + 2) (value >>> 16).toUInt8
  setByte b (byte + 3) (value >>> 24).toUInt8

@[inline] def getBit (b : @& ByteArray) (bit : USize) : Bool :=
  let byte := getByte b (bit >>> 3)
  (byte &&& ((0x80 : UInt8) >>> (bit &&& 7).toUInt8)) != 0

@[inline] def setBit (b : ByteArray) (bit : USize) (value : Bool) : ByteArray :=
  let idx := bit >>> 3
  let byte := getByte b idx
  let mask := (0x80 : UInt8) >>> (bit &&& 7).toUInt8
  setByte b idx (if value then byte ||| mask else byte &&& ~~~mask)

@[simp] theorem size_setByte (b : ByteArray) (i : USize) (v : UInt8) :
    (setByte b i v).size = b.size := by
  unfold setByte
  split
  · exact Array.size_set (byteInBounds ‹i < b.usize›)
  · rfl

@[simp] theorem size_setBit (b : ByteArray) (i : USize) (v : Bool) :
    (setBit b i v).size = b.size := by
  simp [setBit]

def zeroBytes (b : ByteArray) (first : USize) : Nat → ByteArray
  | 0 => b
  | n + 1 => zeroBytes (setByte b first 0) (first + 1) n

def copyBytes (b : ByteArray) (source target : USize) : Nat → ByteArray
  | 0 => b
  | n + 1 =>
    let value := getByte b source
    copyBytes (setByte b target value) (source + 1) (target + 1) n

private def fillArena (b : ByteArray) : Nat → ByteArray
  | 0 => b
  | n + 1 => fillArena (b.push 0) n

/-- Reserve and initialize all storage before processing any packet. -/
@[never_extract]
def makeArena (f size : USize) : ByteArray :=
  let arena := fillArena (ByteArray.emptyWithCapacity size.toNat) size.toNat
  (setWord arena widthWord f).markLinear

end PocketPlus.Imperative.Workspace
