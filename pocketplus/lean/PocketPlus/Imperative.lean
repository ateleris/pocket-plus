import PocketPlus.Imperative.Encoder
import PocketPlus.Imperative.Decoder

namespace PocketPlus.Imperative

open Workspace

/-- The result is the number of bits written or consumed, or one of the workspace error codes. -/
@[inline] def result (arena : @& ByteArray) : USize :=
  if arena.usize < headerBytes then errArgument else getWord arena resultWord

/-- The time index saturates at 16, above the largest window used by the codec. -/
@[inline] def time (arena : @& ByteArray) : USize :=
  getWord arena timeWord

@[inline] private def encoderWidth (arena : @& ByteArray) : USize :=
  let f := getWord arena widthWord
  if validWidth f && arena.usize == encoderBytes f then f else 0

@[inline] private def decoderWidth (arena : @& ByteArray) : USize :=
  let f := getWord arena widthWord
  if validWidth f && arena.usize == decoderBytes f then f else 0

/-- Allocate a zeroed encoder workspace for a fixed width. An invalid width yields an empty array. -/
@[never_extract, export pocket_lean_encoder_new]
def newEncoder (f : USize) : ByteArray :=
  if validWidth f then
    setWord (makeArena f (encoderBytes f)) historyZeroWord 127
  else
    ByteArray.empty

/-- Allocate a zeroed decoder workspace for a fixed width. An invalid width yields an empty array. -/
@[never_extract, export pocket_lean_decoder_new]
def newDecoder (f : USize) : ByteArray :=
  if validWidth f then makeArena f (decoderBytes f) else ByteArray.empty

/-- Create a fresh workspace at the start of an IO stream, even for a constant width. -/
@[noinline]
def newEncoderIO (f : USize) : BaseIO ByteArray := do
  return newEncoder f

/-- Create a fresh decoder workspace at the start of an IO stream. -/
@[noinline]
def newDecoderIO (f : USize) : BaseIO ByteArray := do
  return newDecoder f

/-- Stage an initial-mask bit. Set all mask bits before resetting the encoder. -/
def encoderSetInitialMaskBit (arena : ByteArray) (index : USize) (value : Bool) : ByteArray :=
  let f := encoderWidth arena
  if index < f then setBit arena (slot f 4 + index) value else arena

/-- Restart a stream with the staged initial mask, reusing the allocated storage. -/
@[export pocket_lean_encoder_reset]
def encoderReset (arena : ByteArray) : ByteArray :=
  let f := encoderWidth arena
  if f == 0 then
    arena
  else
    let stride := (vectorStride f >>> 3).toNat
    let arena := copyBytes arena (slot f 4 >>> 3) (slot f 1 >>> 3) (bytesForBits f).toNat
    let arena := zeroBytes arena (slot f 0 >>> 3) stride
    let arena := zeroBytes arena (slot f 2 >>> 3) stride
    let arena := zeroBytes arena (slot f 8 >>> 3) (7 * stride)
    let arena := setWord arena timeWord 0
    let arena := setWord arena resultWord 0
    let arena := setWord arena historyHeadWord 0
    let arena := setWord arena historyZeroWord 127
    let arena := setWord arena zeroRunBeyondWord 0
    setWord arena newMaskHistoryWord 0

/-- Restart a decoder stream, preserving the packet buffer allocation. -/
@[export pocket_lean_decoder_reset]
def decoderReset (arena : ByteArray) : ByteArray :=
  let f := decoderWidth arena
  if f == 0 then
    arena
  else
    let arena := zeroBytes arena (slot f 0 >>> 3) (2 * (vectorStride f >>> 3).toNat)
    let arena := setWord arena timeWord 0
    setWord arena resultWord 0

/-- Stage an input bit for the next encoder step. -/
def encoderSetInputBit (arena : ByteArray) (index : USize) (value : Bool) : ByteArray :=
  let f := encoderWidth arena
  if index < f then setBit arena (slot f 6 + index) value else arena

/-- Read the emitted packet, or false outside the last successful result's range. -/
def encoderGetPacketBit (arena : @& ByteArray) (index : USize) : Bool :=
  let f := encoderWidth arena
  let written := result arena
  if f != 0 && written ≤ maxPacketBits f && index < written then
    getBit arena (encoderPacket f + index)
  else
    false

/-- Stage a received packet bit. The supplied length in decode limits the parser's view. -/
def decoderSetPacketBit (arena : ByteArray) (index : USize) (value : Bool) : ByteArray :=
  let f := decoderWidth arena
  if f != 0 && index < maxPacketBits f then
    setBit arena (decoderPacket f + index) value
  else
    arena

/-- Read the last successfully decoded input. -/
def decoderGetOutputBit (arena : @& ByteArray) (index : USize) : Bool :=
  let f := decoderWidth arena
  if index < f then getBit arena (slot f 0 + index) else false

/-- Encode one vector. Keep only the returned reference to the workspace between operations. -/
@[export pocket_lean_encode]
def encode (arena : ByteArray) (pt ft rt : Bool) (robustness capacity : USize) : ByteArray :=
  if encoderWidth arena == 0 then setWord arena resultWord errArgument
  else Encoder.encodeStep arena pt ft rt robustness capacity

/-- Decode a whole packet with exact set, or consume one packet prefix otherwise. -/
@[export pocket_lean_decode]
def decode (arena : ByteArray) (packetBits : USize) (exact : Bool) : ByteArray :=
  if decoderWidth arena == 0 then setWord arena resultWord errArgument
  else Decoder.decodeStep arena packetBits exact

end PocketPlus.Imperative
