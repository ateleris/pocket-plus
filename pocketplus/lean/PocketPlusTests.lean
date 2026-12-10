import Lean.Data.Json
import PocketPlus.Imperative
import PocketPlus.Specification.Encoder
import PocketPlus.Specification.Decoder

open Lean
open PocketPlus
open PocketPlus.Specification

private structure Flags where
  pt : Bool
  ft : Bool
  rt : Bool

private structure DifferentialCase where
  name : String
  width : Nat
  robustness : Nat
  initialMask : Bits
  packets : Array Bits
  flags : Array Flags
  expected : Array UInt8

private def assertTest (condition : Bool) (message : String) : IO Unit := do
  unless condition do
    throw (IO.userError message)

private def ofExcept {α : Type} (result : Except String α) : IO α :=
  match result with
  | .ok value => pure value
  | .error message => throw (IO.userError message)

private def ofOption {α : Type} (result : Option α) (message : String) : IO α :=
  match result with
  | some value => pure value
  | none => throw (IO.userError message)

private def hexDigit (digit : Char) : Except String Nat :=
  if '0' ≤ digit ∧ digit ≤ '9' then
    .ok (digit.toNat - '0'.toNat)
  else
    let digit := digit.toLower
    if 'a' ≤ digit ∧ digit ≤ 'f' then
      .ok (digit.toNat - 'a'.toNat + 10)
    else
      .error s!"invalid hex digit {digit}"

private def hexBytes (hex : String) : Except String (Array UInt8) :=
  go hex.toList #[]
where
  go : List Char → Array UInt8 → Except String (Array UInt8)
    | [], bytes => pure bytes
    | [_], _ => throw "odd number of hex digits"
    | hi :: lo :: rest, bytes => do
      let hi ← hexDigit hi
      let lo ← hexDigit lo
      go rest (bytes.push (UInt8.ofNat (16 * hi + lo)))

private def bitsOfHex (width : Nat) (hex : String) : Except String Bits := do
  let bytes ← hexBytes hex
  if bytes.size != (width + 7) / 8 then
    throw s!"expected {(width + 7) / 8} bytes for a {width}-bit vector, got {bytes.size}"
  let bits := bytes.toList.flatMap fun byte =>
    (List.range 8).map fun offset => byte.toNat.testBit (7 - offset)
  pure (bits.take width)

private def paddedBytes (bits : Bits) : Array UInt8 := Id.run do
  let mut bytes := #[]
  let mut byte : UInt8 := 0
  let mut used := 0
  for bit in bits do
    byte := byte * 2 + (if bit then 1 else 0)
    used := used + 1
    if used == 8 then
      bytes := bytes.push byte
      byte := 0
      used := 0
  if used != 0 then
    bytes := bytes.push (byte * UInt8.ofNat (2 ^ (8 - used)))
  pure bytes

private def getField (json : Json) (key : String) (parse : Json → Except String α) :
    Except String α := do
  parse (← json.getObjVal? key)

private def parseFlags (json : Json) : Except String Flags := do
  let readFlag := fun key => do
    let n ← getField json key Json.getNat?
    if n ≤ 1 then pure (n == 1) else throw s!"invalid value for flag {key}: {n}"
  pure ⟨← readFlag "pt", ← readFlag "ft", ← readFlag "rt"⟩

private def parseCase (json : Json) : Except String DifferentialCase := do
  let name ← getField json "id" Json.getStr?
  let width ← getField json "F" Json.getNat?
  let robustness ← getField json "R" Json.getNat?
  let initialMask ← bitsOfHex width (← getField json "m0" Json.getStr?)
  let packetHex ← getField json "packets" Json.getArr?
  let packets ← packetHex.mapM fun raw => do bitsOfHex width (← raw.getStr?)
  let flags ← (← getField json "flags" Json.getArr?).mapM parseFlags
  let expected ← hexBytes (← getField json "compressed" Json.getStr?)
  if packets.isEmpty || packets.size != flags.size then
    throw s!"{name}: expected one flag triple per packet in a nonempty sequence"
  pure { name, width, robustness, initialMask, packets, flags, expected }

private def readCases (path : System.FilePath) : IO (Array DifferentialCase) := do
  let source ← IO.FS.readFile path
  ofExcept do
    let json ← Json.parse source
    let cases ← getField json "cases" Json.getArr?
    if cases.isEmpty then
      throw s!"no differential cases in {path}"
    cases.mapM parseCase

private def initialEncoder (width : Nat) (mask : Bits) : IO EncoderState := do
  if hWidth : 1 ≤ width ∧ width ≤ RunLengthEncDec.maxF then
    if hMask : mask.length = width then
      return EncoderState.initial width mask (List.replicate width false)
        hWidth hMask (by simp)
  throw (IO.userError s!"invalid encoder initial state (width {width}, mask {mask.length})")

private def initialDecoder (width : Nat) (previous mask : Bits) : IO DecoderState := do
  if hWidth : 1 ≤ width ∧ width ≤ RunLengthEncDec.maxF then
    if hPrevious : previous.length = width then
      if hMask : mask.length = width then
        return DecoderState.initial width previous mask hWidth hPrevious hMask
  throw (IO.userError s!"invalid decoder initial state (width {width})")

private def bitsOf (text : String) : Bits :=
  text.toList.map (· == '1')

private def sameDecoderState (left right : DecoderState) : Bool :=
  left.t == right.t && left.f == right.f &&
    left.itMinusOne == right.itMinusOne && left.mtMinusOne == right.mtMinusOne

private def encodeStep (state : EncoderState) (input : Bits) (flags : Flags) (robustness : Nat) :
    IO (Bits × EncoderState) :=
  ofOption (Encoder.step? state input flags.pt flags.ft flags.rt robustness)
    s!"encoder rejected the parameters at t={state.t} (F={state.f}, R={robustness})"

private def decodeStep (state expectedState : DecoderState) (packet input : Bits) : IO DecoderState := do
  let (decoded, nextState) := Decoder.step state packet
  assertTest (decoded == some input) s!"round trip failed at t={state.t} (F={state.f})"
  assertTest (sameDecoderState nextState expectedState)
    s!"decoder state diverged at t={state.t} (F={state.f})"
  pure nextState

private def writeArenaBits (set : ByteArray → USize → Bool → ByteArray)
    (arena : ByteArray) (bits : Bits) : ByteArray := Id.run do
  let mut arena := arena
  let mut i : USize := 0
  for bit in bits do
    arena := set arena i bit
    i := i + 1
  pure arena

private def readArenaBits (get : (@& ByteArray) → USize → Bool) (arena : @& ByteArray)
    (length : Nat) : Bits :=
  (List.range length).map fun i => get arena i.toUSize

private def readVector (arena : @& ByteArray) (width vector : Nat) : Bits :=
  let start := Imperative.Workspace.slot width.toUSize vector.toUSize
  readArenaBits (fun arena i => Imperative.Workspace.getBit arena (start + i)) arena width

private def initialImperativeEncoder (width : Nat) (mask : Bits) : BaseIO ByteArray := do
  let arena ← Imperative.newEncoderIO width.toUSize
  pure (Imperative.encoderReset (writeArenaBits Imperative.encoderSetInitialMaskBit arena mask))

private def assertImperativeEncoderState (arena : @& ByteArray) (expected : EncoderState) : IO Unit := do
  assertTest (Imperative.time arena == (min expected.t 16).toUSize &&
    readVector arena expected.f 0 == expected.itMinusOne &&
    readVector arena expected.f 1 == expected.mtMinusOne &&
    readVector arena expected.f 2 == expected.btMinusOne)
    s!"imperative encoder state diverged at t={expected.t} (F={expected.f})"

private def assertImperativeDecoderState (arena : @& ByteArray) (expected : DecoderState) : IO Unit := do
  assertTest (Imperative.time arena == (min expected.t 16).toUSize &&
    readArenaBits Imperative.decoderGetOutputBit arena expected.f == expected.itMinusOne &&
    readVector arena expected.f 1 == expected.mtMinusOne)
    s!"imperative decoder state diverged at t={expected.t} (F={expected.f})"

private def imperativeEncodeStep (arena : ByteArray) (input : Bits) (flags : Flags)
    (robustness : Nat) (packet : Bits) (expected : EncoderState) : IO ByteArray := do
  let arena := writeArenaBits Imperative.encoderSetInputBit arena input
  let arena := Imperative.encode arena flags.pt flags.ft flags.rt robustness.toUSize
    (Imperative.Workspace.maxPacketBits expected.f.toUSize)
  assertTest (Imperative.result arena == packet.length.toUSize)
    s!"imperative encoder produced {Imperative.result arena} instead of {packet.length} bits at t={expected.t - 1}"
  assertTest (readArenaBits Imperative.encoderGetPacketBit arena packet.length == packet)
    s!"imperative packet differs from the specification at t={expected.t - 1} (F={expected.f})"
  assertImperativeEncoderState arena expected
  pure arena

private def imperativeDecodeStep (arena : ByteArray) (packet : Bits) (expected : DecoderState) :
    IO ByteArray := do
  let arena := writeArenaBits Imperative.decoderSetPacketBit arena packet
  let arena := Imperative.decode arena packet.length.toUSize true
  assertTest (Imperative.result arena == packet.length.toUSize)
    s!"imperative decoder rejected the packet at t={expected.t - 1} (F={expected.f})"
  assertImperativeDecoderState arena expected
  pure arena

private def handCase : IO Unit := do
  let enc ← initialEncoder 8 (List.replicate 8 false)
  let input := bitsOf "10100011"
  let (packet, nextEnc) ← encodeStep enc input ⟨true, true, true⟩ 0
  assertTest (packet == bitsOf "100000011011100011010100011") "unexpected first packet"
  discard <| decodeStep (DecoderState.decoderView enc) (DecoderState.decoderView nextEnc) packet input

private def traceCase : IO Unit := do
  let zeros := List.replicate 8 false
  let enc := EncoderState.initial 8 zeros zeros (by decide) (by simp [zeros]) (by simp [zeros])
  let first := bitsOf "10100011"
  let second := bitsOf "10100001"
  let inputs : List Encoder.Input := [⟨first, true, true, true, 0⟩,
    ⟨second, false, false, false, 0⟩]
  let (packets, nextEnc) := Encoder.encodeTrace enc inputs (by
    simp [Encoder.traceValid, inputs, enc, EncoderState.initial, first, second, bitsOf])
  let (decoded, nextDec) := Decoder.decodeTrace (DecoderState.decoderView enc) packets
  assertTest (decoded == [some first, some second]) "trace did not recover all inputs in order"
  assertTest (sameDecoderState nextDec (DecoderState.decoderView nextEnc)) "trace states diverged"

private def malformedCases : IO Unit := do
  let enc ← initialEncoder 8 (List.replicate 8 false)
  let input := List.replicate 8 true
  let (valid, nextEnc) ← encodeStep enc input ⟨true, true, true⟩ 0
  let dec := DecoderState.decoderView enc
  let truncated := valid.take (valid.length - 1)
  let trailing := valid ++ [false]
  let correctCount := RunLengthEncDec.countEncode 8 (by decide)
  let wrongCount := RunLengthEncDec.countEncode 7 (by decide)
  let wrongWidth := valid.take (valid.length - input.length - correctCount.length) ++
    wrongCount ++ input
  for (name, packet) in [("empty", []), ("truncated", truncated), ("trailing bit", trailing),
      ("wrong COUNT(F)", wrongWidth)] do
    let (decoded, nextState) := Decoder.step dec packet
    assertTest (decoded.isNone && sameDecoderState nextState dec)
      s!"decoder accepted or advanced state on malformed input ({name})"
  let (results, finalState) := Decoder.decodeTrace dec [truncated, valid]
  assertTest (results == [none, some input]) "decoder trace did not recover after a malformed packet"
  assertTest (sameDecoderState finalState (DecoderState.decoderView nextEnc))
    "decoder trace did not synchronize after a malformed packet"
  assertTest ((Encoder.step? enc [] true true true 0).isNone) "accepted a wrong-width input"
  assertTest ((Encoder.step? enc input true false true 0).isNone) "accepted missing initial mask"
  assertTest ((Encoder.step? enc input true true false 0).isNone) "accepted compressed initial input"
  assertTest ((Encoder.step? enc input true true true 8).isNone) "accepted out-of-range robustness"

private def imperativeFailureCases : IO Unit := do
  let mask := bitsOf "10001100"
  let first := bitsOf "10100011"
  let second := bitsOf "10100100"
  let initial ← initialEncoder 8 mask
  let (packet, next) ← encodeStep initial first ⟨true, true, true⟩ 0
  let (tail, finalState) ← encodeStep next second ⟨false, false, false⟩ 0

  let enc ← initialImperativeEncoder 8 mask
  let enc := writeArenaBits Imperative.encoderSetInputBit enc first
  let enc := Imperative.encode enc true false true 0 100
  assertTest (Imperative.result enc == Imperative.Workspace.errArgument)
    "imperative encoder accepted a missing initial mask"
  assertImperativeEncoderState enc initial
  let enc := Imperative.encode enc true true true 8 100
  assertTest (Imperative.result enc == Imperative.Workspace.errArgument)
    "imperative encoder accepted an out-of-range robustness"
  assertImperativeEncoderState enc initial
  let size := packet.length.toUSize
  let enc := Imperative.encode enc true true true 0 (size - 1)
  assertTest (Imperative.result enc == Imperative.Workspace.errCapacity)
    "imperative encoder accepted a short output buffer"
  assertImperativeEncoderState enc initial
  let enc := Imperative.encode enc true true true 0 size
  assertTest (Imperative.result enc == size &&
    readArenaBits Imperative.encoderGetPacketBit enc packet.length == packet)
    "imperative encoder retry with exact capacity produced different bits"
  assertImperativeEncoderState enc next
  let enc := writeArenaBits Imperative.encoderSetInputBit enc second
  let tailSize := tail.length.toUSize
  let enc := Imperative.encode enc false false false 0 (tailSize - 1)
  assertTest (Imperative.result enc == Imperative.Workspace.errCapacity)
    "imperative encoder accepted a short buffer for a compressed packet"
  assertImperativeEncoderState enc next
  let packetBase := Imperative.Workspace.encoderPacket 8
  let retained := readArenaBits
    (fun arena i => Imperative.Workspace.getBit arena (packetBase + i)) enc packet.length
  assertTest (retained == packet) "capacity failure changed the previous packet bytes"
  let enc := Imperative.encode enc false false false 0 tailSize
  assertTest (Imperative.result enc == tailSize &&
    readArenaBits Imperative.encoderGetPacketBit enc tail.length == tail)
    "imperative compressed retry with exact capacity produced different bits"
  assertImperativeEncoderState enc finalState
  let restartedMask := bitsOf "00110001"
  let restarted ← initialEncoder 8 restartedMask
  let enc := Imperative.encoderReset
    (writeArenaBits Imperative.encoderSetInitialMaskBit enc restartedMask)
  assertImperativeEncoderState enc restarted

  let zeros := List.replicate 8 false
  let initialDecoderState ← initialDecoder 8 zeros zeros
  let stream := packet ++ tail
  let dec ← Imperative.newDecoderIO 8
  let dec := writeArenaBits Imperative.decoderSetPacketBit dec stream
  let dec := Imperative.decode dec stream.length.toUSize true
  assertTest (Imperative.result dec == Imperative.Workspace.errMalformed)
    "exact imperative decoding accepted trailing bits"
  assertImperativeDecoderState dec initialDecoderState
  let mut dec := Imperative.decode dec stream.length.toUSize false
  assertTest (Imperative.result dec == size) "prefix imperative decoding consumed the wrong length"
  assertImperativeDecoderState dec (DecoderState.decoderView next)

  for malformed in [[], tail.take (tail.length - 1), tail ++ [false]] do
    dec := writeArenaBits Imperative.decoderSetPacketBit dec malformed
    dec := Imperative.decode dec malformed.length.toUSize true
    assertTest (Imperative.result dec == Imperative.Workspace.errMalformed)
      "imperative decoder accepted a malformed second packet"
    assertImperativeDecoderState dec (DecoderState.decoderView next)
  dec ← imperativeDecodeStep dec tail (DecoderState.decoderView finalState)
  assertImperativeDecoderState (Imperative.decoderReset dec) initialDecoderState

private def firstDifference (left right : Array UInt8) : Nat := Id.run do
  let mut offset := 0
  for (actual, expected) in left.zip right do
    if actual != expected then
      return offset
    offset := offset + 1
  return offset

private def differentialCase (test : DifferentialCase) : IO Unit := do
  let mut enc ← initialEncoder test.width test.initialMask
  let mut dec := DecoderState.decoderView enc
  let mut impEnc ← initialImperativeEncoder test.width test.initialMask
  let mut impDec ← Imperative.newDecoderIO test.width.toUSize
  let mut goldenComparison := #[]
  for (input, flags) in test.packets.zip test.flags do
    let (packet, nextEnc) ← encodeStep enc input flags test.robustness
    let expected := DecoderState.decoderView nextEnc
    impEnc ← imperativeEncodeStep impEnc input flags test.robustness packet nextEnc
    let actualPacket := readArenaBits Imperative.encoderGetPacketBit impEnc packet.length
    goldenComparison := goldenComparison ++ paddedBytes actualPacket
    impDec ← imperativeDecodeStep impDec actualPacket expected
    dec ← decodeStep dec expected packet input
    enc := nextEnc
  unless goldenComparison == test.expected do
    let offset := firstDifference goldenComparison test.expected
    throw (IO.userError
      s!"golden bytes differ at offset {offset} (actual {goldenComparison.size}, expected {test.expected.size})")

private def randomBits (width : Nat) : IO Bits := do
  (List.range width).mapM fun _ => return (← IO.rand 0 3) == 0

private def roundTrip (width steps seed : Nat) : IO Unit := do
  IO.setRandSeed seed
  let mask ← randomBits width
  let mut enc ← initialEncoder width mask
  let mut impEnc ← initialImperativeEncoder width mask
  let mut impDec ← Imperative.newDecoderIO width.toUSize
  -- Start with arbitrary decoder vectors. The first packet carries a full mask and input.
  let mut dec ← initialDecoder width (← randomBits width) (← randomBits width)
  let mut input ← randomBits width
  for _ in [:steps] do
    let robustness ← IO.rand 0 7
    let force := enc.t ≤ robustness
    let pt := (← IO.rand 0 4) == 0
    let ft := force || (← IO.rand 0 3) == 0
    let rt := force || (← IO.rand 0 4) == 0
    let flags : Flags := ⟨pt, ft, rt⟩
    let (packet, nextEnc) ← encodeStep enc input flags robustness
    let expected := DecoderState.decoderView nextEnc
    impEnc ← imperativeEncodeStep impEnc input flags robustness packet nextEnc
    impDec ← imperativeDecodeStep impDec packet expected
    dec ← decodeStep dec expected packet input
    enc := nextEnc
    -- The next input flips a few bits, like the correlated vectors in Scala's RoundTripTest.
    input ← input.mapM fun bit => return if (← IO.rand 0 5) == 0 then !bit else bit

private def imperativeHistoryCase : IO Unit := do
  let mask := List.replicate 9 false
  let mut enc ← initialEncoder 9 mask
  let mut impEnc ← initialImperativeEncoder 9 mask
  let mut impDec ← Imperative.newDecoderIO 9
  for t in [:40] do
    -- Send one mask change, then leave it behind as the seven-slot ring wraps.
    let input := decide (t > 0) :: List.replicate 8 false
    let robustness := if t % 3 == 0 then 7 else 0
    let force := decide (t ≤ robustness)
    let flags : Flags := ⟨t == 2 || t == 3, force, force⟩
    let (packet, nextEnc) ← encodeStep enc input flags robustness
    impEnc ← imperativeEncodeStep impEnc input flags robustness packet nextEnc
    impDec ← imperativeDecodeStep impDec packet (DecoderState.decoderView nextEnc)
    enc := nextEnc

private def countCases : IO Unit := do
  let suffix : Bits := [true, false, true]
  for n in [1, 2, 32, 33, 34, 63, 64, 65, 66, 257, 8193, 8194, 32769, 32770, 65535] do
    if h : 1 ≤ n ∧ n ≤ RunLengthEncDec.maxF then
      let encoded := RunLengthEncDec.countEncode n h
      assertTest (RunLengthEncDec.countDecodePrefix (encoded ++ suffix) == some (n, suffix))
        s!"COUNT({n}) did not round-trip with its suffix"
    else
      throw (IO.userError s!"invalid COUNT test case: {n}")

private def runTest (name : String) (test : IO Unit) : IO Bool := do
  try
    test
    IO.println s!"PASS  {name}"
    return true
  catch error =>
    IO.eprintln s!"FAIL  {name}: {error}"
    return false

/-- Run from the Lean project or repository directory. An argument overrides the fixture path. -/
def main (args : List String) : IO UInt32 := do
  let fixture := "scala/src/test/res/test-vectors/differential/cases.json"
  let path ← match args with
    | path :: _ => pure (System.FilePath.mk path)
    | [] => do
      let sibling : System.FilePath := ".." / fixture
      if ← sibling.pathExists then pure sibling else pure ("pocketplus" / fixture)
  let mut ok ← runTest "t=0, F=8, uncompressed init" handCase
  ok := (← runTest "encode and decode a complete trace" traceCase) && ok
  ok := (← runTest "malformed packets and invalid encoder inputs" malformedCases) && ok
  ok := (← runTest "imperative capacity, retry, prefix decoding and reset" imperativeFailureCases) && ok
  ok := (← runTest "imperative history ring and older zero runs" imperativeHistoryCase) && ok
  ok := (← runTest "COUNT encoding boundaries" countCases) && ok
  for test in (← readCases path) do
    ok := (← runTest test.name (differentialCase test)) && ok
  for (width, steps, seed) in [(1, 40, 0), (9, 60, 1), (64, 60, 2), (512, 60, 3),
      (1024, 40, 4), (8192, 20, 5), (65535, 2, 6)] do
    ok := (← runTest s!"round trip (F={width}, {steps} steps, seed={seed})"
      (roundTrip width steps seed)) && ok
  return if ok then 0 else 1
