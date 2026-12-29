# Verification Overview

This document gives a short tour of the Stainless-verified functional specification of the
POCKET+ codec (CCSDS 124.0-B-1), in the
[`pocket.specification`](../pocketplus/scala/src/main/scala/pocket/specification) package. The
encoder and decoder are written on `List[Boolean]` bit vectors. The main theorems prove that
decoding gives back every input vector and that the decoder stays in sync with the encoder.

## One encode/decode step and the main theorems

![One encode/decode step, its sub-functions and the two main theorems](images/encode-decode-step.svg)

## Pointers to the code

The `pocket.specification` package defines the reference version (V0).

- [`RunLengthEncDec.scala`](../pocketplus/scala/src/main/scala/pocket/specification/RunLengthEncDec.scala):
  the basic encoding functions of the blue book (section 5.2) and their round-trip lemmas.
- [`EncoderState.scala`](../pocketplus/scala/src/main/scala/pocket/specification/EncoderState.scala): the encoder state.
- [`DecoderState.scala`](../pocketplus/scala/src/main/scala/pocket/specification/DecoderState.scala): the decoder state, and `decoderView`.
- [`EncDecUtils.scala`](../pocketplus/scala/src/main/scala/pocket/specification/EncDecUtils.scala):
  what the encoder and the decoder share, and when their states are in sync.
- [`Encoder.scala`](../pocketplus/scala/src/main/scala/pocket/specification/Encoder.scala): the encoder.
- [`Decoder.scala`](../pocketplus/scala/src/main/scala/pocket/specification/Decoder.scala): the decoder.
- [`BitVectors.scala`](../pocketplus/scala/src/main/scala/pocket/specification/BitVectors.scala): the bit vector operations (XOR, OR, NOT, left shift, …).
- [`ListUtils.scala`](../pocketplus/scala/src/main/scala/pocket/specification/ListUtils.scala): lemmas about lists.
- [`RoundTripProof.scala`](../pocketplus/scala/src/main/scala/pocket/specification/RoundTripProof.scala):
  the round-trip proof, for one packet and for a trace.
- [`RobustnessProof.scala`](../pocketplus/scala/src/main/scala/pocket/specification/RobustnessProof.scala):
  the round trip of a trace with losses of up to Vₜ packets, from a decoder in sync.
- [`SynchronizationProof.scala`](../pocketplus/scala/src/main/scala/pocket/specification/SynchronizationProof.scala):
  the same round trip from the start of a stream, where the decoder only knows F.

**States**

- [`EncoderState`](../pocketplus/scala/src/main/scala/pocket/specification/EncoderState.scala#L27) is the
  encoder state Sₜ: t, F, M₀, Iₜ₋₁, Bₜ₋₁, Mₜ₋₁ and the history of the last D's and p's.
- [`DecoderState`](../pocketplus/scala/src/main/scala/pocket/specification/DecoderState.scala#L20) is the
  decoder state σₜ: t, F, Iₜ₋₁, Mₜ₋₁.
- [`decoderView`](../pocketplus/scala/src/main/scala/pocket/specification/DecoderState.scala#L32) is the function that projects the encoder state Sₜ to the decoder state σₜ.

**Entry points**

- Encoder: [`Encoder.step`](../pocketplus/scala/src/main/scala/pocket/specification/Encoder.scala#L113)
  - [`Encoder.outputVector`](../pocketplus/scala/src/main/scala/pocket/specification/Encoder.scala#L159)
    builds oₜ = hₜ ‖ qₜ ‖ uₜ and follows the blue book (sections 4 and 5.3) closely.
- Decoder: [`Decoder.step`](../pocketplus/scala/src/main/scala/pocket/specification/Decoder.scala#L20)
  - [`Decoder.decodeOutputVector`](../pocketplus/scala/src/main/scala/pocket/specification/Decoder.scala#L136)
    reads exactly one oₜ and rejects trailing bits.
  - [`Decoder.decodePrefix`](../pocketplus/scala/src/main/scala/pocket/specification/Decoder.scala#L63)
    reads one oₜ and returns the remaining bits.
  - [`Decoder.decodePacket`](../pocketplus/scala/src/main/scala/pocket/specification/Decoder.scala#L87)
    accepts a byte-aligned packet only if the remaining bits are 0 to 7 zeros.

**Main theorems** (in `object RoundTripProof`)

- [`mainRoundTripTheorem`](../pocketplus/scala/src/main/scala/pocket/specification/RoundTripProof.scala#L25):
  decoding an encoded vector gives back the original vector, for every state, input and parameters.
- [`mainStateSynchronizationTheorem`](../pocketplus/scala/src/main/scala/pocket/specification/RoundTripProof.scala#L51):
  after one step, the decoder state equals `decoderView` of the next encoder state.

Both are proved through
[`lemmaDecodeOutputVector`](../pocketplus/scala/src/main/scala/pocket/specification/RoundTripProof.scala#L567),
which relies on these lemmas:

- [`lemmaMaskFromHt`](../pocketplus/scala/src/main/scala/pocket/specification/RoundTripProof.scala#L520):
  Mₜ can be recovered from hₜ.
- [`lemmaInputChangesInsideMask`](../pocketplus/scala/src/main/scala/pocket/specification/RoundTripProof.scala#L554):
  the bits outside the mask are unchanged since Iₜ₋₁.
- [`lemmaDecodeFields`](../pocketplus/scala/src/main/scala/pocket/specification/RoundTripProof.scala#L406):
  each field of the packet is decoded in turn.

**Invertibility of the sub-functions**

| Encoder side | Decoder side | Round-trip lemma |
|---|---|---|
| `runLengthEncode` (RLE) | `runLengthEncodingSize` + `runLengthDecode` | [`lemmarunLengthEncodeRoundTrip`](../pocketplus/scala/src/main/scala/pocket/specification/RunLengthEncDec.scala#L436), [`lemmaRunLengthEncodingSizeCorrectWithSuffix`](../pocketplus/scala/src/main/scala/pocket/specification/RunLengthEncDec.scala#L483) |
| `encodeNBits(·, 4, ·)` (BIT₄) | `decodeNBits` | [`lemmaEncodeNBitsDecodeNBitsRoundTrip`](../pocketplus/scala/src/main/scala/pocket/specification/RunLengthEncDec.scala#L621) |
| `countEncode` (COUNT) | `countDecodePrefix` | [`lemmaCountEncodeDecodeRoundTripWithSuffix`](../pocketplus/scala/src/main/scala/pocket/specification/RunLengthEncDec.scala#L563) |
| `bitExtractionFunction` (BE) | `bitInsertionFunction` (BI) | [`lemmaBitInsertionExtraction`](../pocketplus/scala/src/main/scala/pocket/specification/RunLengthEncDec.scala#L546) |
| `xor(m, leftShift(m))` | `maskFromDiff` | [`lemmaMaskFromDiff`](../pocketplus/scala/src/main/scala/pocket/specification/RoundTripProof.scala#L272) |

## Compact state in the first refinement (V1)

The specification (V0) and [`pocket.refinement1`](../pocketplus/scala/src/main/scala/pocket/refinement1)
(V1, named `R1` in the code) use the same packet format. The two `compact` functions below
map V0 states to V1 states. All histories are ordered newest first.

### Encoder state

For a V0 `EncoderState` named `s`, [`R1EncoderState.compact(s)`](../pocketplus/scala/src/main/scala/pocket/refinement1/R1EncoderState.scala#L26)
computes the following fields.

| V0 value | V1 field | Why this is sufficient |
|---|---|---|
| `min(s.t, 16)` | `t` | The test t > Rₜ gives the same answer because Rₜ ≤ 7. History lengths stop growing at 15. |
| `s.f` | `f` | The vector width is unchanged. |
| `s.itMinusOne`, `s.btMinusOne`, `s.mtMinusOne` | Same three fields | The mask and build updates use the previous input, build and mask. |
| `s.m0` | No separate field | At t = 0, `s.mtMinusOne == s.m0`. Later steps never read the initial mask. |
| `s.dts.take(7)` | `dts` | Xₜ is the OR of the current change vector and up to Rₜ previous change vectors. |
| `s.dts.map(isAllZero)` | `zeros` | Computing Vₜ only requires knowing which previous change vectors are zero. |
| `s.pts` | `pts` | The window for cₜ includes the current flag and up to 15 previous flags. |

Both `dts` and `zeros` come from the **full V0 history**. Once the history is full, V1 keeps
seven complete change vectors and 15 zero flags. For example, when Rₜ = 7,
[`R1Encoder.compVt`](../pocketplus/scala/src/main/scala/pocket/refinement1/R1Encoder.scala#L13)
skips the seven newest flags and counts the leading `true` flags in the remaining eight.
It adds that count to Rₜ to obtain Vₜ.

### Decoder state

[`R1DecoderState.compact`](../pocketplus/scala/src/main/scala/pocket/refinement1/R1DecoderState.scala#L14)
copies `f`, `itMinusOne` and `mtMinusOne` from `DecoderState` and drops `t`.
Both decoders call [`Decoder.decodeFields`](../pocketplus/scala/src/main/scala/pocket/specification/Decoder.scala#L141),
which accepts the result of [`Decoder.decodeFieldsPrefix`](../pocketplus/scala/src/main/scala/pocket/specification/Decoder.scala#L156)
only for an empty suffix. Neither function reads the clock. These three fields also form the
[`decoderView`](../pocketplus/scala/src/main/scala/pocket/refinement1/R1DecoderState.scala#L17)
of an R1 encoder state.

### What the proofs establish

[`R1EncoderProof.lemmaR1StepEquivalent`](../pocketplus/scala/src/main/scala/pocket/refinement1/R1EncoderProof.scala#L18)
and [`R1DecoderProof.lemmaR1StepEquivalent`](../pocketplus/scala/src/main/scala/pocket/refinement1/R1DecoderProof.scala#L12)
prove the same property for each codec step. If V0 returns `(result, next)` from `s`,
then V1 returns `(result, compact(next))` from `compact(s)` on the same input.
This includes malformed packets, for which both decoders return `None` and keep their state.

The encoder proof uses [`ListLemmas`](../pocketplus/scala/src/main/scala/pocket/ListLemmas.scala)
to show that keeping a shorter prefix preserves the changes read by the encoder and
that mapping `isAllZero` over the history preserves the length of the zero run.

Two inductions extend the step property to whole traces. In each case, the final V1 state
is the projection of the final V0 state.

- [`R1EncoderProof.lemmaR1EncodeTraceEquivalent`](../pocketplus/scala/src/main/scala/pocket/refinement1/R1EncoderProof.scala#L52)
  proves that both encoders emit the same packets for any valid input and parameter trace.
  [`lemmaClockSaturationPreservesTraceValidity`](../pocketplus/scala/src/main/scala/pocket/refinement1/R1EncoderProof.scala#L38)
  shows that saturating the clock preserves [`Encoder.paramsTraceValid`](../pocketplus/scala/src/main/scala/pocket/specification/Encoder.scala#L67).
- [`R1DecoderProof.lemmaR1DecodeTraceEquivalent`](../pocketplus/scala/src/main/scala/pocket/refinement1/R1DecoderProof.scala#L21)
  proves that both decoders return the same results for any packet sequence, including
  `None` at the same positions. The packets need not come from the encoder.

[`R1RoundTripProof`](../pocketplus/scala/src/main/scala/pocket/refinement1/R1RoundTripProof.scala)
uses the step lemmas and the V0 theorems to prove input recovery and synchronization
for one packet. For a lossless trace, it combines the two trace lemmas with the
[V0 trace theorem](../pocketplus/scala/src/main/scala/pocket/specification/RoundTripProof.scala#L72)
to prove that R1 recovers every input and ends in sync.

### Lost packets

[`R1Decoder.stepWithLoss`](../pocketplus/scala/src/main/scala/pocket/refinement1/R1Decoder.scala)
is `Decoder.stepWithLoss` without the clock. A lost packet is `None`. The state adds one number,
`missed`: how many vectors went by since the last one after which the state was right.
`missedAfter` decides from this count and the packet header whether the decoded vector is
guaranteed. `lemmaR1StepWithLossEquivalent` and `lemmaR1DecodeTraceWithLossEquivalent` prove
that V0 and V1 accept, reject and count alike on any sequence of packets and losses.

Two theorems of `R1RoundTripProof` cover traces with losses. Both require each loss to be
within the robustness (`RobustnessProof.validTraceWithLoss`). R1 then recovers the input
vector of every packet it receives and ends in sync, with no vector counted as missed.

| Theorem | Decoder before the trace |
|---|---|
| `traceRoundTripWithLossesTheorem` | In sync with the encoder, at any time step. |
| `streamRoundTripTheorem` | Any state with the right F, not synchronised. The encoder is at t = 0 with any M₀. |

The second one is the round trip of a whole stream. While t ≤ Rₜ every packet carries
the full mask and the raw input, so the first one received synchronises the decoder
(`SynchronizationProof.lemmaSynchronisingPacket`), also after a loss at the start.

The theorems start from a projected encoder state. The full V0 state serves as a witness in
the proof. No R1 step needs it at runtime.

## Mutable state in the second refinement

The second refinement lives in `pocket.refinement2`. The mutable states are
[`R2EncoderState`](../pocketplus/scala/src/main/scala/pocket/refinement2/R2EncoderState.scala) and
[`R2DecoderState`](../pocketplus/scala/src/main/scala/pocket/refinement2/R2DecoderState.scala).
Both refinements use R1 to compare states. The R1 function `compact` discards information
from a V0 state that future steps no longer need. The R2 ghost function `r1View` reads
the logical state from the mutable representation. For example, a V0 encoder state `s0`
and an R2 encoder state `s2` correspond when

```scala
R1EncoderState.compact(s0) == R2EncoderState.r1View(s2)
```

| R1 field | Mutable state read by `R2EncoderState.r1View` |
|---|---|
| `t`, `f` | The clock (saturating at 16) and vector width, converted to `BigInt`. |
| `itMinusOne`, `btMinusOne`, `mtMinusOne` | The first F bits of `lastInput`, `build` and `mask`, respectively. |
| `dts(k)` | The first F bits of slot `(historyHead - k) mod 7` in `changeHistory`, for `k < min(t, 7)`. Slots start on word boundaries. |
| `zeros(k)`, `pts(k)` | Bit k of `changeHistoryZero` and `newMaskHistory`, respectively, for `k < min(t, 15)`. Bit 0 is the newest flag. |

For example, after nine steps, the ring holds D₈ through D₂. With Rₜ = 7,
the scan starts at bit 7, which records whether D₁ was zero. If D₁ was nonzero,
Vₜ = 7. Otherwise the scan also counts D₀, which is always zero, giving Vₜ = 9.

`R2DecoderState.r1View` is an `R1DecoderStateWithLoss`. It reads `f`, `lastInput`, `mask`
and `missed`. Neither R2 view reads scratch space, padding bits or the decoder's clock.

[`R2Encoder`](../pocketplus/scala/src/main/scala/pocket/refinement2/R2Encoder.scala) and
[`R2Decoder`](../pocketplus/scala/src/main/scala/pocket/refinement2/R2Decoder.scala)
specify the initial views after a start or restart. Before an encoder update,
`computeVt` agrees with `R1Encoder.compVt`. The postcondition of `advanceEncoder`
equates the new view with the state returned by `R1Encoder.step` on the old view.
`advanceDecoder` commits an already reconstructed input and mask. Its postcondition
gives the R1 state constructed on successful decoding.

The decoder starts with a zero mask and `missed` at its maximum, so it is not synchronised.
If M₀ is nonzero, the masks of the two initial views differ. The first packet received
carries the full mask and the raw input, and synchronises the decoder.

### Encoding a packet

Let `(packet, next)` be the result of `R1Encoder.step` on the view of the encoder
before the call. The postcondition of `R2Encoder.encodeStep` covers both outcomes.

| Result | Output | Encoder view after the call |
| --- | --- | --- |
| `n >= 0` | The first `n` bits of `out` equal `packet`, so `n == packet.size`. | `next` |
| `ErrCapacity` | `packet.size > out.size`. The output may be partially written. | Unchanged |

The input bits are preserved in both cases. The proof uses the same state projection
for a retry because the preview only uses scratch space.
[`PacketWriter.lemmaPacketEquivalent`](../pocketplus/scala/src/main/scala/pocket/refinement2/PacketWriter.scala)
connects the fields written by R2 to `Encoder.assemblePacket`, shared by V0 and R1.
COUNT, RLE and bit extraction each specify the prefix they append and when they can
run out of space. The encoder calls `advanceEncoder` only after writing the last field.

### Decoding a packet

Both entry points call [`PacketReader.readFields`](../pocketplus/scala/src/main/scala/pocket/refinement2/PacketReader.scala).
Its contract uses `Decoder.decodeFieldsPrefix`, the parser underlying both V0 and
the exact-packet R1 decoder. The mutable parser reconstructs the mask in
`sentMask` and the input in `out`, leaving the previous input and mask available
until all checks pass.

| R2 entry point | Specification | Allowed suffix |
| --- | --- | --- |
| `decodeStep` | `Decoder.decodePrefix` | Any remaining bits |
| `decodePacket` | `Decoder.decodePacket` | Zero to seven zero bits in a byte-aligned packet |

Both postconditions are [`R2DecoderProof.agrees`](../pocketplus/scala/src/main/scala/pocket/refinement2/R2DecoderProof.scala).
It compares the call with the specification in the table, which decides whether the bits
form a packet, and with `R1Decoder.stepWithLoss`, which decides whether to accept it.

| Result | Meaning | Decoder after the call |
| --- | --- | --- |
| `n > 0` | `stepWithLoss` accepts the packet. `n` is its length in bits, `out` holds the input vector. | The next state of `stepWithLoss`, and the clock advances |
| `ErrMalformed` | The specification rejects the bits. | Unchanged |
| `ErrNotGuaranteed` | The bits form a packet, but `R1Decoder.missedAfter` rejects it. | Unchanged |

Dropping `n` bits from the packet gives the suffix returned by the specification.
The packet is preserved in every case.

### Lost packets in the second refinement

`R2Decoder.packetLost` is `stepWithLoss` on a lost packet. An application calls it once for
each packet that does not arrive, or that it gives up after an error. A rejection followed
by `packetLost` gives the state that `stepWithLoss` returns on a rejection.

The rule needs more of the packet than Iₜ and Mₜ: Vₜ, fₜ, rₜ, and whether the mask given
by hₜ is compatible with the full mask of qₜ. `readFields` leaves these in a
[`PacketHeader`](../pocketplus/scala/src/main/scala/pocket/refinement2/PacketHeader.scala). `PacketHeader.describes`
relates it to `Decoder.readHeader`. No extra buffer is needed: `out` is free until uₜ is
read, so it holds the mask of qₜ while `compareMasks` compares it with the one from hₜ.

### The round trip of a stream

[`R2RoundTripProof`](../pocketplus/scala/src/main/scala/pocket/refinement2/R2RoundTripProof.scala) states the round trip on
the mutable codecs. `send` and `receive` are the loops that an application writes around
`encodeStep`, `decodeStep` and `packetLost`. They refine `R1Encoder.encodeTrace` and
`R1Decoder.decodeTraceWithLoss` for any packets, so the theorems of `R1RoundTripProof`
apply. Three programs put them together, and their postconditions are the theorems.

| Program | States before | Losses | Result |
| --- | --- | --- | --- |
| `roundTrip` | In sync, at any time step | Within the robustness | `lose(inputs, lost)` |
| `roundTripFromStart` | `encoderInit` with any M₀, `decoderInit` | Within the robustness, also at the start | `lose(inputs, lost)` |
| `roundTripWithoutLoss` | `encoderInit` with any M₀, `decoderInit` | None | Every input vector |

`lose(inputs, lost)` is the list of input vectors with `None` for those whose packet is lost.
"Within the robustness" is `RobustnessProof.validTraceWithLoss`, as for V0 and V1. In each
program the two states are in sync at the end. The result is `None` exactly when some packet
does not fit in the output buffer. That `maxOutputBits(F)` bits are always enough is not proved.

These programs pass each packet with its exact length to `decodeStep`. For byte-aligned
packets, `decodePacket` refines `stepWithLoss` with the padding check, but the round trip is
only proved for `decodeStep`.

## Running the verification and the tests

From `pocketplus/scala/`:

- `./verify.sh` runs Stainless on the spec and the other Scala sources (settings in `stainless.conf`).
- `sbt "runMain pocket.test.RoundTripTest"` round-trips randomized packet sequences through
  `Encoder.step` and `Decoder.step`, and checks that malformed packets are rejected.
- `sbt "runMain pocket.test.SpecTest"` checks the encoder against hand-written cases and the
  differential test vectors, and `EntryPoints.readInputVectorLength` on a truncated packet.

See [`pocketplus/scala/README.md`](../pocketplus/scala/README.md) for the setup and the other tests.
