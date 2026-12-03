# Verification Overview

This document gives a short tour of the Stainless-verified functional specification of the
POCKET+ codec (CCSDS 124.0-B-1), in the
[`pocket.specification`](../pocketplus/scala/src/main/scala/pocket/specification) package. The
encoder and decoder are written on `List[Boolean]` bit vectors. The main theorems prove that
decoding gives back every input vector and that the decoder stays in sync with the encoder.

## One encode/decode step and the main theorems

![One encode/decode step, its sub-functions and the two main theorems](images/encode-decode-step.svg)

## Pointers to the code

The package has these files:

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

**States**

- [`EncoderState`](../pocketplus/scala/src/main/scala/pocket/specification/EncoderState.scala#L27) is the
  encoder state Sₜ: t, F, M₀, Iₜ₋₁, Bₜ₋₁, Mₜ₋₁ and the history of the last D's and p's.
- [`DecoderState`](../pocketplus/scala/src/main/scala/pocket/specification/DecoderState.scala#L20) is the
  decoder state σₜ: t, F, Iₜ₋₁, Mₜ₋₁.
- [`decoderView`](../pocketplus/scala/src/main/scala/pocket/specification/DecoderState.scala#L32) is the function that projects the encoder state Sₜ to the decoder state σₜ.

**Entry points**

- Encoder: [`Encoder.step`](../pocketplus/scala/src/main/scala/pocket/specification/Encoder.scala#L105)
  - [`Encoder.outputVector`](../pocketplus/scala/src/main/scala/pocket/specification/Encoder.scala#L151)
    builds oₜ = hₜ ‖ qₜ ‖ uₜ and follows the blue book (sections 4 and 5.3) closely.
- Decoder: [`Decoder.step`](../pocketplus/scala/src/main/scala/pocket/specification/Decoder.scala#L20)
  - [`Decoder.decodeOutputVector`](../pocketplus/scala/src/main/scala/pocket/specification/Decoder.scala#L63)
    mirrors `outputVector`: it reads oₜ field by field and returns `None` on a malformed packet.

**Main theorems** (in `object RoundTripProof`)

- [`mainRoundTripTheorem`](../pocketplus/scala/src/main/scala/pocket/specification/RoundTripProof.scala#L25):
  decoding an encoded vector gives back the original vector, for every state, input and parameters.
- [`mainStateSynchronizationTheorem`](../pocketplus/scala/src/main/scala/pocket/specification/RoundTripProof.scala#L51):
  after one step, the decoder state equals `decoderView` of the next encoder state.

Both are proved through
[`lemmaDecodeOutputVector`](../pocketplus/scala/src/main/scala/pocket/specification/RoundTripProof.scala#L565),
which relies on these lemmas:

- [`lemmaMaskFromHt`](../pocketplus/scala/src/main/scala/pocket/specification/RoundTripProof.scala#L518):
  Mₜ can be recovered from hₜ.
- [`lemmaInputChangesInsideMask`](../pocketplus/scala/src/main/scala/pocket/specification/RoundTripProof.scala#L552):
  the bits outside the mask are unchanged since Iₜ₋₁.
- [`lemmaDecodeFields`](../pocketplus/scala/src/main/scala/pocket/specification/RoundTripProof.scala#L404):
  each field of the packet is decoded in turn.

**Invertibility of the sub-functions**

| Encoder side | Decoder side | Round-trip lemma |
|---|---|---|
| `runLengthEncode` (RLE) | `runLengthEncodingSize` + `runLengthDecode` | [`lemmarunLengthEncodeRoundTrip`](../pocketplus/scala/src/main/scala/pocket/specification/RunLengthEncDec.scala#L436), [`lemmaRunLengthEncodingSizeCorrectWithSuffix`](../pocketplus/scala/src/main/scala/pocket/specification/RunLengthEncDec.scala#L483) |
| `encodeNBits(·, 4, ·)` (BIT₄) | `decodeNBits` | [`lemmaEncodeNBitsDecodeNBitsRoundTrip`](../pocketplus/scala/src/main/scala/pocket/specification/RunLengthEncDec.scala#L621) |
| `countEncode` (COUNT) | `countDecodePrefix` | [`lemmaCountEncodeDecodeRoundTripWithSuffix`](../pocketplus/scala/src/main/scala/pocket/specification/RunLengthEncDec.scala#L563) |
| `bitExtractionFunction` (BE) | `bitInsertionFunction` (BI) | [`lemmaBitInsertionExtraction`](../pocketplus/scala/src/main/scala/pocket/specification/RunLengthEncDec.scala#L546) |
| `xor(m, leftShift(m))` | `maskFromDiff` | [`lemmaMaskFromDiff`](../pocketplus/scala/src/main/scala/pocket/specification/RoundTripProof.scala#L272) |

## Running the verification and the tests

From `pocketplus/scala/`:

- `./verify.sh` runs Stainless on the spec and the other Scala sources (settings in `stainless.conf`).
- `sbt "runMain pocket.test.RoundTripTest"` round-trips randomized packet sequences through
  `Encoder.step` and `Decoder.step`, and checks that malformed packets are rejected.
- `sbt "runMain pocket.test.SpecTest"` checks the encoder against hand-written cases and the
  differential test vectors.

See [`pocketplus/scala/README.md`](../pocketplus/scala/README.md) for the setup and the other tests.
