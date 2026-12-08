# PocketPlus (Scala / Stainless)

## Setup

Only sbt and a JDK are needed: `build.sbt` gets Stainless from Maven Central, as its library and
its plugin for the Scala 3 compiler. Compiling the project (`sbt compile`, `sbt runMain ...`) does
not verify it: the plugin only removes the ghost code there.

## Running the tests

There is no `sbt test` suite here — tests are plain `main` methods that print
`PASS`/`FAIL` per case and exit non-zero on failure. Run them with `sbt runMain`
from the `scala/` directory:

```bash
sbt "runMain pocket.test.SpecTest"
```

Checks `Encoder` (in `specification/Encoder.scala`) against hand-written cases and the
differential test vectors in `src/test/res/test-vectors/differential/cases.json`.

```bash
sbt "runMain pocket.test.CrossCheckTest"
```

Cross-checks the Stainless-verified `List[Boolean]` encoder (`Encoder`) against
the array-based `Decompressor` in `PocketPlus.scala`, over randomized packet sequences
at several values of `F`.

```bash
sbt "runMain pocket.test.RoundTripTest"
```

Round-trips randomized packet sequences (fixed seed, 50 runs of 120 steps) through
`Encoder.step` and `Decoder.step` (in `specification/Encoder.scala` and `specification/Decoder.scala`), with random `R_t`, `p_t`,
`f_t`, `r_t`. It checks that every input vector is recovered and that the decoder state
stays in sync with the encoder (`decoderView`). It also checks that malformed packets are rejected.

```bash
sbt "runMain pocket.test.ImperativeCrossCheckTest"
```

Cross-checks the imperative codec (`PocketImperative.scala`), run on the JVM, against the specification
on randomized packet sequences (fixed seed, a few minutes): `encodeStep` must write the bits of
`Encoder.step` and leave a state that represents the state of the specification, and `decodeStep` must
consume a packet exactly when `Decoder.step` accepts it, with the same result. It also checks that a
step that fails (output buffer too small, malformed packet) leaves its state unchanged, and runs the
imperative encoder on the differential test vectors. The imperative codec is otherwise tested as
generated C, by the Python suite of `../python`.

```bash
sbt "runMain pocket.Main"
```

Runnable demo that compresses a couple of hand-picked input vectors and prints every
intermediate bit vector, for eyeballing the packet layout against the blue book
(section 5.3.3).

## Stainless verification


Run `sbt verify/clean verify/compile`: the `verify` project of `build.sbt` compiles the verified
sources (`verifiedSources`, the spec, the imperative codec and its data structures) with
verification on. Stainless reads its options from `stainless.conf`.

For local development, `./verify.sh` runs a `stainless` installed on the `PATH` on the same files
instead (`./verify.sh --parallel N` checks N VCs at a time, and a Stainless option can follow).

`sbt genc` translates the imperative codec to C, into `../native/generated/` (used by
`../native/build.sh` and the Visual Studio project).

### Main interest points

- main encoder implementation: specification/Encoder.scala:105
  - which uses the `outputVector` function which follows the blue book closely: specification/Encoder.scala:151

- main decoder implementation: specification/Decoder.scala:20
  - which uses the `decodeOutputVector` function which mirrors the `outputVector` function: specification/Decoder.scala:63

- main invertibility theorems:
  - `mainRoundTripTheorem`: specification/RoundTripProof.scala:25
    - proves that the decoding an encoded vector returns the original vector, for all possible inputs and states
  - `mainStateSynchronizationTheorem`: specification/RoundTripProof.scala:51
    - proves that the decoder state stays in sync with the encoder state, for all possible inputs and states, after encoding and decoding a vector

- invertibility of sub-functions:
  - `lemmarunLengthEncodeRoundTrip`: specification/RunLengthEncDec.scala:436

An overview figure of one encode/decode step and of the main theorems is in
[`docs/verification_overview.md`](../../docs/verification_overview.md).
