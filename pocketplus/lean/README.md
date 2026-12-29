# POCKET+ specification in Lean

This Lake project ports the functional encoder and decoder from the sibling Scala
`pocket.specification` package. The codec uses `List Bool` for vectors and packets,
`Nat` for sizes and counters, and `Option` for packet parsing. The state invariants
and conditions for a valid encoder step are propositions. Lemmas state postconditions
such as the widths and time indices of the resulting state, and that a rejected
packet leaves the decoder state intact. The specification is pure and uses Lean's
standard library.

The initial proof port covers COUNT, RLE, fixed-width fields, bit extraction and
insertion, mask reconstruction, and the first packet's round trip and state
synchronization. The trace theorem lifts a single-step round-trip proof to a
whole trace. The single-step proof for arbitrary later packets remains open.

## Build and test

From this directory, with [Elan](https://github.com/leanprover/elan) installed, run

```sh
lake build
lake test
```

`lake exe pocketPlusTests` runs the same executable directly. Like the Scala
`sbt runMain` test entry points, it prints pass or fail and exits nonzero on
failure. It checks a hand-written packet, shared C-generated differential
vectors, fixed-seed round trips and synchronization, and malformed packets. Run
the tests here or use `lake -d pocketplus/lean test` from the repository root.

The separate **Lean specification** workflow runs on manual dispatch with the
latest stable Lean 4 release. The `lean-toolchain` file pins the release used for
local development.

## Imperative codec

`PocketPlus.Imperative` processes each stream in one fixed-size `ByteArray`.
Vectors and packets are packed MSB first. The encoder keeps seven packed
change vectors and a running count of older zero changes. The Scala imperative
version also keeps seven change vectors, but replaces the count with 15 flags,
one for each recent change vector, which tell whether it was zero. The
executable behavior is checked against the functional specification and the C
golden vectors.

- Start with `newEncoderIO` or `newDecoderIO`. For a custom initial encoder mask,
  stage all its bits and call `encoderReset`. Both reset operations reuse the
  workspace.
- Stage a vector with `encoderSetInputBit`, call `encode`, then read the
  `result` bit length and the packet through `encoderGetPacketBit`.
- Stage received bits with `decoderSetPacketBit`, then call `decode` with the
  available bit length. Exact mode checks the entire packet. Prefix mode reports
  the consumed bit count. A failed step preserves the committed stream state.

Thread the returned workspace into the next write and keep a single reference
to it. Lean updates exclusive byte arrays in place. An alias can trigger
copy-on-write, and `LEAN_ABORT_ON_NONLINEAR=1` makes such a copy fail at runtime.
The IO constructors keep fresh workspaces out of Lean's cache of closed pure
expressions.

On Linux, run `./native/check-imperative-allocations.sh` from this directory to
check the compiled reset and step functions. The probe excludes initialization,
checks that both the arena and its storage keep their addresses, and counts
Lean small-object allocations and native allocator calls. It exercises four
widths through 65,535 bits, including capacity and malformed-packet paths.
The manual Lean workflow runs this probe as well as the differential tests.

See [Lean borrowing and the native allocation probe](borrowing-and-allocations.md)
for the compiler rules, the build and link steps, and what the probe measures.
