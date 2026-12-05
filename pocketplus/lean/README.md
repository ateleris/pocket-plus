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
