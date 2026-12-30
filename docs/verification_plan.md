# Verification Plan (WP 2.2)

Matt Bovel, Samuel Chassot, Viktor Kunčak  
19.10.2026

## Introduction

The document implements the verifiation plan, as described in WP 2.2 at page 27 of the proposal (doc-number: ATS-2026-RHEA-Vol1, issue: I1R0, release date: 31.03.2026):

> Institution: EPFL  
> WP Manager: V. Kunčak  
> Start Event: MS-1 (T0+3), Planned Date: 01.09.2026  
> End Event: MS-2 (T0+5), Planned Date: 02.11.2026  
> Issue 1  
> Issue Date: 12.03.2026
>
> Objectives: 
> - Define the scope and structure of formal verification for the activity.
> - Specify  which  components  will  be  formally  verified,  which  properties  will  be  proven,  and which Stainless proof patterns apply. 
> 
> Inputs: 
> - D1 (Requirements Document)
> - D2 (Review of CCSDS 124 Standard) 
> 
> Tasks: 
> - Specification of which components will be formally verified (core encoder/decoder state machine, validity checks, robustness-level accounting) 
> - Selection  of  Stainless  proof  patterns  applicable  to  the  compression/decompression  algorithms 
> - Definition of the boundary between formally verified and tested-only components 
>
> Outputs: 
> - Formal verification plan annex to D3

## Structure

### Scope

The formally verified part of SW2 is the core of the codec: the mask update (blue book section 4), the basic encoding functions (5.2), the encoding step (5.3), the decoding step with its validity checks (green book 3.3). Everything around this core (packet framing, loss detection, parameter scheduling, multiplexing, monitoring, the C shim) is only tested. The boundary is given in _Tested-only features_ below.

### Two implementations and a refinement

The core is written twice, in two subsets of Scala that Stainless verifies:

- The **functional specification** is a purely functional, **executable** model of the encoder and the decoder. It is the reference: the properties below are stated and proven on it.
- The **imperative implementation** is the fast, low-level version from which Stainless GenC generates the C99 code delivered in SW2. It is written in the GenC-compatible imperative subset of Scala and shaped by the flight constraints of D1: no allocation after initialisation, bounded stack, integer and bitwise operations only, bit-exact output.

| | Functional specification | Imperative implementation |
|---|---|---|
| State | immutable record passed to and returned by each step | caller-allocated struct mutated in place (the context object of R-PERF-07) |
| Integers | unbounded `BigInt` | `Int`, `UInt` and `UShort` compiled to `int32_t`, `uint32_t` and `uint16_t` in C. Stainless checks overflows (`strict-arithmetic`). |
| Bit vectors | singly linked lists of booleans, MSB first; bits are `Boolean`s; induction is the main proof tool | packed `UInt` words with explicit bit lengths; bits are machine bits |
| Step | pure function `(state, input, flags) → (output, state')` | procedure writing into a caller-provided output buffer and updating the state in place |
| History | what the definitions need: the last 15 change vectors and new-mask flags (enough for any R_t), exact `t` | 7 previous change vectors, 15 zero flags, 15 new-mask flags, saturating `t` |
| Control flow | recursion over lists | tail calls compiled to loops by GenC |
| Role | object of the functional proofs; oracle for random cross-validation | source of the generated C; object of the safety proofs; subject of the acceptance tests |

The proofs follow this split. Each property is proven once, on the functional specification. A refinement theorem then shows that the imperative implementation is behaviorally equivalent to it: a relation links every imperative state to the functional state it represents, and every entry point of the API produces the same bits as its functional counterpart and lands in a related state. Through this theorem every functional property transfers to the imperative implementation (_Lifted properties_ below). Only memory safety, frame conditions, and termination, are proven again directly on the imperative code.

What remains trusted is Stainless and the SMT solvers, the GenC translator, and the C compiler. For this reason the generated C is cross-validated against the Scala reference on the shared test vectors (proposal 2.3), and the D4 campaign additionally runs it under a memory-error detector (D1, R-DES-05).

### Formally (Symbolically) Verified properties

The following properties will be proven with Stainless to show for arbitrarily many inputs, without specifying concrete inputs. What we will prove are theorems that hold for every input vector, every state satisfying the invariant and every sequence of steps, not only for the test vectors, whereas the tested-only features below are validated on the vectors of D5. Each property has a section under _Properties_ below. Items marked _stretch_ are attempted after the committed ones and fall back to testing only if the proofs turn out too costly (proposal 2.9.1).

| Property | Statement |
|---|---|
| **Basic encoding functions** | COUNT, RLE and BE (blue book 5.2) are prefix-decodable: decoding the encoding followed by any suffix returns the original value and the untouched suffix. |
| **State invariant** | the encoder and decoder states stay well-formed over any sequence of steps, for every F, every robustness level R_t in 0..7 and every initial mask. |
| **Validity checks** | the decoder is a total function: every packet is either decoded or rejected as non-compliant, rejection leaves the decoder state unchanged, and the rejection cases are exactly the validity conditions (green book 3.3.6, corrected where needed). This list is the one R-SYS-05 and R-SYS-06 refer to. |
| **Round-trip (single step)** | decoding the output vector of a step from the synchronised decoder state yields the input vector and the next synchronised decoder state. As a corollary, every output vector produced by the encoder passes every validity check (completeness). |
| **Round-trip (multiple steps)** | by induction, any sequence of input vectors and user flags, including raw steps where the input vector is sent instead of the output vector (red book clause 6), is reconstructed exactly in the absence of losses of vectors. |
| **Refinement** | the imperative encoder and decoder implement the functional specification: a relation links each imperative state to the functional state it represents (both states project to R1), and every entry point of the C API (encoder init, initial mask, compress step, mask-update-only step for red book clause 6; decoder init, decode step, loss signal) produces the same bits as its functional counterpart and lands in a related state. Bit-exactness across platforms (R-PORT-01) follows. |
| **Lifted properties** | corollaries of Refinement, stated and proven for the imperative implementation so that D9 can map each requirement to a theorem about the delivered code: round-trip (single and multiple steps), validity-check totality and completeness, and the output size bound and robustness if proven. The multi-step case is one induction over call sequences, using that every call preserves the imperative state invariant. |
| **Imperative safety** | the imperative implementation has no out-of-bounds access, no integer overflow or wraparound, terminates, and uses no recursion and no heap allocation (R-DES-05, R-PERF-04, R-PERF-05); it uses no division at all, as R-PERF-03 requires, so in particular no division by zero. Frame conditions: input buffers are never written, the output never exceeds the caller-provided capacity (checked at run time against the capacity, with an error code on overflow, so this does not depend on the size bound), and a rejected packet leaves the decoder state unchanged (R-PERF-07). |
| **Output size bound (stretch)** | every output vector has at most 9.5·F + 44 bits (green book table 5-1); this sets the static buffer sizes of the C API. A somewhat larger bound of the same order may be proven instead if it is markedly easier; the C API then sizes its buffers from the bound actually proven. |
| **Robustness (stretch)** | the normative guarantee of the blue book (2.1): if the decoder was synchronised before a gap of at most V_t consecutive lost output vectors and F is known, decoding o_t yields M_t and I_t; and an output vector with f_t = r_t = 1 is decoded correctly from any decoder state. This is of great interest for the high-level understanding of the protocol implementation; attempted proofs may lead to new insights and corner cases that require further analysis and calibration of protocol claims. A first step is to prove the case when at most one packet is lost. |

### Tested-only features

The following are outside the verified core and are validated by the test campaign (D4, D5, D9) only.

| Feature | Description |
|---|---|
| **Packet framing** | the transport layer supplies one packet at a time and its length in octets (D2 F-04). The verified packet decoder consumes one output vector, checks that the remaining 0 to 7 bits are zero before committing the new state, and reports the number of bits consumed, excluding padding (green book 3.3.6 a to c). |
| **Loss and corruption detection** | sequence counting and error detection are provided by the layers below (D2 F-01); the verified decoder receives the number of lost packets as an input. |
| **Recovery** | partial resynchronisation and backward decoding (green book 3.3.4, 3.3.5) and the per-bit validity mask (R-SYS-07, R-SYS-08, R-SYS-11); validated by test. |
| **Parameter scheduling** | autonomous injection of p_t, f_t, r_t and R_t, and safe defaults after reset (R-SYS-10, R-OPS-01 to R-OPS-03); the verified encoder takes the flags as inputs at each step. |
| **Multiplexing** | the presentation layer of red book clause 6 adapted to space packets and APIDs (R-SYS-15), the stream manager and the per-stream state allocation (R-SYS-02). |
| **Monitoring and control** | interfaces, events and metrics (R-IF-01 to R-IF-03). |
| **Integration layer** | the C shim around the generated code, the Python interop and the coupling with the test harness SW1. |
| **Performance and footprint** | timing, CPU load, code size and state size on the LEON3 target (R-PERF-01, R-PERF-02, R-RES-01), by measurement and static analysis of the generated C. |
| **Code generation toolchain** | the Stainless C code generator and the C compiler are trusted; the generated C is cross-validated against the Scala reference on the shared test vectors (proposal 2.3). |
| **Compression performance** | compression ratio and parameter optimisation (D4, D9). |

## Functional Specification

### Parameters

The encoder state at step t is one immutable record, `EncoderState`. It groups two kinds of fields: the fixed configuration of the stream (F, M_0) and the derived state carried from one step to the next (t, I_(t-1), B_(t-1), M_(t-1), the change-vector history and the history of previous new-mask flags needed for c_t). The user-specified parameters of a step (R_t, p_t, f_t, r_t) are inputs of `Encoder.step`, not part of the record. Since R_t may change at every step, the state keeps the history needed by the largest robustness level: V_t = R_t + C_t is at most 15 (blue book 5.3.2.2, eq. 14), so the last min(t, 15) change vectors and new-mask flags are enough for any R_t in 0..7. Each step computes C_t and V_t from this history for the R_t it is given, and uses only the part of the history they require. The well-formedness of a state is `paramsInvariant`; it is the invariant of the `EncoderState` class (expressed with the `require`), so a state can only be built when it holds.

```scala
case class EncoderState(
    t: BigInt,
    f: BigInt,
    m0: List[Boolean],
    pts: List[Boolean],
    itMinusOne: List[Boolean],
    btMinusOne: List[Boolean],
    mtMinusOne: List[Boolean],
    dts: List[List[Boolean]]
) {
  require(paramsInvariant(t, f, m0, pts, itMinusOne, btMinusOne, mtMinusOne, dts))
  ...
}
```

Body of `paramsInvariant`:

```scala
(t >= 0)
&& (1 <= f && f <= RunLengthEncDec.MAX_F)
&& (m0.size == f)
&& (pts.size == min(t, 15)) // pts is the history of the previous new-mask flags p_{t-1}, p_{t-2}, ..., newest first (the current p_t is an input of the step): V_t <= 15, so the last min(t,15) are enough for eq. 20 for any R_t.
&& (itMinusOne.size == f)
&& (btMinusOne.size == f && (if t == 0 then btMinusOne == build0(f) else true))
&& (mtMinusOne.size == f && (if t == 0 then mtMinusOne == m0 else true))
&& (dts.forall(dv => dv.size == f) && dts.size == min(t, 15)) // last min(t,15) D_t's, newest first: enough history to compute both X_t (first R_t of them) and C_t (5.3.2.2, eq. 14) for any R_t
```

The decoder state, `DecoderState`, carries no user-specified parameter: the blue book guarantees that M_0, R_t, p_t, f_t and r_t are all recoverable from the output vectors (section 3.1 and the note of 3.3.2). Given F, the decoder only needs the last reconstructed vector and a mask synchronised with the encoder's (2.1 a and b); F is fixed when the state is created. `decoderView` projects an encoder state onto the fields the decoder can track, and `inSync` states that the decoder holds the encoder's view; the round-trip properties are stated with it.

```scala
case class DecoderState(t: BigInt, f: BigInt, itMinusOne: List[Boolean], mtMinusOne: List[Boolean]) {
  require(t >= 0 && 1 <= f && f <= RunLengthEncDec.MAX_F && itMinusOne.size == f && mtMinusOne.size == f)
}

def decoderView(params: EncoderState): DecoderState

def inSync(params: EncoderState, st: DecoderState): Boolean =
  params.t == st.t && params.f == st.f && (params.t == 0 || decoderView(params) == st)
```

### Encoder and Decoder

```scala
object Encoder {
  def step(
      params: EncoderState,
      it: List[Boolean],
      pt: Boolean,
      ft: Boolean,
      rt: Boolean,
      robustnessT: BigInt
  ): (List[Boolean], EncoderState)
}
```

Besides `params.f == it.size`, `Encoder.step` requires `0 <= robustnessT && robustnessT <= 7` and, as blue book 3.3.2 c) and d) demand, that `ft` and `rt` are both set while t <= R_t.

```scala
object Decoder {
  def step(
      st: DecoderState,
      ot: List[Boolean]
  ): (Option[List[Boolean]], DecoderState)

  def decodePrefix(
      st: DecoderState,
      bits: List[Boolean]
  ): Option[(List[Boolean], DecoderState, List[Boolean])]

  def decodePacket(
      st: DecoderState,
      packet: List[Boolean]
  ): Option[(List[Boolean], DecoderState, List[Boolean])]
}
```

`Decoder.step` receives exactly o_t. The two other functions are the ones a caller would use, since the size of o_t is not known before it is decoded:

- `decodePrefix` reads one output vector from the start of `bits` and returns I_t, the next state and an arbitrary suffix. On success, `bits.size - suffix.size` is strictly positive. A file reader can use this count to locate the next vector.
- `decodePacket` requires a whole number of bytes (`packet.size % 8 == 0`). It calls `decodePrefix` and accepts the result only if the suffix consists of 0 to 7 zero bits (green book 3.3.6 a to c). Invalid padding therefore rejects the packet before the state changes. The suffix size gives the padding length.

Both are proven equivalent to `Decoder.step`, in `Decoder.scala`, so the properties stated on `Decoder.step` hold for them:

- Postcondition of `decodePrefix`: when it returns `(it, st', suffix)`, `bits` is `decodedPrefix ++ suffix`, where `decodedPrefix = bits.take(bits.size - suffix.size)` is the list that it decoded.
- `theoremDecodePrefixEquivalent`: for every `ot`, `suffix`, `it` and `st'`, `decodePrefix(st, ot ++ suffix) == Some((it, st', suffix))` if and only if `Decoder.step(st, ot) == (Some(it), st')`.
- `theoremDecodePacketEquivalent`: the same for `decodePacket`, with a suffix that is a padding.
- `theoremDecodePacketTraceEquivalent`: `decodePacketTrace` on the padded packets returns what `decodeTrace` returns on the packets, when these all decode.

## Imperative Implementation

The mutable states and entry points are in `pocket.refinement2`. They use the layout and buffer operations in `PocketImperative.scala`. The low-level codecs live in `pocket.imperative`. Bit vectors and bit streams are `BitArray`s (`datastructure/arrays/BitArray.scala`): bits packed MSB first into unsigned 32-bit words (`UInt` from `stainless.math.Unsigned`, `uint32_t` in the generated C), with the list of booleans they stand for carried as ghost state. Every buffer is allocated by the caller and lives in the state struct or is passed to the call, and every step returns a bit count or a negative error code (R-PERF-04, R-PERF-07). Initialization, state updates, packet encoding and both decoding entry points are implemented. The C shim allocates the state buffers once per stream and checks the arguments of each call before passing them on, so the preconditions of the entry points hold on every call. GenC emits them as `assert`s, except the ones on ghost state (the validity of a `BitArray`, written with `StaticChecks.require`), which the shim establishes when it builds the bit arrays. The Eva driver also calls the exported `advanceEncoder` directly. The functional specification keeps its JVM tests.

### States

The encoder state follows green book table 5-1, except that 15 zero flags replace its counter of zero change vectors before D_(t-7) (see the _History_ row of the comparison table above). The decoder state follows green book 3.3.2, with F fixed at creation.

`R2EncoderState` and `R2DecoderState` each live in their own file. Each companion object defines a ghost function `r1View` that reads the mutable state as an R1 value. Both classes follow the structure of the specification's `EncoderState`. They use a separate invariant function and a ghost `lemmaInvariant` that restates it for the prover. The invariant functions check bit array validity, a ghost property, so the classes call them through `StaticChecks.require`.

```scala
case class R2EncoderState(
    f: Int,
    var t: Int,                        // saturating at Layout.TSaturation
    lastInput: BitArray,               // I_{t-1}
    mask: BitArray,                    // M_{t-1}
    build: BitArray,                   // B_{t-1}
    changeHistory: BitArray,           // D_{t-1} .. D_{t-7}: ring buffer of HistoryVectors slots of Layout.bitsPerSlot(f) bits, newest at historyHead
    var historyHead: Int,
    var changeHistoryZero: UShort,     // newest 15 isAllZero(D) flags, newest in bit 0
    var newMaskHistory: UShort,        // newest 15 p flags, newest in bit 0
    xt: BitArray,                      // scratch: D_t, then X_t and finally D_t at commit
    yt: BitArray                       // scratch: M_t and its differences for q_t
) {
  StaticChecks.require(R2EncoderState.invariant(f, t, lastInput, mask, build, changeHistory, historyHead, xt, yt))
  ...
}
```

Body of `R2EncoderState.invariant`:

```scala
1 <= f && f <= Layout.MaxF &&
0 <= t && t <= Layout.TSaturation &&
lastInput.valid && lastInput.size == f &&
mask.valid && mask.size == f &&
build.valid && build.size == f &&
changeHistory.valid && changeHistory.size == Layout.HistoryVectors * Layout.bitsPerSlot(f) &&
0 <= historyHead && historyHead < Layout.HistoryVectors &&
xt.valid && xt.size == f &&
yt.valid && yt.size == f
```

`Layout.bitsPerSlot(f)` is `32 * wordsPerVector(f)`. Each slot starts on a word boundary.

```scala
case class R2DecoderState(
    f: Int,
    var t: Int,                        // saturating at Layout.TSaturation
    lastInput: BitArray,               // I_{t-1}
    mask: BitArray,                    // M_{t-1}
    var unknownMasks: Int,             // L^M_t, saturating at Layout.LossSaturation
    var unknownInputs: Int,            // L^I_t, saturating at Layout.LossSaturation
    xt: BitArray,                      // scratch: X_t
    sentMask: BitArray                 // scratch: reconstructed M_t, kept apart until the checks pass (green book 3.3.3.2)
) {
  StaticChecks.require(R2DecoderState.invariant(f, t, lastInput, mask, unknownMasks, unknownInputs, xt, sentMask))
  ...
}
```

Body of `R2DecoderState.invariant`:

```scala
1 <= f && f <= Layout.MaxF &&
0 <= t && t <= Layout.TSaturation &&
lastInput.valid && lastInput.size == f &&
mask.valid && mask.size == f &&
0 <= unknownMasks && unknownMasks <= Layout.LossSaturation &&
0 <= unknownInputs && unknownInputs <= Layout.LossSaturation &&
xt.valid && xt.size == f &&
sentMask.valid && sentMask.size == f
```

#### Correspondence with the functional states

The proofs compare V0 and R2 states in R1. They apply `compact` to the V0 state and `r1View` to the mutable R2 state. The two results agree when the states represent the same stream. The R2 view omits scratch data, unused bits and inactive history slots. The [verification overview](verification_overview.md#mutable-state-in-the-second-refinement) gives the field correspondence.

The encoder reads Vₜ before advancing the ring. To obtain Cₜ, count the consecutive set bits in `changeHistoryZero` starting at bit Rₜ and stopping before bit `min(t, 15)`. The age of a flag is independent of the physical ring slot. This lets the encoder compute Vₜ = Rₜ + Cₜ even after discarding older change vectors.

The decoder also stores a saturating clock and two loss counters, which R1 does not model yet. Both packet readers follow the current specification, which does not yet include the validity checks that depend on the clock (green book 3.3.6). Loss handling and recovery are outside this state refinement, so `advanceDecoder` leaves the counters unchanged.

### Entry points

Each entry point below is one clause of the _Refinement_ property. R_t and the flags are passed per call, as in the functional `Encoder.step` and in the C API. The init functions start (or restart) a stream: `encoderInit(st, m0)` lands in a state related to the functional state at t = 0 with initial mask `m0`, and `decoderInit(st)` in one related to the decoder state at t = 0. Their names carry the encoder or decoder prefix because GenC drops the enclosing object from C names.

```scala
object R2Encoder {
  def encoderInit(st: R2EncoderState, initialMask: BitArray): Unit
  def encodeStep(
      st: R2EncoderState,
      input: BitArray,
      newMaskFlag: Boolean,
      sendMaskFlag: Boolean,
      uncompressedFlag: Boolean,
      robustnessT: Int,
      out: BitArray
  ): Int
  def advanceEncoder(
      st: R2EncoderState,
      input: BitArray,
      pt: Boolean,
      @ghost ft: Boolean, @ghost rt: Boolean, @ghost r: BigInt
  ): Unit
}
```

`advanceEncoder` with `pt = false` is the mask-update-only step of red book clause 6: when the caller sends I_t raw instead of o_t, the encoder still updates its mask, with p_t = 0. `encodeStep` uses the same function to commit its state. The decoder counterpart, which computes M_t from the raw I_t, is not implemented yet.

```scala
object R2Decoder {
  def decoderInit(st: R2DecoderState): Unit
  def decodeStep(st: R2DecoderState, packet: BitArray, out: BitArray): Int
  def decodePacket(st: R2DecoderState, packet: BitArray, out: BitArray): Int
}
```

Buffers carry their own size in bits. In `encodeStep`, `out.size` is the output capacity. In `decodeStep`, `packet.size` is the number of bits received.

`encodeStep` previews Mₜ and Dₜ in the two scratch buffers. It ORs the most recent `min(t, Rₜ)` changes into Dₜ to form Xₜ. The packet writer reads this vector backwards for run-length encoding. To write qₜ it temporarily replaces Mₜ with its differences and then restores it for uₜ. It writes the selected bits of yₜ and Iₜ directly into the output.

On success, `encodeStep` returns the exact bit length and commits the state with `advanceEncoder`. On `ErrCapacity`, the packet would exceed `out.size` and the logical encoder state is unchanged. The caller may retry with a larger buffer. Scratch and output bits are unspecified after failure.

`decodeStep` refines `Decoder.decodePrefix`. On success it returns the length of o_t in bits, so a file reader can advance to the next vector. The suffix is unrestricted.

`R2Decoder.decodePacket` refines `Decoder.decodePacket`. It receives a byte-aligned packet from the transport layer and checks that the suffix consists of 0 to 7 zero bits **before** updating the state. The return value excludes the padding. On `ErrMalformed`, both entry points leave the decoder view, clock and loss counters unchanged. Scratch and output bits may have changed.

## Properties

### Basic Encoding Functions

### State Invariant

### Validity Checks

### Round-Trip

### Round-Trip (multiple steps)

### Refinement

### Lifted Properties

### Imperative Safety

### Output Size Bound (stretch)

### Robustness (stretch)

