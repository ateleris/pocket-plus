# Lean borrowing and the native allocation probe

## Borrowing in Lean

Lean uses reference counting. When an array has a single owner, the runtime can
reuse its storage for an update. If a caller keeps the old array alive, an update
must preserve that old value and can trigger copy-on-write. The same pure Lean
expression can therefore reuse storage or allocate a copy, depending on how its
arguments are used. [Lean reference counting](https://lean-lang.org/doc/reference/latest/Run-Time-Code/Reference-Counting/)

A parameter written as `(bytes : @& ByteArray)` asks the compiler to pass a
borrowed reference. The caller keeps the object alive during the call. A reader
can use that reference without an ownership transfer or a reference-count
increment and decrement for the call. If the callee needs an owned reference,
for example to pass the value to an array setter, the compiler can insert an
increment. The annotation leaves the function's Lean type and logical behavior
unchanged. [Compiler borrow inference](https://lean-lang.org/doc/api/Lean/Compiler/LCNF/InferBorrow.html)

In ordinary Lean definitions and local functions, `@&` overrides the usual
performance heuristics in borrow inference. The compiler can still choose an
owned parameter when required, for example to preserve a tail call. Lean 4.30
introduced support for honoring user annotations in these definitions. To see
the compiler's reasoning for a definition, put
`set_option trace.Compiler.inferBorrow true in` immediately before it.
[Lean 4.30 release notes, “User Borrow Annotations”](https://lean-lang.org/doc/reference/latest/releases/v4.30.0/) ·
[Implementation PR #12830](https://github.com/leanprover/lean4/pull/12830)

At an `@[extern]` declaration, `@&` specifies the reference-counting contract
the foreign implementation must follow. The FFI chapter still describes the
scope of the annotation as limited to `@[extern]`. The 4.30 release notes cover
its behavior in Lean definitions. Lean objects passed or returned across the
`@[export]` boundary use owned references. Sections 5.2 and 5.3 of *Counting
Immutable Beans* give the background on borrow inference and reference-count
operations. [FFI borrowing](https://lean-lang.org/doc/reference/latest/Run-Time-Code/Foreign-Function-Interface/#ffi-borrowing) ·
[Counting Immutable Beans](https://pp.ipd.kit.edu/uploads/publikationen/ullrich19counting.pdf#page=6)

In POCKET+, `getByte`, `getWord`, and `getBit` borrow the fixed-size workspace.
Writes consume the workspace and return it. The caller threads the returned
value into the next write and keeps only one live reference. The IO
constructors create fresh workspaces even at a fixed width, where a closed
pure expression could otherwise be cached and shared. The constructor marks
the array with `ByteArray.markLinear`. With `LEAN_ABORT_ON_NONLINEAR=1`, the
runtime aborts if a write would copy a marked array because it is shared.
[Workspace implementation](PocketPlus/Imperative/Workspace.lean) ·
[Codec API](PocketPlus/Imperative.lean)

## How the C probe links to Lean

Run the probe on Linux from the Lean project directory.

```sh
./native/check-imperative-allocations.sh
```

1. The script runs `lake build PocketPlus:static`. Lake compiles the Lean
   modules to native object files through its C backend and packages them into
   `.lake/build/lib/libpocketplus_PocketPlus.a`.
2. The host C compiler (`${CC:-cc}`) compiles the probe using `lean/lean.h` from
   the toolchain selected by `lean --print-prefix`. The same toolchain's
   `leanc` links the probe object, the Lake archive, and the Lean runtime into
   a temporary executable. The script passes the allocator wrapping flags at
   this link step and enables `LEAN_ABORT_ON_NONLINEAR` when running the result.
3. The C probe calls the generated module initializer
   `initialize_pocketplus_PocketPlus_Imperative(1)` before using any entry
   points. The Lean `@[export pocket_lean_…]` declarations supply the symbols
   for the constructors, resets, encoder, and decoder. At this boundary a
   `ByteArray` is a `lean_object *`, `USize` is a C `size_t`, and `Bool` is a
   `uint8_t`. Each reset or step takes ownership of the incoming workspace
   pointer and returns an owned pointer. The C caller assigns that return
   value back to its workspace variable.

[Build and link script](native/check-imperative-allocations.sh) ·
[C probe](native/check_imperative_allocations.c) ·
[Lean exports](PocketPlus/Imperative.lean)

## What the linked probe measures

Immediately before each measured call, `begin` checks `lean_is_exclusive` and
records three counters, the workspace and backing-storage addresses, and the
array's byte length. It saves the addresses as integers, which leaves the
reference count alone. After the call, `end` requires the three counters,
addresses, and length to match the snapshot. It also checks that the returned
workspace is still exclusive.

| Counter | How it detects allocations |
| --- | --- |
| Lean small objects | `lean_io_get_num_heartbeats()` reads the current thread's raw heartbeat count. Lean increments it on the small-object allocation path, which can serve requests from its allocator without an intercepted heap call. The probe verifies the counter fits in a tagged immediate `Nat` so reading it can avoid allocating a box. |
| Lean object allocator | The linker redirects references to `lean_alloc_object` to `__wrap_lean_alloc_object`. The wrapper increments a counter and calls `__real_lean_alloc_object`. This covers the allocator used by objects such as byte arrays. |
| Native heap requests | The same wrapping mechanism counts calls to `malloc`, `calloc`, `realloc`, and `aligned_alloc`, plus `mi_malloc` when Lean is built with mimalloc. |

An allocation can reach both the Lean object allocator and a native heap
allocator. The probe checks that every counter has a zero delta and treats the
counters as separate signals. The address checks catch a workspace
replacement, while the counters can also catch a temporary allocation even
if the returned workspace keeps the same address.

Before testing the codec, `check_instrumentation` verifies that sampling twice
leaves the counters stable. It then deliberately allocates a small Lean
constructor and a scalar array with 4,096 bytes of payload. The probe fails
unless the constructor increases the heartbeat count and the scalar array
increases both the object and heap counters.

The measured intervals cover encoder and decoder resets, 24 successful
encode/decode pairs at each of `F = 1, 9, 720, 65535`, and one expected
capacity failure and one expected truncation failure per width. The C harness
also checks lengths, time indices, and round-trip outputs. Module and
workspace initialization, input staging, packet copies between workspaces,
and cleanup are outside the intervals. These checks provide runtime evidence
for the compiled Linux paths exercised by the probe. Linker wrapping covers
references rewritten at link time, so the probe has narrower scope than a
process-wide heap tracer or a proof for every possible call.
