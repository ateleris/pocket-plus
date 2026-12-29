# pocket-plus

POCKET+ / CCSDS 124.0-B-1 lossless housekeeping-telemetry codec, formally specified in Scala for
[Stainless](https://epfl-lara.github.io/stainless/), transpiled to C (Stainless **GenC**), wrapped
in a small C ABI, and exercised from Python.

```
scala/src/main/scala/pocket/refinement2/   mutable codec state and GenC entry points
scala/src/main/scala/pocket/imperative/    low-level bit, COUNT and RLE readers and writers
native/                  C project: GenC output + hand-written shared-library shim (pp_* API)
tools/solvers/bin/       z3 and cvc5 for verification — downloaded by install_solvers.sh, git-ignored
python/                  Python project: ctypes interop + pytest round-trip suite
build/                   MSBuild glue (GenC + Verify) — no shell scripts
```

## Prerequisites

- **Dev container** (alternative to everything below): open the repo in VS Code and *Reopen in
  Container* — `../.devcontainer/` provides JDK 25, the Scala toolchain (Coursier: `scala`, `scalac`,
  `sbt`), clang, Rust, Python, uv, and Claude Code, and creates the Python venvs on first start.
- **sbt** and a **JDK** (17 or later) on `PATH`. Stainless needs no installation: the sbt project in
  `scala/` gets it from Maven Central (the Stainless library and the Stainless compiler plugin, with
  the native Z3 interface; version in `scala/build.sbt`), for both verification and GenC.
- **z3 and cvc5** (verification only): run `./install_solvers.sh [Z3_VERSION] [CVC5_VERSION]` once
  (e.g. `./install_solvers.sh 5.4.1 1.4.2`; each version defaults to `latest`, the highest release
  number). It downloads the binaries from their GitHub releases into `tools/solvers/bin/`, which
  `python/pocketplus/verify.py` puts first on the `PATH` (z3 and cvc5 already on the `PATH` work
  too). Linux, macOS, and Windows under Git Bash; needs `curl`, `unzip` and `python3`. Without these
  binaries, Stainless falls back to the Z3 bundled in its plugin (it warns `The 'z3' binary is not
  available`), which does not prove all the VCs: the gate then fails with a few `unknown` VCs.
- **Python 3** on `PATH` (the test dependencies live in a virtual environment, see below).
- **Windows only:** **Visual Studio** with the **"C++ Clang tools for Windows"** component (provides
  the `ClangCL` platform toolset — required because the GenC output uses C99 variable-length arrays
  that MSVC's `cl` rejects) and the **Python development** workload.
- **macOS/Linux only:** a C compiler (`cc`, e.g. Xcode command-line tools or gcc/clang).

## Build / test (Visual Studio)

Open `pocket-plus.slnx`. The first time, accept VS's prompt to create the virtual environment from
`python/requirements.txt` (or it is created automatically on first build).

**Build Solution** in **Debug** or **Release**:
  1. regenerates `native/generated/pocketplus.{c,h}` when the Scala inputs change. The
     `gencSources` list in `scala/build.sbt` includes the R2 entry points and their dependencies,
  2. compiles `pocketplus.dll` with ClangCL,
  3. runs the Python `pytest` interop suite, excluding the slow `verify` test (a failing test fails
     the build).

**Run the tests** from **Test Explorer** (Test → Test Explorer) — build once so `pocketplus.dll`
exists, then Run/Debug individual tests.

**Run formal verification** as the `verify`-marked test: in Test Explorer run
`test_stainless_all_vcs_valid` (under `python/tests/test_verify.py`), or from the CLI
`pytest -m verify`. It runs Stainless over all VCs (`sbt verify/clean verify/compile` in `scala/`)
and **fails if any VC is invalid or unknown** (a strict gate). It is excluded from ordinary builds
because it is slow; results are cached under `scala/.stainless-cache`, so re-runs only re-check
changed VCs. The solvers and their limits are set in `scala/stainless.conf`: z3 and cvc5 are bounded
by resource limits, which do not depend on the machine or its load, and a per-VC timeout remains for
Princess, which has none. Set `POCKETPLUS_VERIFY_PARALLEL` to change how many VCs are checked at once
(default 4; CI sets it in `.github/workflows/ci.yml`, see `verify.py`).

`scala/stainless.conf` also sets `sat-precond = all`: for every function, Stainless checks that some
values satisfy its preconditions, so that a contract that nothing can satisfy does not pass as
proved. Where the solvers do not find such values in reasonable time, typically for functions that
take bit arrays or a whole state, the function gives them itself with `requireWitness`, which
Stainless then only has to check.

## Build / test (command line, Windows)

From a *Developer Command Prompt for VS* (so `msbuild`/ClangCL are on `PATH`):

```
msbuild pocket-plus.slnx /t:Build /p:Configuration=Debug   # GenC → DLL → pytest (no verify)
bash install_solvers.sh                                     # once (Git Bash), z3 + cvc5 for verify
cd python && env\Scripts\python -m pytest tests -m verify  # Stainless verification gate
```

Outside a Developer prompt (e.g. on CI), use the PowerShell scripts instead — `build.ps1` locates
MSBuild via `vswhere` and builds only the native project (no VS Python workload needed):

```
powershell -File native\build.ps1          # GenC → native\x64\Release\pocketplus.dll
python -m venv python\env && python\env\Scripts\pip install -r python\requirements.txt
cd python && env\Scripts\python -m pytest -m "not verify"
```

## Build / test (macOS / Linux)

```
./native/build.sh               # GenC (incremental) → native/build/libpocketplus.{dylib,so}
python3 -m venv python/env && python/env/bin/pip install -r python/requirements.txt   # once
./install_solvers.sh            # once, z3 + cvc5 for the verification gate (latest versions)
cd python
env/bin/python -m pytest -m "not verify"   # interop suite
env/bin/python -m pytest -m verify         # Stainless verification gate (slow)
```

## Notes

- `pp_compress` writes one packet and returns its length in bits. After `PP_ERR_CAPACITY`,
  the caller can retry the same packet with a larger buffer.
- For a byte-delimited packet use `pp_decompress_packet` (Python `Decompressor.decompress_packet`).
  It checks that at most seven bits remain and that they are all zero. For a stream use
  `pp_decompress` (Python `Decompressor.decompress`). It accepts any suffix. Both return the
  number of bits consumed, excluding padding.
- **Lost packets** (green book 3.3.4). Call `pp_packet_lost` (Python `Decompressor.packet_lost`) once
  for each packet that does not arrive. After at most V_t >= R_t losses in a row, the packet of step t
  decodes as if nothing was lost. After more, or at the start, the decoder rejects each packet whose
  vector is not guaranteed, with `PP_ERR_NOT_GUARANTEED` or, if it does not even parse with the old
  mask, `PP_ERR_MALFORMED`. A rejected packet counts as missed without another call. A packet that
  carries the full mask and the raw input (f_t = r_t = 1) synchronises the decoder again. The caller
  has to detect the losses: without the calls, the decoder can return a wrong vector.
- The codec API the DLL exports (`pp_compressor_create`, `pp_compress`, `pp_decompressor_create`,
  `pp_decompress`, …) is hand-written in `native/src/pp_shim.c` around the entry points in
  `pocket.refinement2`. It allocates the state buffers once per stream, checks every argument
  before calling the generated code, and takes vectors packed MSB first into bytes. The GenC output
  in `native/generated/` is never hand-edited. It is committed, so that each commit shows how the C
  changes: build before committing a change to the Scala, and commit the regenerated files with it.
- The C is built as **C99** (`-std=c99 -pedantic` / `/clang:-std=c99`) with warnings as errors:
  `-Wall -Wextra -Wshadow -Wstrict-prototypes -Wmissing-prototypes -Wpointer-arith -Wconversion
  -Werror`, plus `-Wmissing-variable-declarations` where the compiler has it (clang, and gcc from
  version 14; `build.sh` probes for it). The flag set is defined twice — `std`/`warn` in
  `native/build.sh` and `PPClangOptions` in `native/pocketplus.vcxproj` — and the two must be kept
  in sync. C99 rather than C11 because the GenC output relies on variable-length arrays, which C11
  demotes to optional. Only `-Wparentheses` is waived for the machine-written
  `native/generated/pocketplus.c`. Every platform builds with the gate on, and CI adds a second
  Linux pass with `CC=clang` — gcc and clang warn about disjoint things.
- **MISRA C:2023.** The `Coding standards` workflow (`.github/workflows/coding-standards.yml`) runs
  the MISRA C:2023 queries of
  [CodeQL Coding Standards](https://github.com/github/codeql-coding-standards) on
  `native/generated/pocketplus.c` whenever the generated C changes. It lists the violations per
  guideline in the job summary and in code scanning, and fails only on a violation of a mandatory
  guideline: the GenC output does violate required and advisory ones (it has functions with several
  `return`, for one).
- **Speed on a LEON3.** `native/leon3/run.py` runs the generated C on a simulated LEON3, a 32-bit SPARC V8
  processor for space, and gives the cycles that a packet takes. The simulator is
  [SIS](https://gitlab.rtems.org/rtems/tools/rtems-sis) of RTEMS (GPL-3.0), which
  `native/leon3/install-sis.sh` builds; the compiler is the package `gcc-sparc64-linux-gnu` of Debian and
  Ubuntu. The `LEON3` workflow (`.github/workflows/leon3.yml`) fails when a packet takes 5% more cycles than in
  `native/leon3/baseline.json`, and when the packets are not the ones of the host, which has the other byte
  order. After a change of speed that is wanted, run `run.py --update` and commit the new baseline. With
  `--reference`, it also times the [reference C](https://github.com/tanagraspace/ccsds124) on the same input
  vectors, to compare. The cycles are estimates for a few inputs, not a bound of the worst case.
- **32-bit builds.** The flight target is 32-bit; `build.sh` honours `CC`, so
  `CC="cc -m32" ./native/build.sh` produces an i386 library (the dev container ships
  `gcc-multilib`/`libc6-dev-i386` on x86 hosts for this; CI does the same). It is a *compile* gate
  only: a 32-bit `.so` cannot be loaded by the 64-bit CPython the `pytest` suite runs under, and
  Ubuntu no longer packages an i386 CPython, so running the suite against a 32-bit build needs an
  i386 container. The codec itself is word-size agnostic — every value in the generated code and
  the shim is `int32_t`/`uint16_t`/`uint8_t`/`bool`, and the ctypes binding passes only opaque
  handles, byte buffers and `int32_t`/`bool` scalars, never a struct layout.
- The verification gate is **green**: every VC is proved. CI runs it on Linux and fails if a VC is
  invalid or not proved, so a change to the Scala has to keep its proofs working.
- To regenerate or verify outside VS, run the sbt commands that `build/Stainless.targets` and
  `python/pocketplus/verify.py` use, from `scala/`: `sbt genc` (writes `native/generated/`) and
  `sbt verify/clean verify/compile` (or `python -m pocketplus.verify`).
