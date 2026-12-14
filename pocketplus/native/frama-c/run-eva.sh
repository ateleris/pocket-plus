#!/usr/bin/env bash
# Runs Eva, the abstract interpreter of Frama-C, on the C that GenC generates, to look for undefined
# behaviors: accesses out of bounds, invalid pointers, reads of uninitialized memory, signed
# overflows, invalid shifts and divisions by zero. It also checks the `assert`s of the generated C,
# which are the executable preconditions of the Scala.
#
# Eva needs an entry point: eva_driver.c calls every exported function from any state that satisfies
# its Scala precondition, for one size of vectors, so there is one analysis per size.
#
# Usage: run-eva.sh [--strict]
#   --strict           fail when an analysis raises an alarm (without it, only when Frama-C fails)
#   PP_EVA_SIZES       sizes of vectors to analyze, in bits (default below)
#   PP_EVA_PRECISION   -eva-precision, 0 to 11 (default 3): higher is slower, with fewer false alarms
#   PP_EVA_OUT         output directory (default native/build/eva), which receives for each size the
#                      log (f<size>.log) and the saved analysis (f<size>.sav), to open with
#                      `frama-c -load f<size>.sav -gui` or `ivette -load f<size>.sav`
#
# Needs frama-c on the PATH; CI uses the framac/frama-c Docker image (.github/workflows/frama-c.yml).
set -euo pipefail

strict=0
[ "${1:-}" = "--strict" ] && strict=1

here="$(cd "$(dirname "$0")" && pwd)"
native="$(dirname "$here")"
out="${PP_EVA_OUT:-$native/build/eva}"
precision="${PP_EVA_PRECISION:-3}"
# Around the size of a word of BitArray (32 bits), and the smallest and largest sizes.
read -r -a sizes <<< "${PP_EVA_SIZES:-1 31 32 33 64 65535}"

command -v frama-c >/dev/null || { echo "frama-c not found on PATH" >&2; exit 1; }
mkdir -p "$out"
frama-c -version

alarms_total=0
for f in "${sizes[@]}"; do
  log="$out/f$f.log"
  echo "::group::Eva, vectors of $f bits"
  # x86_64: the sizes of the C types of the platforms that the library is built for. The generated C
  # only uses the fixed-width types, so this mostly fixes the integer promotions (int is 32 bits).
  frama-c -machdep x86_64 \
    -cpp-extra-args="-I$native/generated -DPP_EVA_F=$f" \
    "$native/generated/pocketplus.c" "$here/eva_driver.c" \
    -main eva_main \
    -eva -eva-precision "$precision" \
    -save "$out/f$f.sav" 2>&1 | tee "$log"
  echo "::endgroup::"
  # Eva reports each alarm as a warning of the category eva:alarm. A failed `assert` of the C is one
  # of them, on the precondition of __FC_assert.
  alarms="$(grep -c '^\[eva:alarm\]' "$log" || true)"
  alarms_total=$((alarms_total + alarms))
  echo "f = $f: $alarms alarm(s)"
done

echo "Total: $alarms_total alarm(s); logs and saved analyses in $out"
if [ "$strict" = 1 ] && [ "$alarms_total" -gt 0 ]; then
  exit 1
fi
