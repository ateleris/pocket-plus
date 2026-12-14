#!/usr/bin/env bash
# Runs Eva, the abstract interpreter of Frama-C, on the C that GenC generates, to look for undefined
# behaviors: accesses out of bounds, invalid pointers, reads of uninitialized memory, signed
# overflows, invalid shifts and divisions by zero. It also checks the `assert`s of the generated C,
# which are the executable preconditions of the Scala.
#
# Eva needs an entry point: eva_driver.c calls every exported function from any state that satisfies
# its Scala precondition, for one size of vectors, so there is one analysis per size.
#
# This script runs the analyses and keeps their logs; eva_report.py reads the logs, writes the report
# and decides whether the analyses pass. This script calls it when there is a python3, and then
# exits with its status.
#
# Usage: run-eva.sh
#   PP_EVA_SIZES       sizes of vectors to analyze, in bits (default below)
#   PP_EVA_PRECISION   -eva-precision, 0 to 11 (default 3): higher is slower, with fewer false alarms
#   PP_EVA_OUT         output directory (default native/build/eva), which receives for each size the
#                      log (f<size>.log), the exit status of Frama-C (f<size>.status) and the saved
#                      analysis (f<size>.sav), to open with `ivette -load f<size>.sav`; and the
#                      report (report.md)
#   PP_EVA_REPORT      0 to only run the analyses: CI does, as the Docker image of Frama-C is not
#                      known to have a python3, and runs eva_report.py in the next step
#
# Needs frama-c on the PATH; CI uses the framac/frama-c Docker image (.github/workflows/frama-c.yml).
set -uo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
native="$(dirname "$here")"
out="${PP_EVA_OUT:-$native/build/eva}"
precision="${PP_EVA_PRECISION:-3}"
# Around the size of a word of BitArray (32 bits), and the smallest and largest sizes.
read -r -a sizes <<< "${PP_EVA_SIZES:-1 31 32 33 64 65535}"

command -v frama-c >/dev/null || { echo "frama-c not found on PATH" >&2; exit 1; }
mkdir -p "$out" || exit 1
rm -f "$out"/f*.log "$out"/f*.status "$out"/f*.sav "$out/report.md"
frama-c -version | tee "$out/version.txt"

failed=0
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
    -save "$out/f$f.sav" > "$log" 2>&1
  status=$?
  echo "$status" > "$out/f$f.status"
  cat "$log"
  echo "::endgroup::"
  if [ "$status" -ne 0 ]; then
    echo "Frama-C exited with status $status for vectors of $f bits" >&2
    failed=1
  fi
done

if [ "${PP_EVA_REPORT:-1}" != 0 ] && command -v python3 >/dev/null; then
  python3 "$here/eva_report.py" "$out" "$out/report.md"
  status=$?
  echo "Report: $out/report.md"
  exit "$status"
fi
echo "Logs and saved analyses in $out; run eva_report.py on it for the report and the verdict."
exit "$failed"
