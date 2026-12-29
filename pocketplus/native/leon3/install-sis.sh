#!/usr/bin/env bash
# Builds SIS, the instruction simulator of RTEMS for SPARC and RISC-V (GPL-3.0-or-later), into
# native/build/sis or the directory given. run.py runs the LEON3 programs on it.
#
# Needs git, python3 and a C compiler.
set -euo pipefail

SIS_REPO=https://gitlab.rtems.org/rtems/tools/rtems-sis.git
# After release 2.30, the last one, from 2022. The cycle counts depend on it: after a change, run
# `run.py --update`.
SIS_COMMIT=b1b4811255c1dac3d0c0cd538fb3d09acb2abf15

here="$(cd "$(dirname "$0")" && pwd)"
dest="${1:-$(dirname "$here")/build/sis}"

if [ "$(cat "$dest/commit" 2>/dev/null)" = "$SIS_COMMIT" ]; then
  echo "SIS is already in $dest"
  exit 0
fi

src="$(mktemp -d)"
trap 'rm -rf "$src"' EXIT
git -C "$src" init -q
git -C "$src" fetch -q --depth 1 "$SIS_REPO" "$SIS_COMMIT"
git -C "$src" checkout -q FETCH_HEAD
# The L1 cache is off by default. It only changes the timing.
(cd "$src" && ./waf configure --enable-l1cache --without-readline && ./waf build) >"$src/build.log" 2>&1 ||
  { cat "$src/build.log" >&2; exit 1; }
mkdir -p "$dest"
cp "$src/build/sis" "$dest/sis"
echo "$SIS_COMMIT" > "$dest/commit"
echo "Built $dest/sis"
