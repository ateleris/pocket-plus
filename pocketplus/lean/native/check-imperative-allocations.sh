#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
if [[ "$(uname -s)" != Linux ]]; then
  echo "The native allocation probe requires Linux linker wrapping." >&2
  exit 1
fi

lake build PocketPlus:static
lean_prefix=$(lean --print-prefix)
probe_dir=$(mktemp -d)
trap 'rm -rf "$probe_dir"' EXIT

"${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror -isystem "$lean_prefix/include" \
  -c native/check_imperative_allocations.c -o "$probe_dir/probe.o"
"$lean_prefix/bin/leanc" -o "$probe_dir/probe" "$probe_dir/probe.o" \
  .lake/build/lib/libpocketplus_PocketPlus.a \
  -Wl,--wrap=lean_alloc_object,--wrap=mi_malloc,--wrap=malloc,--wrap=calloc,--wrap=realloc,--wrap=aligned_alloc
LEAN_ABORT_ON_NONLINEAR=1 "$probe_dir/probe"
