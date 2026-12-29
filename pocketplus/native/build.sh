#!/usr/bin/env bash
# Build the POCKET+ shared library on macOS/Linux (the Unix equivalent of pocketplus.vcxproj):
# regenerate pocketplus.c from the Scala codec and the data structures it is built on, via
# Stainless GenC when needed, then compile the generated codec + pp_shim into
# native/build/libpocketplus.{dylib,so}.
set -euo pipefail

export LC_ALL=C.UTF-8
export LANG=C.UTF-8

here="$(cd "$(dirname "$0")" && pwd)"
repo="$(dirname "$here")"

command -v sbt >/dev/null || { echo "sbt not found on PATH; GenC runs through the sbt project in scala/." >&2; exit 1; }

scala_dir="$repo/scala/src/main/scala/pocket"
# What GenC compiles (gencSources in scala/build.sbt), to know when pocketplus.c is stale. Keep this
# list in sync with build.sbt, build/Stainless.props and build/Stainless.targets.
scala_srcs=(
  "$scala_dir/PocketImperative.scala"
  "$scala_dir/imperative/RunLengthEncDecMut.scala"
  "$scala_dir/imperative/CountReader.scala"
  "$scala_dir/imperative/RunLengthReader.scala"
  "$scala_dir/refinement2/ChangeHistory.scala"
  "$scala_dir/refinement2/EncoderVectors.scala"
  "$scala_dir/refinement2/Extraction.scala"
  "$scala_dir/refinement2/Insertion.scala"
  "$scala_dir/refinement2/DecoderVectors.scala"
  "$scala_dir/refinement2/PacketHeader.scala"
  "$scala_dir/refinement2/PacketWriter.scala"
  "$scala_dir/refinement2/PacketReader.scala"
  "$scala_dir/refinement2/FlagHistory.scala"
  "$scala_dir/refinement2/Clock.scala"
  "$scala_dir/refinement2/R2EncoderState.scala"
  "$scala_dir/refinement2/R2DecoderState.scala"
  "$scala_dir/refinement2/R2Encoder.scala"
  "$scala_dir/refinement2/R2DecoderProof.scala"
  "$scala_dir/refinement2/R2Decoder.scala"
  "$scala_dir/refinement1/R1EncoderState.scala"
  "$scala_dir/refinement1/R1Encoder.scala"
  "$scala_dir/refinement1/R1EncoderProof.scala"
  "$scala_dir/refinement1/R1DecoderState.scala"
  "$scala_dir/refinement1/R1Decoder.scala"
  "$scala_dir/datastructure/arrays/BitArray.scala"
  "$scala_dir/datastructure/Utils.scala"
  "$scala_dir/specification/RunLengthEncDec.scala"
  "$scala_dir/specification/EncoderState.scala"
  "$scala_dir/specification/DecoderState.scala"
  "$scala_dir/specification/EncDecUtils.scala"
  "$scala_dir/specification/BitVectors.scala"
  "$scala_dir/specification/ListUtils.scala"
  "$scala_dir/specification/Encoder.scala"
  "$scala_dir/specification/Decoder.scala"
  "$scala_dir/specification/RoundTripProof.scala"
  "$scala_dir/PocketExecSpecLemmas.scala"
  "$scala_dir/ListLemmas.scala"
)
genc_c="$here/generated/pocketplus.c"

stale=0
[ -f "$genc_c" ] || stale=1
for src in "${scala_srcs[@]}"; do
  if [ "$src" -nt "$genc_c" ]; then stale=1; fi
done
if [ "$stale" = 1 ]; then
  echo "[GenC] Scala codec -> pocketplus.c"
  # The genc task of scala/build.sbt runs Stainless from its Maven Central JAR, and writes
  # native/generated/pocketplus.{c,h}
  (cd "$repo/scala" && sbt --batch genc)
  [ -f "$genc_c" ] || { echo "GenC did not produce $genc_c" >&2; exit 1; }
fi

# The GenC output exports generic symbol names (compress, decompress, main). On
# Linux (flat ELF namespace) a host process that already has libz in its global
# scope — e.g. Ubuntu's python3, which links libz.so.1 — interposes zlib's
# compress() over ours inside the shim's internal calls, returning Z_BUF_ERROR
# (-5) or crashing. -Bsymbolic-functions binds the library's internal calls to
# its own definitions. macOS needs nothing: two-level namespaces bind per-library.
case "$(uname -s)" in
  Darwin) lib="libpocketplus.dylib"; ldflags="" ;;
  *)      lib="libpocketplus.so";    ldflags="-Wl,-Bsymbolic-functions" ;;
esac

# Lint flags. The codec is built as C99 (the standard the GenC output targets: it relies on
# variable-length arrays, which are optional in C11 and rejected by MSVC's cl) and warnings are
# errors so CI catches regressions. Keep this set in sync with native/pocketplus.vcxproj.
# -Wundef is deliberately absent: the generated header tests `#elif __GNUC__>=3`, undefined on MSVC.
std="-std=c99 -pedantic"
warn="-Wall -Wextra -Wshadow -Wstrict-prototypes -Wmissing-prototypes -Wpointer-arith -Wconversion -Werror"
cc="${CC:-cc}"

# -Wmissing-variable-declarations is to globals what -Wmissing-prototypes is to functions: each must
# be `static` or declared in a header. It holds since Stainless 0.10.5, where GenC emits the Scala
# constants as `static const` instead of exported globals. clang has the flag, gcc only from version
# 14, and gcc rejects a -W option it does not know, so it is added when the compiler accepts it.
if $cc -Wmissing-variable-declarations -fsyntax-only -x c /dev/null >/dev/null 2>&1; then
  warn="$warn -Wmissing-variable-declarations"
else
  echo "[cc] $cc has no -Wmissing-variable-declarations, building without it"
fi

# native/generated/ is machine-written and never hand-edited, so warnings we cannot fix at the
# Scala source are waived for that file only; the hand-written shim is compiled fully strict.
#   -Wparentheses:      GenC drops the parentheses the Scala already has around `a || (b && c)`
genc_waive="-Wno-parentheses"

mkdir -p "$here/build"
obj="$here/build"
echo "[cc] pocketplus.c"
$cc $std $warn $genc_waive -O2 -fPIC -I"$here/generated" -c "$here/generated/pocketplus.c" -o "$obj/pocketplus.o"
echo "[cc] pp_shim.c"
$cc $std $warn -O2 -fPIC -I"$here/generated" -c "$here/src/pp_shim.c" -o "$obj/pp_shim.o"
echo "[ld] $lib"
$cc -shared $ldflags "$obj/pocketplus.o" "$obj/pp_shim.o" -o "$here/build/$lib"
echo "Built $here/build/$lib"
