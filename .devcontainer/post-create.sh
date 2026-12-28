#!/usr/bin/env bash
# Dev-container bootstrap: the one-time steps from README "Build / test
# (macOS / Linux)" — create the Python venvs. (Stainless comes from Maven Central, through sbt.)
set -euo pipefail
cd "$(dirname "$0")/../pocketplus"

# The volumes of gh's login and the shell history, should they come up root-owned.
sudo chown "$(id -u):$(id -g)" ~/.config/gh ~/.shell-history

# Python venv + test dependencies (python/env is git-ignored).
if [ ! -d python/env ]; then
    python3 -m venv python/env
fi
python/env/bin/pip install --quiet -r python/requirements.txt

# The one of pocketbench (pocketbench/.venv is git-ignored).
(cd ../pocketbench && uv sync --locked --quiet)

echo
echo "Dev container ready. Typical workflow:"
echo "  cd pocketplus"
echo "  ./native/build.sh                           # GenC -> native/build/libpocketplus.so"
echo "  cd python"
echo "  env/bin/python -m pytest -m 'not verify'     # interop suite"
echo "  env/bin/python -m pytest -m verify           # Stainless verification gate (slow)"
echo "  cd ../../pocketbench"
echo "  uv run python -m pytest                      # benchmark and conformance harness"
