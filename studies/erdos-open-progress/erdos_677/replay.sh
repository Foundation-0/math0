#!/usr/bin/env bash
# Verify the quadratic-form certificates, regenerating them first if absent
# (about 175 MB, pinned by forms/OMITTED.sha256).
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
bin=$(mktemp -d "$PWD/.replay.XXXXXXXX")
trap 'rm -rf "$bin"' EXIT
compile() {
  g++ -O3 -std=c++20 -Wall -Wextra "$1" -lgmpxx -lgmp -o "$bin/$2"
}
# The Lean transcript was never committed (no Lean toolchain was available to regenerate it),
# so compare only when a baseline exists; otherwise show the fresh output.
lean_compare() {
  if [ -e "$1" ]; then diff -u "$1" -
  else echo "NOTE: no committed Lean transcript $1; fresh output follows and is not compared" >&2; cat
  fi
}
if ! ls forms/cert/*.hex >/dev/null 2>&1; then bash forms/generate.sh; fi
(cd forms && sha256sum --check --quiet OMITTED.sha256)
compile forms/check.cpp check
compile forms/base.cpp base
compile local/runge.cpp runge
compile runs/chains.cpp chains
python -B -I controls/compare.py | diff -u controls/controls.log -
bash lean/run.sh | lean_compare lean/result.log
(
  cd forms
  "$bin/check" | diff -u check.log -
  python -B -I mutate.py "$bin/check" | diff -u mutations.log -
  "$bin/base" | diff -u base.log -
  "$bin/base" divides | diff -u divides.log -
)
"$bin/runge" 8 22 64 | diff -u local/base.csv -
"$bin/chains" | diff -u runs/chains.log -
echo 'PASS controls, all form certificates, base ranges, divisor chains'
if [ "${1:-}" = full ]; then
  "$bin/runge" 8 150 | diff -u local/runge.csv -
  bash crt/reproduce.sh
  echo 'PASS rational powers and segmented sieve'
fi
