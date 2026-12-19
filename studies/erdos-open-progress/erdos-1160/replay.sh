#!/usr/bin/env bash
# Replay every exact check in three interpreter modes and compare outputs byte
# for byte. Options: --catalogue also fetches the two public group-count tables
# and replays the k <= 12 certificate; --lean also checks the Lean modules.
set -euo pipefail
cd -- "$(dirname -- "$0")"
catalogue=0
lean=0
for arg in "$@"; do
  case $arg in
    --catalogue) catalogue=1 ;;
    --lean) lean=1 ;;
    *) echo "usage: $0 [--catalogue] [--lean]" >&2; exit 2 ;;
  esac
done
work=$(mktemp -d "${TMPDIR:-/tmp}/replay1160.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
flags() {
  case $1 in
    base) ;;
    optimized) echo -O ;;
    warnings) echo -W error ;;
  esac
}

sweep() {
  local mode=$1 task engine
  for task in early small growth wide; do
    for engine in a b; do
      # shellcheck disable=SC2046
      timeout -k 5 900 python3 -I -B $(flags "$mode") "${task}_$engine.py" >"$work/$mode.$task.$engine"
      cmp "$work/$mode.$task.$engine" "$task.txt"
      echo "PASS $mode $task $engine"
    done
  done >"$work/$mode.sweep"
}
sweep base & p1=$!
sweep optimized & p2=$!
sweep warnings & p3=$!
wait "$p1"; wait "$p2"; wait "$p3"
cat "$work/base.sweep" "$work/optimized.sweep" "$work/warnings.sweep"
sha256sum early.txt small.txt growth.txt wide.txt

for mode in base optimized warnings; do
  for check in controls early_lean bridge_inputs; do
    # shellcheck disable=SC2046
    timeout -k 5 300 python3 -I -B $(flags "$mode") "$check.py" >"$work/$mode.$check"
  done
  # shellcheck disable=SC2046
  (cd catalogue && for engine in a b; do timeout -k 5 120 python3 -I -B $(flags "$mode") "odd_$engine.py"; done) >"$work/$mode.odd"
done
for check in controls early_lean bridge_inputs; do
  cmp "$work/base.$check" "$work/optimized.$check"
  cmp "$work/base.$check" "$work/warnings.$check"
done
cat "$work/base.controls" "$work/base.early_lean" "$work/base.bridge_inputs"
for mode in base optimized warnings; do
  cmp "$work/$mode.odd" <(cat catalogue/odd-bands.json catalogue/odd-bands.json)
done
echo "catalogue odd bands: both engines match odd-bands.json in 3 modes"

if [ "$catalogue" = 1 ]; then
  bash catalogue/fetch.sh
  for mode in base optimized warnings; do
    for engine in a b; do
      # shellcheck disable=SC2046
      (cd catalogue && timeout -k 5 300 python3 -I -B $(flags "$mode") "oracle_$engine.py") >"$work/$mode.cert.$engine"
      cmp "$work/$mode.cert.$engine" catalogue/certificate.json
    done
    # shellcheck disable=SC2046
    (cd catalogue && timeout -k 5 300 python3 -I -B $(flags "$mode") controls.py) >"$work/$mode.catcontrols"
    cmp "$work/base.catcontrols" "$work/$mode.catcontrols"
    echo "PASS $mode catalogue a b"
  done
  cat "$work/base.catcontrols"
  sha256sum catalogue/certificate.json catalogue/odd-bands.json
fi

if [ "$lean" = 1 ]; then
  bash lean/check.sh
fi
if [ -n "$(find . \( -name __pycache__ -o -name '*.pyc' \) -print -quit)" ]; then
  echo 'bytecode written' >&2
  exit 1
fi
echo "PYCACHE=0"
echo "R4_PARITY=3/3"
