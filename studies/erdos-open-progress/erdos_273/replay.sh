#!/usr/bin/env bash
# Extension checks: Bellman bounds, schedule barriers, lifting, and the sub-1% trial.
set -euo pipefail
cd "$(dirname "$0")"
here="$PWD"
work="$(mktemp -d "$PWD/replay.XXXXXXXX")"
export PYTHONDONTWRITEBYTECODE=1
# The Lean transcripts were never committed (no Lean toolchain was available to regenerate them),
# so compare only when a baseline exists; otherwise show the fresh output.
lean_compare() {
  if [ -e "$1" ]; then cmp - "$1"
  else echo "NOTE: no committed Lean transcript $1; fresh output follows and is not compared" >&2; cat
  fi
}
flags=(-std=c++20 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all)
g++ "${flags[@]}" bellman/check.cpp -o "$work/condition"
"$work/condition" finite | cmp bellman/finite.log -
"$work/condition" smooth | cmp bellman/smooth.log -
g++ "${flags[@]}" independent/barrier.cpp -o "$work/barrier"
"$work/barrier" | cmp independent/barrier.log -
bash lean/check.sh | lean_compare lean/check.log
echo "Finite bounds and base-order schedule barrier passed (Lean output compared only where a transcript is committed)"
[ -e cover/big.rows ] && [ -e cover/big.count ] || bash cover/regenerate.sh
for name in verify_project audit recount; do
  g++ -std=c++20 -O3 -Wall -Wextra -fopenmp "cover/$name.cpp" -lgmpxx -lgmp -o "$work/$name"
  (cd cover && "$work/$name" | cmp "$name.log" -)
done
echo "Extension audit and exact recount passed"
# Create a separate set of inputs for the controls. The sibling layout
# lets audit.cpp resolve the base construction paths from its working directory.
cp cover/controls.py "$work/"
ln -s "$here/cover/project.dat" "$work/project.dat"
ln -s "$here/cover/big.rows" "$work/big.rows"
for mode in default optimized warnings; do
  py=(python3 -I -B)
  if [ "$mode" = optimized ]; then py+=(-O); fi
  if [ "$mode" = warnings ]; then py+=(-Werror); fi
  (
    cd "$work"
    "${py[@]}" controls.py | cmp "$here/cover/controls.log" -
    "${py[@]}" "$here/bellman/tail.py" "$here/bellman/smooth.log" | cmp "$here/bellman/tail.log" -
    for item in example capacities verify; do
      "${py[@]}" "$here/lift/$item.py" | cmp "$here/lift/$item.log" -
    done
    cmp example.txt "$here/lift/example.txt"
    "${py[@]}" "$here/tail/large.py" | cmp "$here/tail/large.log" -
    cmp large.dat "$here/tail/large.dat"
    "${py[@]}" "$here/tail/bound.py" 500000 150000000 101 | cmp "$here/tail/bound.log" -
    cmp parity.tsv "$here/tail/parity.tsv"
    "${py[@]}" "$here/tail/barrier.py" 3000000 75000000 71 11 | cmp "$here/tail/barrier.log" -
  )
  echo "$mode matched"
  if [ "${1:-}" != "all" ]; then break; fi
done
printf 'Replays passed, scratch files in %s\n' "$work"
