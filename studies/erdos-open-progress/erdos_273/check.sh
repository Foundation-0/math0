#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
work="$(mktemp -d ./.audit.XXXXXX)"
trap 'rm "$work"/*; rmdir "$work"' EXIT
# The Lean transcripts were never committed (no Lean toolchain was available to regenerate them),
# so compare only when a baseline exists; otherwise show the fresh output.
lean_compare() {
  if [ -e "$1" ]; then cmp - "$1"
  else echo "NOTE: no committed Lean transcript $1; fresh output follows and is not compared" >&2; cat
  fi
}
for flags in '-I -B' '-I -O -B' '-I -B -W error'; do
    python3 $flags audit.py
    (cd half && python3 $flags controls.py) >> "$work/controls"
    python3 $flags lifting/parity_search/verify.py > "$work/small"
    cmp "$work/small" lifting/parity_search/verify.log
done
cmp "$work/controls" half/controls.log
(cd half && python3 -I -B gen.py) | cmp - half/Half.lean
bash half/lean.sh | lean_compare half/lean.log
bash half/lean.sh Reduction.lean | lean_compare half/reduction.log
sh distortion/parity.sh | cmp - distortion/parity.log
echo "PASS controls, parity, distortion (Lean output compared only where a transcript is committed)"
if [[ "${1:-quick}" = all ]]; then
    flags="-O3 -std=c++20 -fsanitize=signed-integer-overflow -fno-sanitize-recover=all"
    for file in period/bound period/cross lifting/support construction/orbit; do
        g++ $flags "$file.cpp" -o "$work/$(basename "$file")"
    done
    "$work/bound" 100000000000000 | cmp - period/bound.log
    "$work/cross" | cmp - period/cross.log
    "$work/support" | cmp - lifting/support.log
    "$work/orbit" 762048000 14 2>"$work/first"
    cmp "$work/first" construction/orbit762.log
    "$work/orbit" 9979200 17 2>"$work/second"
    cmp "$work/second" construction/orbit997.log
    g++ $flags construction/count.cpp -lgmpxx -lgmp -o "$work/count"
    "$work/count" construction/best.txt | cmp - construction/best.count
    echo "PASS period, support, orbit and exact density"
fi
