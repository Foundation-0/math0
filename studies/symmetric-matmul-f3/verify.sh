#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 LEAN_NUM_THREADS=2
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
work=$(mktemp -d "$PWD/../sym-check.XXXXXXXX")
trap 'rm -r -- "$work"' EXIT
export TMPDIR="$work"

g++ -O3 -march=native -std=c++17 -Wall -Wextra -Werror engine.cpp -o "$work/engine"
"$work/engine" "$work"
cmp factors.txt "$work/factors.txt"
cmp circuit.txt "$work/circuit.txt"
sed -n '/^-- BEGIN CIRCUIT$/,/^-- END CIRCUIT$/p' Symmetric.lean | sed '1d;$d' > "$work/embedded"
cmp "$work/stages" "$work/embedded"

for src in oracle_a.py oracle_b.py; do
  python3 -I -B "$src" >"$work/$src.base"
  python3 -I -O -B "$src" >"$work/$src.optimized"
  python3 -I -B -W error "$src" >"$work/$src.strict"
  cmp "$work/$src.base" "$work/$src.optimized"
  cmp "$work/$src.base" "$work/$src.strict"
  cat "$work/$src.base"
done
cmp "$work/oracle_a.py.base" "$work/oracle_b.py.base"
python3 -I -B -W error orbit.py

test "$(grep -E '^[[:space:]]*(public[[:space:]]+)?import[[:space:]]+' Symmetric.lean)" = 'import Init'
test "$(cat lean-toolchain)" = leanprover/lean4:v4.37.1
cp Symmetric.lean lean-toolchain lakefile.toml "$work/"
cd "$work"
(lake build --wfail && lake env "$HOME/.local/bin/leanchecker" --fresh Symmetric) 2>&1 | tee lean.log
test "$(grep -cE 'depends on axioms|does not depend on any axioms' lean.log)" -eq 10
if grep 'depends on axioms' lean.log | grep -Ev 'depends on axioms: \[(propext|Classical[.]choice|Quot[.]sound)(, (propext|Classical[.]choice|Quot[.]sound))*\]$'; then
  exit 1
fi
echo "Build, fresh replay and axiom audit passed."
