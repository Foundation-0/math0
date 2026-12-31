#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1 LEAN_NUM_THREADS=2
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
work=$(mktemp -d "${TMPDIR:-/tmp}/skew-check.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
export TMPDIR="$work"

g++ -std=c++17 -O3 -march=native -Wall -Wextra -Werror engine.cpp -o "$work/engine"
"$work/engine" "$work/factors" "$work/circuit" "$work/stages" < reference.txt
cmp factors.txt "$work/factors"
cmp circuit.txt "$work/circuit"
sed -n '/^-- BEGIN CIRCUIT$/,/^-- END CIRCUIT$/p' Skew.lean | sed '1d;$d' > "$work/lean-stages"
cmp "$work/stages" "$work/lean-stages"

for side in a b; do
  src=oracle_${side}.py
  python3 -I -B "$src" > "$work/$side.base"
  python3 -I -O -B "$src" > "$work/$side.opt"
  python3 -I -B -W error "$src" > "$work/$side.strict"
  cmp "$work/$side.base" "$work/$side.opt"
  cmp "$work/$side.base" "$work/$side.strict"
  cat "$work/$side.base"
  (cd "$work" && sha256sum "$side.base" "$side.opt" "$side.strict")
done
cmp "$work/a.base" "$work/b.base"

test "$(grep -E '^[[:space:]]*(public[[:space:]]+)?import[[:space:]]+' Skew.lean)" = 'import Init'
test "$(cat lean-toolchain)" = leanprover/lean4:v4.37.1
cp Skew.lean lakefile.toml lean-toolchain "$work/"
cd "$work"
lake build --wfail 2>&1 | tee build.log
test "$(grep -cE "depends on axioms|does not depend on any axioms" build.log)" -eq 9
if grep 'depends on axioms' build.log | grep -Ev 'depends on axioms: \[(propext|Classical[.]choice|Quot[.]sound)(, (propext|Classical[.]choice|Quot[.]sound))*\]$'; then
  exit 1
fi
lake env "$HOME/.local/bin/leanchecker" --fresh -v Skew
echo 'Fresh replay passed.'
