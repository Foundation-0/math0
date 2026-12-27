#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1 CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LEAN_NUM_THREADS=2
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
m=NewMathBedrock
lean --version
if grep -Ew 'sorry|admit|native_decide|axiom|unsafe' "$m.lean"; then exit 1; fi
lean -j2 -DwarningAsError=true -o "$tmp/$m.olean" "$m.lean" | tee "$tmp/log"
count=0
for name in $(sed -n 's/^theorem \([a-z0-9_]*\) .*/\1/p' "$m.lean"); do
    grep -Eq "^'$m\.$name' (depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]|does not depend on any axioms)$" "$tmp/log"
    count=$((count+1))
done
echo "$count theorem dependency audits passed"
"$HOME/.local/bin/leanchecker" --fresh -v "$m"
echo 'lean and leanchecker --fresh exited 0'
