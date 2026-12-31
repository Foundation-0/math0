#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LEAN_NUM_THREADS=2
export ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
m=Paper2Paper8Seams
lean --version
if grep -Ew 'sorry|admit|native_decide|axiom|unsafe' "$m.lean"; then exit 1; fi
lean -j2 -DwarningAsError=true -o "$tmp/$m.olean" "$m.lean" | tee "$tmp/audit"
for t in $(sed -n 's/^theorem \([a-z0-9_]*\) .*/\1/p' "$m.lean"); do
  grep -Eq "^'$m\.$t' (depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]|does not depend on any axioms)$" "$tmp/audit"
done
"$HOME/.local/bin/leanchecker" --fresh -v "$m"
echo 'lean and leanchecker --fresh exited 0'
