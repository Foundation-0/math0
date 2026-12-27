#!/usr/bin/env bash
set -euo pipefail
root=$(realpath "${1:?Supply the existing Lean project directory}")
cd "$(dirname "$0")"
export ELAN_TOOLCHAIN="$(cat "$root/lean-toolchain")"
export LEAN_NUM_THREADS=2 CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
test "$ELAN_TOOLCHAIN" = leanprover/lean4:v4.34.1
test -x "$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
for p in "$root"/.lake/packages/*/.lake/build/lib/lean; do
  if test -d "$p"; then LEAN_PATH="$LEAN_PATH:$p"; fi
done
lean --version
if grep -Ew 'sorry|admit|axiom|unsafe|native_decide' Paper7Seam.lean; then exit 1; fi
lean -j2 -DwarningAsError=true -o "$tmp/Paper7Seam.olean" Paper7Seam.lean | tee "$tmp/axioms"
for decl in $(sed -n 's/^theorem \([a-z_]*\) .*/\1/p' Paper7Seam.lean); do
  grep -Eq "^'Paper7Seam\.$decl' (depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]|does not depend on any axioms)$" "$tmp/axioms"
done
"$HOME/.local/bin/leanchecker" --fresh -v Paper7Seam
echo 'RC=0'
