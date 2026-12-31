#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 LEAN_NUM_THREADS=1
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
python3 -I -B -W error scripts/negative.py
python3 -I -B -W error scripts/comparisons.py
for unit in parents search; do
    g++ -std=c++17 -O3 -Wall -Wextra -pedantic "scripts/$unit.cpp" -o "$tmp/$unit"
done
"$tmp/parents" > "$tmp/parents.txt"
cmp data/parents.txt "$tmp/parents.txt"
while read -r g n diameter seed rest; do
    "$tmp/search" "$g" "$n" "$diameter" "$seed" 1 < "$tmp/parents.txt"
done < data/rulers.txt > "$tmp/replay.txt"
cmp data/rulers.txt "$tmp/replay.txt"
echo 'Modular comparison and all search seeds reproduced'
mkdir "$tmp/lean"
cp lean/{Rulers.lean,lake-manifest.json,lakefile.toml,lean-toolchain} "$tmp/lean/"
cd "$tmp/lean"
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.37.1"
lake env lean --version | grep -F 'Lean (version 4.37.1,'
lake build 2>&1 | tee "$tmp/build.log"
test "$(grep -c 'does not depend on any axioms' "$tmp/build.log")" = 26
if grep -Eq 'depends on axioms|warning:|error:' "$tmp/build.log"; then
    exit 1
fi
lake env "$HOME/.local/bin/leanchecker" --fresh Rulers
echo 'Fresh kernel check passed'
