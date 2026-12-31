#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1
export LEAN_NUM_THREADS=2 LC_ALL=C
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export TMPDIR="$tmp"
python3 -I -B audit.py
g++ -std=c++17 -O3 -Wall -Wextra -Werror search.cpp -o "$tmp/search"
"$tmp/search" > "$tmp/points"
cmp points.txt "$tmp/points"
for name in oracle_a oracle_b; do
    python3 -I -B "$name.py" > "$tmp/$name"
    python3 -I -O -B "$name.py" > "$tmp/optimized"
    python3 -I -B -W error "$name.py" > "$tmp/strict"
    cmp "$tmp/$name" "$tmp/optimized"
    cmp "$tmp/$name" "$tmp/strict"
done
cmp "$tmp/oracle_a" "$tmp/oracle_b"
cat "$tmp/oracle_a"
cp lean-toolchain lakefile.toml Spherical.lean "$tmp/"
(
    cd "$tmp"
    lake build --wfail 2>&1 | tee build.log
)
python3 -I -B audit.py "$tmp/build.log"
(
    cd "$tmp"
    lake env "$HOME/.local/bin/leanchecker" --fresh -v Spherical
)
echo 'Fresh replay passed'
