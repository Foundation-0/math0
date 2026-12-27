#!/bin/bash
set -eu
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
g++ -std=c++20 -O3 -mpopcnt box.cpp -o "$tmp/box"
g++ -std=c++20 -O3 -mpopcnt -DFIXED_BOX layers.cpp -o "$tmp/fixed"
"$tmp/fixed" > "$tmp/fixed.txt" 2> "$tmp/pairs.txt"
for g in 2 4 3; do
    "$tmp/box" 5 5 "$g" > "$tmp/span$g.txt" 2> "$tmp/last$g.txt"
done
for file in pairs.txt fixed.txt span{2,3,4}.txt last{3,4}.txt; do
    if [ "${1:-}" = --generate ]; then cp "$tmp/$file" .; else cmp "$tmp/$file" "$file"; fi
done
