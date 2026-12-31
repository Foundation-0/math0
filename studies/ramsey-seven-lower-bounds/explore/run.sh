#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OMP_NUM_THREADS=2 CUDA_VISIBLE_DEVICES="" TMPDIR="$PWD"
out=$(mktemp -d "$PWD/work.XXXXXXXX")
trap 'rm -rf "$out"' EXIT
for file in obstruction paley block screen cayley anneal; do
  g++ -std=c++17 -O3 -march=native "$file.cpp" -o "$out/$file"
done
"$out/paley" | cmp - paley.txt
"$out/obstruction" <extensions.txt | cmp - obstruction.txt
"$out/block" < blocks.txt | cmp - block.txt
"$out/screen" | cmp - screen.txt
"$out/cayley" 19 1 19 67 > "$out/biclique"
"$out/cayley" 17 2 28 126 > "$out/missing"
test ! -s "$out/biclique"
test ! -s "$out/missing"
"$out/anneal" 400 < targets.txt > "$out/cycles" 2> "$out/scores"
cmp cycles.txt "$out/cycles"
cmp scores.txt "$out/scores"
echo "Exploration reproduced"
