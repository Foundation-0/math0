#!/bin/sh
# Separate from the proof and verification scripts.
set -eu
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2
work=$(mktemp -d "$PWD/explore.XXXXXXXX")
export TMPDIR="$work"
trap 'rm -rf "$work"' EXIT
for file in directions probe37 sweep; do
    g++ -std=c++17 -O3 -march=native "$file.cpp" -o "$work/$file"
    "$work/$file"
done
