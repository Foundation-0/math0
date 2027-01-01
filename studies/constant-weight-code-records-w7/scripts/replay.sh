#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2
cd "$(dirname "$0")/.."
base=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
g++ -std=c++20 -O3 -march=native -Wall -Wextra scripts/search.cpp -o "$tmp/search"
cd "$tmp"
ln -s "$base/data" data
./search
for n in 37 38 39 40 41 42 43; do
    cmp "replay$n.txt" "data/code$n.txt"
    echo "$n matched"
done
if [[ ${1:-} = --explore ]]; then
    ./search --explore >neighbours.csv
    diff -u data/neighbours.csv neighbours.csv
fi
