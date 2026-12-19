#!/usr/bin/env bash
# Run full, independent census generators. Existing outputs are updated only on agreement.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS="${OMP_NUM_THREADS:-10}"
temp="$(mktemp -d ./census.XXXXXXXX)"
trap 'rm -rf -- "$temp"' EXIT
opts=(-O3 -march=native -fopenmp -Wall -Wextra -Werror)
timeout -k 5 60 g++ -std=c++20 "${opts[@]}" prime.cpp -o "$temp/prime"
timeout -k 5 60 gcc -std=c17 "${opts[@]}" reflected.c -o "$temp/reflected"
timeout -k 5 1800 "$temp/prime" 1000000000000 > "$temp/prime_1e12.hits"
timeout -k 5 120 python3 -IB combine.py 1000000000000 "$temp/prime_1e12.hits" > "$temp/pairs_1e12.txt"
timeout -k 5 1800 "$temp/reflected" 1000000000000 > "$temp/reflected_1e12.txt"
cmp "$temp/pairs_1e12.txt" "$temp/reflected_1e12.txt"
mv "$temp"/{prime_1e12.hits,pairs_1e12.txt,reflected_1e12.txt} .
sha256sum prime_1e12.hits pairs_1e12.txt reflected_1e12.txt
