#!/usr/bin/env bash
# Foreground only. A failure in any stage stops the replay.
set -euo pipefail
cd -- "$(dirname -- "$0")"
ulimit -c 0
export PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS="${OMP_NUM_THREADS:-8}"
tmp=$(mktemp -d ./replay.XXXXXXXX)
trap 'rm -f -- "$tmp/a" "$tmp/b" "$tmp/a.out" "$tmp/b.out"; rmdir -- "$tmp"' EXIT
echo "OMP_NUM_THREADS=$OMP_NUM_THREADS"
timeout -k 5 10 g++ --version | head -1
timeout -k 5 10 gcc --version | head -1
timeout -k 5 90 g++ -std=c++20 -O3 -march=native -fopenmp -Wall -Wextra -Werror oracle_a.cpp -lgmpxx -lgmp -o "$tmp/a"
timeout -k 5 90 gcc -std=gnu17 -O3 -march=native -fopenmp -Wall -Wextra -Werror oracle_b.c -o "$tmp/b"
for code in a b; do
    echo "Starting native $code at $(date -u +%FT%TZ)"
    timeout -k 5 1500 "$tmp/$code" 16 149 > "$tmp/$code.out"
    cmp "$tmp/$code.out" census.txt
    cp "$tmp/$code.out" "trace_$code.txt"
    echo "Native $code passed at $(date -u +%FT%TZ)"
done
sha256sum oracle_a.cpp oracle_b.c census.txt trace_a.txt trace_b.txt
