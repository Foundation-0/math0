#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
ulimit -c 0
ulimit -v 3000000
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mode=${1:-all}
case "$mode" in
    products|rectangle|all) ;;
    *) echo 'Use products, rectangle or all' >&2; exit 2 ;;
esac
compile() {
    g++ -std=c++17 -O3 -march=native -Wall -Wextra -Werror "src/$1.cpp" -o "$tmp/$1"
}
compare_code() {
    cmp "$tmp/$1.json" "codes/$1.json"
    python3 -I -B src/export.py "$tmp/$1.json" "$tmp/$1"
    for suffix in bits lean; do cmp "$tmp/$1.$suffix" "codes/$1.$suffix"; done
    python3 -I -B src/verify.py "$tmp/$1.json" "$tmp/$2" > "$tmp/$1.replay"
    cmp "$tmp/$1.replay" "codes/$1.replay"
    tail -1 "$tmp/$1.replay"
}
if [[ "$mode" != rectangle ]]; then
    compile layers
    compile gaps
    for w in 6 8; do
        "$tmp/layers" "$w" 41 13 > "$tmp/w$w.search"
        cmp "$tmp/w$w.search" "codes/w$w.search"
        python3 -I -B src/product.py "$tmp/w$w.search" "$tmp/w$w.json"
        compare_code "w$w" gaps
    done
fi
if [[ "$mode" != products ]]; then
    compile exclude
    python3 -I -B src/rectangle.py > "$tmp/input"
    python3 -I -B src/rectangle.py "$tmp/p127.json"
    pids=()
    for part in 0 1 2; do
        "$tmp/exclude" 24 0 10 "$part" 3 < "$tmp/input" > "$tmp/part$part" &
        pids+=("$!")
    done
    for pid in "${pids[@]}"; do wait "$pid"; done
    cat "$tmp"/part[012] > "$tmp/p127.search"
    cmp "$tmp/p127.search" codes/p127.search
    compare_code p127 exclude
fi
