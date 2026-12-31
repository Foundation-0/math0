#!/bin/sh
set -eu
cd "$(dirname "$0")"
scratch=$(mktemp -d ./.replay.XXXXXXXX)
trap 'rm -r "$scratch"' EXIT
export TMPDIR="$PWD/$scratch"
run_search() {
    name=$1
    receipt=$2
    g++ -std=c++17 -O3 -march=native -Wall -Wextra "$name.cpp" -o "$scratch/$name"
    "$scratch/$name" >"$scratch/$receipt.csv" 2>"$scratch/messages"
    cmp "$scratch/$receipt.csv" "$receipt.csv"
    if [ "$name" = multipliers ]; then
        sed 's/[ ]*$//' "$scratch/messages" >"$scratch/words"
        cmp "$scratch/words" mult_words.txt
    else
        test ! -s "$scratch/messages"
    fi
    printf '%s OK\n' "$name"
}
python3 -I -B fifths.py
run_search border border
run_search five five
run_search seventeen seventeen
run_search sextic sextic
run_search prime prime
run_search multipliers mult
if [ "${1:-}" = all ]; then
    run_search pairs pairs
fi
