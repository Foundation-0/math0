#!/bin/sh
set -eu
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for program in oracle_a.py oracle_b.py; do
    for flags in '-I -B' '-I -O -B' '-I -B -W error'; do
        python3 $flags "$program" > "$tmp/output"
        cmp counts.txt "$tmp/output"
        echo "$program $flags passed"
    done
done
