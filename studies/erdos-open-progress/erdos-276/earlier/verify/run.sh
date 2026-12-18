#!/bin/bash
# Replays the two checkers of the earlier 30-prime cover in three Python modes
# and requires byte-identical output within each checker.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
for checker in verify_a verify_b; do
    for mode in normal optimized strict; do
        case "$mode" in
            normal) flags=(-I -B);;
            optimized) flags=(-I -O -B);;
            strict) flags=(-I -B -W error);;
        esac
        timeout -k 5 300 python3 "${flags[@]}" "$checker.py" seed276.json cert276.json > "$out/$checker.$mode"
        cmp "$out/$checker.normal" "$out/$checker.$mode"
        echo "$checker $mode OK"
    done
    tail -1 "$out/$checker.normal"
done
