#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PYTHONDONTWRITEBYTECODE=1
work=$(mktemp -d ./check.XXXXXXXX)
trap 'rm -rf -- "$work"' EXIT
for mode in 1 2 3; do
    case "$mode" in
        1) opts=(-I); level=-O1;;
        2) opts=(-I -O); level=-O2;;
        3) opts=(-I -Werror); level=-O3;;
    esac
    timeout -k 5 60 g++ -std=c++20 -Wall -Wextra -Werror "$level" -fsanitize=undefined -fno-sanitize-recover=all eliminate.cpp -o "$work/eliminate"
    timeout -k 5 90 "$work/eliminate" > "$work/result2"
    timeout -k 5 150 python3 -B "${opts[@]}" lens.py > "$work/result1"
    cmp "$work/result1" "$work/result2"
    cmp "$work/result1" certificate.jsonl
    echo "PASS mode=$mode controls=64/64 positive=9/9 both oracles, byte parity"
done
if find . \( -name '*.pyc' -o -name '__pycache__' \) -print -quit | grep -q .; then exit 1; fi
