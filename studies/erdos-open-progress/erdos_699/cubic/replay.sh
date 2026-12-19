#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for mode in regular optimized warnings; do
    case "$mode" in
        regular) opts=();;
        optimized) opts=(-O);;
        warnings) opts=(-W error);;
    esac
    python3 -I -B "${opts[@]}" check.py | cmp - check.txt
    python3 -I -B "${opts[@]}" powers.py 201 | cmp - powers.txt
    echo "$mode PASS"
done
sha256sum check.txt powers.txt
