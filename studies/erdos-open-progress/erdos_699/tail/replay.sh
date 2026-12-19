#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for mode in regular optimized warnings; do
    case "$mode" in
        regular) opts=();;
        optimized) opts=(-O);;
        warnings) opts=(-W error);;
    esac
    {
        python3 -I -B "${opts[@]}" thresholds.py
        python3 -I -B "${opts[@]}" cover.py
    } > "$mode.log"
done
cmp regular.log optimized.log
cmp regular.log warnings.log
sha256sum regular.log optimized.log warnings.log
