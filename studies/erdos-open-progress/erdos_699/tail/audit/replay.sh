#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
for option in '' '-O' '-Werror' '-OO'; do
    python3 -I -B ${option:+"$option"} independent.py | cmp - audit.log
    echo "python3 -I -B $option matched audit.log"
done
