#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p build
python3 -I -B oracle.py >build/mode-1.log
python3 -I -O -B oracle.py >build/mode-2.log
python3 -I -B -W error oracle.py >build/mode-3.log
cmp build/mode-{1,2}.log
cmp build/mode-{1,3}.log
sha256sum build/mode-{1,2,3}.log
cat build/mode-1.log
