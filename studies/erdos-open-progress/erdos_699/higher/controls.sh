#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p build
python3 -I -B checks.py >build/check1.txt
python3 -I -O -B checks.py >build/check2.txt
python3 -I -B -W error checks.py >build/check3.txt
cmp build/check{1,2}.txt
cmp build/check{1,3}.txt
sha256sum build/check{1,2,3}.txt
cat build/check1.txt
