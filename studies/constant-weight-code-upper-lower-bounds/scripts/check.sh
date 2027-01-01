#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2
cd "$(dirname "$0")/.."
work=$(mktemp -d ../check.XXXXXXXX)
trap 'rm -rf "$work"' EXIT
echo 'C++ independent verification'
g++ -O3 -march=native -std=c++20 -Wall -Wextra -Werror scripts/verify.cpp -o "$work/check"
"$work/check"
echo 'C++ exit 0'
for mode in '-I -B' '-I -O -B' '-I -B -W error'; do
    echo "python3 $mode"
    read -r -a flags <<< "$mode"
    python3 "${flags[@]}" scripts/scan.py
    python3 "${flags[@]}" scripts/verify.py
    python3 "${flags[@]}" scripts/seal.py
    python3 "${flags[@]}" scripts/reject.py "$work"
    echo "python3 $mode exit 0"
done
