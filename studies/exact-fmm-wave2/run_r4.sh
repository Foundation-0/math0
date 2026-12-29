#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 CUDA_VISIBLE_DEVICES=""
ulimit -v 1048576
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for mode in normal optimized warnings; do
    flags=(-I -B)
    case "$mode" in
        optimized) flags=(-I -O -B) ;;
        warnings) flags=(-I -B -W error) ;;
    esac
    python3 "${flags[@]}" verify_fmm_wave2.py >"$work/$mode.csv" 2>"$work/$mode.txt" || { cat "$work/$mode.txt"; exit 1; }
    cat "$work/$mode.txt"
    cmp "$work/normal.csv" "$work/$mode.csv"
    cmp "$work/normal.txt" "$work/$mode.txt"
done
cp "$work/normal.csv" results/verification.csv
{ cat "$work/normal.txt"; echo 'R4 3/3 identical stdout and stderr'
  sha256sum results/verification.csv
  for mode in normal optimized warnings; do
    echo "$mode $(sha256sum <"$work/$mode.csv" |cut -d' ' -f1) $(sha256sum <"$work/$mode.txt" |cut -d' ' -f1)"
  done
} >results/r4.txt
