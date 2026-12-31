#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 LEAN_NUM_THREADS=1 TMPDIR="$PWD"
sha256sum -c SHA256SUMS
out=$(mktemp -d "$PWD/work.XXXXXXXX")
trap 'rm -rf "$out"' EXIT
g++ -std=c++17 -O3 check.cpp -o "$out/check"
g++ -std=c++17 -O3 reconstruct.cpp -o "$out/reconstruct"
python3 -I -B audit.py "$out/check" "$out/reconstruct"
python3 -I -B structure.py
cd lean
lake build --wfail 2>&1 | tee "$out/build"
test "$(grep -c "'ramsey_.*does not depend on any axioms" "$out/build")" -eq 9
lake env "$HOME/.local/bin/leanchecker" --fresh -v Ramsey
