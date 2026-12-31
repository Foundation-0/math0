#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 LEAN_NUM_THREADS=1
sha256sum -c SHA256SUMS
work=$(mktemp -d)
cleanup() {
    for file in "$work/verify" "$work/reconstruct" "$work/log"; do
        if test -f "$file"; then unlink "$file"; fi
    done
    rmdir "$work"
}
trap cleanup EXIT
for program in verify reconstruct; do
    g++ -std=c++17 -O3 -Wall -Wextra -Werror "$program.cpp" -o "$work/$program"
done
python3 -I -B audit.py "$work/verify" "$work/reconstruct"
cd lean
initial_manifest=no
if test -e lake-manifest.json; then initial_manifest=yes; fi
lake clean
lake build --wfail 2>&1 | tee "$work/log"
test "$(grep -c "ramsey_.*does not depend on any axioms" "$work/log")" = 5
lake env "$HOME/.local/bin/leanchecker" --fresh -v Bounds
lake clean
if test -d .lake; then rmdir .lake; fi
if test "$initial_manifest" = no && test -f lake-manifest.json; then unlink lake-manifest.json; fi
