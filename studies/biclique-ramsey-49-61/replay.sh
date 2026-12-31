#!/bin/sh
# Run from the study directory. The checker must be installed at the given path.
set -eu
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 LEAN_NUM_THREADS=1
export TMPDIR="$PWD"
sha256sum -c SHA256SUMS
python3 -I -B rebuild.py
python3 -I -B audit.py
cd lean
lake build --wfail
lake env "$HOME/.local/bin/leanchecker" --fresh -v Bicliques
