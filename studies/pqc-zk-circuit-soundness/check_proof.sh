#!/bin/sh
# Reproduce the Lean 4.37.1 build and the fresh kernel replay.
set -eu
cd "$(dirname "$0")"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 CUDA_VISIBLE_DEVICES=""
export TMPDIR="$PWD"
lake build
lake env leanchecker --fresh CryptoCircuitSoundness
