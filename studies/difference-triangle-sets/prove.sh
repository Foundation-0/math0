#!/usr/bin/env bash
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2
set -euo pipefail
cd -- "$(dirname -- "$0")/lean"
lake build --wfail && lake env "$HOME/.local/bin/leanchecker" --fresh Triangles
