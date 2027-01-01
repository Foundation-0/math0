#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2 LEAN_NUM_THREADS=2
cd "$(dirname "$0")/.."
dir=$(mktemp -d "${TMPDIR:-.}/proofs.XXXXXXXX")
trap 'rm -rf "$dir"' EXIT
export TMPDIR=$(cd "$dir" && pwd)
python3 -I -B src/identities.py "$dir/Identities.lean"
python3 -I -B src/rectangle.py "$dir/Rectangles.lean"
cmp "$dir/Identities.lean" lean/Identities.lean
cmp "$dir/Rectangles.lean" lean/Rectangles.lean
cp lean/{lakefile.toml,lean-toolchain,Oblique.lean,Lifting.lean} "$dir/"
(
    cd "$dir"
    lean --version | grep -F 'version 4.37.1'
    if grep -nPw '(sorry|admit|axiom|native_decide|unsafe)' *.lean; then exit 1; fi
    if grep -h '^import ' *.lean | grep -vx 'import Init'; then exit 1; fi
    lake build --wfail
    for mod in Identities Rectangles Lifting Oblique; do
        lake env "$HOME/.local/bin/leanchecker" --fresh -v "$mod"
        echo "checked $mod"
    done
    grep -c '^theorem ' *.lean
)
