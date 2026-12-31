#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 LEAN_NUM_THREADS=2 OPENBLAS_NUM_THREADS=1
export LC_ALL=C
if [[ -f SHA256SUMS ]]; then sha256sum -c SHA256SUMS; fi
scratch=$(mktemp -d "$PWD/.check.XXXXXXXX")
cleanup() {
    if [[ "$scratch" == "$PWD"/.check.???????? ]]; then
        python3 -I -B -c 'import shutil, sys; shutil.rmtree(sys.argv[1])' "$scratch"
    fi
}
trap cleanup EXIT
export TMPDIR="$scratch" XDG_CACHE_HOME="$scratch"
g++ -std=c++17 -O3 -Wall -Wextra -Werror checks/verify.cpp -o "$scratch/verify"
"$scratch/verify"
for oracle in checks/packed.py checks/reverse.py; do
    python3 -I -B "$oracle" > "$scratch/default"
    python3 -I -O -B "$oracle" > "$scratch/optimized"
    python3 -I -B -W error "$oracle" > "$scratch/strict"
    cmp "$scratch/default" "$scratch/optimized"
    cmp "$scratch/default" "$scratch/strict"
    cat "$scratch/default"
    printf '%s passed in three modes\n' "$oracle"
done
g++ -std=c++17 -O3 -Wall -Wextra -Werror search/family.cpp -o "$scratch/family"
g++ -std=c++17 -O3 -Wall -Wextra -Werror search/bounds.cpp -o "$scratch/bounds"
"$scratch/family" > "$scratch/family.txt"
python3 -I -B -W error search/lifts.py "$scratch/family.txt" "$scratch/lifts.txt"
"$scratch/bounds" "$scratch/family.txt" "$scratch/lifts.txt"
(
    cd lean
    lean --version
    lake build --wfail
    lake env "$HOME/.local/bin/leanchecker" --fresh -v Symmetric
)
printf 'All checks passed.\n'
