#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1
export LEAN_NUM_THREADS=1
cd "$(dirname "$0")"
discover=0
proof=1
for arg in "$@"; do
    case "$arg" in
        --discover) discover=1 ;;
        --computational) proof=0 ;;
        *) echo "Unknown option $arg" >&2; exit 2 ;;
    esac
done
sha256sum -c SHA256SUMS
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export TMPDIR="$tmp"
flags=(-std=c++17 -O3 -Wall -Wextra -Werror)
g++ "${flags[@]}" search.cpp -o "$tmp/search"
g++ "${flags[@]}" verify.cpp -o "$tmp/check"
if ((discover)); then
    g++ "${flags[@]}" discover.cpp -o "$tmp/discover"
    for n in 57 60; do
        "$tmp/discover" "$n" > "$tmp/reps"
        cmp "data/orbits$n.txt" "$tmp/reps"
    done
fi
for n in 57 60; do
    "$tmp/search" "$n" "data/orbits$n.txt" > "$tmp/rebuilt"
    cmp "data/code$n.txt" "$tmp/rebuilt"
done
"$tmp/check" data/code57.txt data/code60.txt
python3 -I -B -W error bounds.py
python3 -I -B -W error seal.py
for oracle in oracle_a oracle_b; do
    python3 -I -B "$oracle.py" > "$tmp/$oracle.ordinary"
    python3 -I -O -B "$oracle.py" > "$tmp/$oracle.optimized"
    python3 -I -B -W error "$oracle.py" > "$tmp/$oracle.strict"
    for mode in ordinary optimized strict; do
        cmp data/spectrum.txt "$tmp/$oracle.$mode"
        printf '%s %s ' "$oracle" "$mode"
        sha256sum < "$tmp/$oracle.$mode"
    done
done
cat data/spectrum.txt
if ((proof)); then
    cp -R lean "$tmp/proof"
    (
        cd "$tmp/proof"
        test "$(cat lean-toolchain)" = leanprover/lean4:v4.37.1
        test "$(grep '^import ' Records.lean)" = 'import Init'
        lake build --wfail 2>&1 | tee "$tmp/build.log"
        for theorem in N57.certified N60.certified A57_10_8 A60_10_8; do
            grep -Fq "'Records.$theorem' does not depend on any axioms" "$tmp/build.log"
        done
        lake env "$HOME/.local/bin/leanchecker" --fresh -v Records
    )
fi
