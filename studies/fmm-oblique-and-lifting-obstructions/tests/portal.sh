#!/usr/bin/env bash
# Optional audit using the two source checkouts and (optionally) the 4x4x5 expression.
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
root=$(cd "$(dirname "$0")/.." && pwd)
he=$(cd "${1:?expected oblique records checkout}" && pwd)
perminov=$(cd "${2:?expected rectangular catalogue checkout}" && pwd)
check=$(mktemp -d "$root/.portal.XXXXXXXX")
trap 'rm -rf -- "$check"' EXIT
export TMPDIR="$check"
test "$(git -C "$he" rev-parse HEAD)" = 8822c8e8dcb56e1a53a3cdc243ba14bba4d840bd
test "$(git -C "$perminov" rev-parse HEAD)" = acc86862eef69fc63df4fdbf93be3dc3d5bf0b0c
c++ -std=c++17 -O3 -Wall -Wextra -Werror "$root/src/portal.cpp" -o "$check/portal"
for script in portal_tables portal; do
    python3 "$root/src/$script.py" "$he" "$perminov" "$check/portal" > "$check/$script.csv"
    cmp "$check/$script.csv" "$root/results/$script.csv"
done
printf '1 1 1 1 1\n1 0 1\n1 0 1\n1 0 -1\n' > "$check/bad"
if "$check/portal" < "$check/bad"; then exit 1; else test "$?" = 2; fi
if (( $# >= 3 )); then python3 "$root/src/portal_binary.py" "$3"; fi
python3 -I -B "$root/tests/oblique_witnesses.py" "$he" > "$check/witnesses.csv"
cmp "$check/witnesses.csv" "$root/results/oblique_witnesses.csv"
"$root/tests/patches.sh" "$he" "$perminov"
if (( $# >= 4 )); then
    python3 -I -B "$root/tests/claims.py" "$4" "$check/portal" > "$check/claims.csv"
    cmp "$check/claims.csv" "$root/results/portal_claims.csv"
fi
