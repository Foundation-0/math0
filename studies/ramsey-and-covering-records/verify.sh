#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1
export LC_ALL=C
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

flags=(-std=c++17 -O3 -march=native -Wall -Wextra -Werror)
g++ "${flags[@]}" search.cpp -o "$tmp/search"
g++ "${flags[@]}" check.cpp -o "$tmp/check"
"$tmp/search" > "$tmp/replay.txt"
cmp colouring.txt "$tmp/replay.txt"
"$tmp/check" < colouring.txt

# Exercise the failure paths on disk, preserving symmetry and the file format.
python3 -I -B - "$tmp" <<'PY'
from pathlib import Path
import sys

rows = Path("colouring.txt").read_text(encoding="ascii").splitlines()
for k in "03":
    altered = rows.copy()
    altered[0] = "-" + k + rows[0][2:]
    altered[1] = k + rows[1][1:]
    (Path(sys.argv[1]) / ("bad" + k)).write_text("\n".join(altered) + "\n", encoding="ascii")
PY
for k in 0 3; do
    if "$tmp/check" < "$tmp/bad$k" > "$tmp/count$k"; then
        echo "accepted mutation $k" >&2
        exit 1
    fi
done
grep -Fx 'four-sets 52360 cycle tests 157080 forbidden cycles 3 black cliques 0' "$tmp/count0"
grep -Fx 'four-sets 52360 cycle tests 157080 forbidden cycles 0 black cliques 71' "$tmp/count3"

for oracle in oracle_a oracle_b; do
    python3 -I -B "$oracle.py" > "$tmp/$oracle.plain"
    python3 -I -O -B "$oracle.py" > "$tmp/$oracle.optimised"
    python3 -I -B -W error "$oracle.py" > "$tmp/$oracle.warnings"
    cmp "$tmp/$oracle.plain" "$tmp/$oracle.optimised"
    cmp "$tmp/$oracle.plain" "$tmp/$oracle.warnings"
    for k in 0 3; do
        if python3 -I -O -B "$oracle.py" "$tmp/bad$k" > "$tmp/out" 2> "$tmp/err"; then
            echo "$oracle accepted mutation $k" >&2
            exit 1
        fi
        grep -q 'forbidden' "$tmp/err"
    done
done
cmp "$tmp/oracle_a.plain" "$tmp/oracle_b.plain"
cat "$tmp/oracle_a.plain"
(cd "$tmp" && sha256sum oracle_*.*)
python3 -I -B -W error structure.py

test "$(cat lean-toolchain)" = leanprover/lean4:v4.37.1
test "$(grep -E '^[[:space:]]*import[[:space:]]' Quadrilateral.lean)" = 'import Init'
mkdir "$tmp/proof"
cp lakefile.toml lean-toolchain Quadrilateral.lean "$tmp/proof/"
(
    cd "$tmp/proof"
    lean --version | grep -F 'version 4.37.1,'
    lake build --wfail 2>&1 | tee "$tmp/build.log"
    python3 -I -B - "$tmp/build.log" <<'PY'
import re
import sys
from pathlib import Path

log = Path(sys.argv[1]).read_text(encoding="utf-8")
for thm in ["checked", "counterexample", "ramsey_lower_bound"]:
    prefix = "'Quadrilateral." + thm + "' "
    literal = re.search(re.escape(prefix) + r"depends on axioms: \[([^\]]*)\]", log)
    if literal:
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        if set(literal.group(1).split(", ")) - allowed:
            raise SystemExit("unexpected dependency of " + thm)
    elif prefix + "does not depend on any axioms" not in log:
        raise SystemExit("missing axiom report for " + thm)
PY
    lake env "$HOME/.local/bin/leanchecker" --fresh -v Quadrilateral
)
echo "All checks passed"
