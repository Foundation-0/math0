#!/usr/bin/env bash
# Run from any directory; pinned Mathlib v4.33.1 cache may be fetched when needed.
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" LEAN_NUM_THREADS=4
ulimit -s 65536
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [[ ! -d .lake/packages/mathlib ]]; then
  mkdir -p .lake
  if [[ -n "${MATHLIB_PACKAGES:-}" ]]; then
    cp -a --reflink=auto "$MATHLIB_PACKAGES" .lake/packages
  else
    lake exe cache get
  fi
fi
modules=(BinaryCertificate Continuants FranelValuations PolygonalScreening)
mapfile -t imports < <(awk '/^import Mathlib\./ {print "+" $2}' *.lean | LC_ALL=C sort -u)
lake --no-build build "${imports[@]}"
python3 -I -B -W error GenerateBinary.py | cmp - BinaryCertificate.lean
lake --wfail build
lake env lean --stdin < PrintAxioms.in > "$tmp/axioms"
cmp AXIOM_AUDIT.txt "$tmp/axioms"
python3 -I -B check_audit.py
for module in "${modules[@]}"; do
  log="$tmp/$module.log"
  printf 'lake env "$HOME/.local/bin/leanchecker" --fresh %s\n' "$module" > "$log"
  checker=${LEANCHECKER:-$(command -v leanchecker || true)}
  if [[ -z "$checker" ]]; then echo "Install compatible leanchecker or set LEANCHECKER" >&2; exit 1; fi
  if lake env "$checker" --fresh "$module" >> "$log" 2>&1; then
    printf 'exit status 0\n' >> "$log"
  else
    result=$?
    cat "$log" >&2
    exit "$result"
  fi
  cmp "$log" "leanchecker-$module.log"
  cat "$log"
done
