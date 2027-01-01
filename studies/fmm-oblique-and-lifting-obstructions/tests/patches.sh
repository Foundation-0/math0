#!/usr/bin/env bash
# Optional upstream compatibility checks. Never write into either checkout.
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
root=$(cd "$(dirname "$0")/.." && pwd)
he=$(cd "${1:?expected oblique records checkout}" && pwd)
perminov=$(cd "${2:?expected rectangular catalogue checkout}" && pwd)
work=$(mktemp -d "${TMPDIR:-$root}/readers.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export TMPDIR="$PWD"
cp "$he/verify_all.py" .
cp -R "$perminov/src" .
git init -q
fixture="$root/peer_contributions/oblique/schemes_classic_le16/9x11x11_m702_dyadic.json.gz"
python3 verify_all.py "$fixture"
export PYTHONPATH=".:${PYTHONPATH:-}"
python3 - "$root" <<'PY'
from src.schemes.scheme import Scheme
from pathlib import Path
import sys
root=Path(sys.argv[1])/'peer_contributions'
for path in sorted((root/'rectangles').rglob('*reduced.json')):
    t=Scheme.load(str(path),validate=True)
    print(path.name, t.n, t.m)
dense=next((root/'oblique/dense').glob('*.json'))
t=Scheme.load(str(dense),validate=False)
assert t.n==[9,11,11] and t.m==702
print(dense.name,'parsed',t.n,t.m)
PY
# Reproduce the failures on the unmodified sources before testing the fixes.
git apply --include=test_load_scheme.py "$root/peer_contributions/sparse_reader.patch"
git apply --include=tests/test_mod_two.py "$root/peer_contributions/rational_parity.patch"
if python3 -O test_load_scheme.py > before_sparse 2>&1; then exit 1; fi
if python3 tests/test_mod_two.py > before_parity 2>&1; then exit 1; fi
grep -Fxq 'FAILED (failures=8)' before_sparse
grep -Fxq 'FAILED (failures=5)' before_parity
echo 'Original readers reproduced 8 sparse-input and 5 rational-parity failures.'
rm test_load_scheme.py tests/test_mod_two.py
for patch in sparse_reader rational_parity; do
    git apply --check "$root/peer_contributions/$patch.patch"
    git apply "$root/peer_contributions/$patch.patch"
done
echo "Patched readers"
python3 -O test_load_scheme.py
python3 -O verify_all.py "$fixture"
python3 tests/test_mod_two.py
