#!/bin/bash
# All compilation and regenerated artifacts go into a fresh work directory.
set -euo pipefail
cd -- "$(dirname -- "$0")"
base=$PWD
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 LEAN_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
case "${1-}" in
  --fast|--bench|"") ;;
  *) echo "usage: ./verify.sh [--fast|--bench]" >&2; exit 2;;
esac
sha256sum -c SHA256SUMS
work=$(mktemp -d "$base/.verify.XXXXXX")
trap 'python3 -c "import shutil,sys; shutil.rmtree(sys.argv[1])" "$work"' EXIT
export TMPDIR=$work
mkdir "$work"/{certificates,logs,lean}
cp -r src "$work/"
cp logs/oracle_*.log "$work/logs/"
cp lean/{Astra.lean,lake-manifest.json,lakefile.toml,lean-toolchain} "$work/lean/"
cd "$work"
for name in flip exact linear bench; do
    g++ -std=c++20 -Wall -Wextra -Werror -O3 -ffp-contract=off "src/$name.cpp" -o "$name"
    if [[ $name != bench ]]; then
        "./$name" | tee "logs/$name.log"
        cmp "logs/$name.log" "$base/logs/$name.log"
    fi
done
bash src/check_oracles.sh | tee logs/modes.log
cmp logs/modes.log "$base/logs/modes.log"
for name in bridge ternary duals fit16; do
    python3 "src/$name.py" | tee "logs/$name.log"
    cmp "logs/$name.log" "$base/logs/$name.log"
done
diff -ru "$base/certificates" certificates
if [[ ${1-} == --bench ]]; then ./bench; fi
if [[ ${1-} != --fast ]]; then bash src/proof.sh; fi
echo "verification complete"
