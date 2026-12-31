# Permutation arrays from affine planes and cyclic shifts

These 21 arrays improve the comparison bounds by 49 to 5,111 rows. The [results table](FINDINGS.md) identifies each comparison. The [construction](REPORT.md) gives the general bound and explains how to restore rows with zero offset.

Every regenerated file in the scratch `arrays` directory consists of unsigned 16-bit integers in little-endian order. The first three give length, minimum distance and row count. The remaining integers are the complete permutations in row order. Each symbol lies between zero and one less than the length. The binary files are deliberately not tracked; `GENERATED_SHA256SUMS` preserves the original digest of every generated file.

## Reproduce the certificates

Run from this directory with a C++17 compiler and Python 3. The two independent Python checks use the standard library. The full distance checks take several minutes.

```sh
set -eu
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2
sha256sum -c SHA256SUMS
study_dir=$(pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -I -B groups.py > "$tmp/groups"
cmp groups.txt "$tmp/groups"
g++ -std=c++17 -O3 -Wall -Wextra -Werror replay.cpp -o "$tmp/replay"
"$tmp/replay" "$tmp/arrays" > "$tmp/counts"
(cd "$tmp" && sha256sum -c "$study_dir/GENERATED_SHA256SUMS")
cmp counts.txt "$tmp/counts"
python3 -I -B baseline.py "$tmp/arrays" > "$tmp/screen"
cmp screen.txt "$tmp/screen"
"$tmp/replay" --check "$tmp/arrays" > "$tmp/read"
cmp counts.txt "$tmp/read"
sh check_oracles.sh "$tmp/arrays"
python3 -I -B tamper.py "$tmp/replay" "$tmp/arrays"
g++ -std=c++17 -O3 -Wall -Wextra -Werror -fopenmp search.cpp -o "$tmp/search"
"$tmp/search" > "$tmp/small"
cmp small.txt "$tmp/small"
```

The small search uses randomized sampling with fixed seeds. For exact replay use the same C++ standard library, since shuffle implementations can differ. The complete arrays use no randomness.

## Check the proofs

```sh
cd lean
export LEAN_NUM_THREADS=1
lake build --wfail
lake env leanchecker --fresh -v Records
```

Lean 4.37.1 checks each bound using only `Init`. For example, `PA.bound534` proves `MAtLeast 534 533 11621`. The definition requires finite numberings of both alphabet and row set, bijective permutations, distinct rows for distinct indices and a bound on agreements. The proof constructs the family without reading the binary files.

[Verification notes](CHECKS.md) describe the checks and file columns. [Source data](sources.json) include the transcribed entries and source digests.
