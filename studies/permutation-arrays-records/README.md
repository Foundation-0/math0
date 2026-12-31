# Eleven lower bounds for permutation arrays

These arrays give researchers 11 examples in which any two permutations agree in at most one position. At length 175, for example, the array has 2,016 rows. The December 2026 table lists 1,225.

[Findings](FINDINGS.md) gives the comparisons. [The construction](REPORT.md) derives the rows and proves the distance. [The verification notes](WHY_PEEL.md) explain the independent checks. The source list and the dates of the comparisons are in [sources.json](sources.json).

## Replay

Run these commands from the directory containing this file. The two Python verifiers use only the standard library. The last check compares every pair six times and takes several minutes.

```sh
set -eu
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2
sha256sum -c SHA256SUMS
python3 -I -B baseline.py
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
g++ -std=c++17 -O3 -fopenmp -Wall -Wextra -Werror replay.cpp -o "$tmp/replay"
"$tmp/replay" "$tmp/arrays" > "$tmp/counts"
cmp counts.txt "$tmp/counts"
diff -qr arrays "$tmp/arrays"
python3 -I -B tamper.py
sh check_oracles.sh
```

Each file in `arrays/` has a header giving length, distance, number of representatives, group order and number of generators. The next row is the identity generator. Every subsequent line is a complete permutation, in order of increasing position starting from zero. A group of order one means that each representative is one row.

The four columns of `counts.txt` give length, measured minimum distance, number of rows and number of unordered pairs. The separate search on smaller alphabets can be replayed with the same compiler and standard library.

```sh
g++ -std=c++17 -O3 -fopenmp -Wall -Wextra -Werror search.cpp -o "$tmp/search"
"$tmp/search" > "$tmp/small"
cmp small.txt "$tmp/small"
```

## Formal check

The proof uses Lean 4.37.1 and imports only `Init`. Each bound has a separate declaration in `lean/Records.lean`. The checker command below expects the executable in the indicated location.

```sh
cd lean
export LEAN_NUM_THREADS=1
lake build --wfail
lake env "$HOME/.local/bin/leanchecker" --fresh -v Records
```

The theorem for length 175 is `PA.bound175`. Its conclusion is `MAtLeast 175 174 2016`. This means that a family of 2,016 distinct permutations of 175 letters exists with distance at least 174. The proof constructs the family from arithmetic on residues. It reads no certificate files.
