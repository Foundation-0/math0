# Integer rank of a matrix multiplication remainder

The remainder after fixing 32 products of the supplied 4×4 multiplication formula needs exactly 17 integer products. This package gives the products and checks that 16 cannot suffice, even over the two-element field.

[Results and proof](RESULTS.md) explains the finite search and the scope of the conclusion. The verifier runs offline with Python 3.10 or later and a C++17 compiler supporting GCC bit operations. It uses one CPU thread per run. Run these commands from the package directory.

```sh
sha256sum -c SHA256SUMS
python3 -I -B tests/verify.py
python3 -I -O -B tests/verify.py
python3 -I -B -W error tests/verify.py
```

Each run ends with `PASS`. Python checks the input identities, lattice maps, polynomials, linear systems, subset census and orbit coverage using integers and fractions. It compiles two independent search checks in a temporary directory beside the package. The parent directory must be writable. The tests import no code from `src`.

## Using the products

In `data/integer17.txt` each line contains three consecutive vectors of length eight. Take their outer product and sum the 17 results to get `data/core.json`. The other text files use the same convention. The entries of `data/binary17.txt` are the residues of the integer factors.

To get the ambient formula, multiply each column vector by the corresponding 16×8 matrix in `embeddings` in `data/structure.json`. Append the 32 rows of `data/q444.json` whose three factors have integer entries. For inputs X and Y, contract the first two vectors with row-major X and Y. Multiply the resulting scalars and accumulate the third vector in transposed output order.

The three input formulas retain their source fields. Indices start at zero. Determinant files use eight exponent digits in variable order and signed integer coefficients. In the binary proof, bit j denotes coordinate j. The files `actions.json`, `orbits.json` and `flags.json` supply symmetries, representatives and ordered complementary bases. The verifier checks them before use.

## Reproducing the construction

These optional commands rebuild the core and determinants, replay the two searches and recover an integer solution by lifting residues. The fixed seeds reproduce the supplied products with GCC and libstdc++. The proof uses the saved witnesses directly, so it does not depend on a random walk.

```sh
python3 -I -B src/rebuild.py rebuilt
for file in core det0 det1 det2
do
    cmp "rebuilt/$file.json" "data/$file.json"
done
c++ -std=c++17 -O3 src/flips.cpp -o rebuilt/flips
rebuilt/flips 2 122000000 rebuilt/binary.txt 4748 < data/seed.txt
rebuilt/flips 3 48000000 rebuilt/ternary.txt 16 < data/seed.txt
diff -w data/binary17.txt rebuilt/binary.txt
diff -w data/ternary18.txt rebuilt/ternary.txt
python3 -I -B src/lift.py rebuilt/binary.txt > rebuilt/integer.txt
cmp data/integer17.txt rebuilt/integer.txt
```

Mode 2 uses binary arithmetic. Mode 3 restricts integer coefficients to 0 and ±1. The remaining arguments are the number of proposals, the output file and the seed. The initial 32 products come from splitting eight slices into four products each. The search exchanges factors in pairs with a common vector, occasionally splitting a term to create such a pair.

## Lean package in `lean/`

The `lean/` subdirectory holds `TcoreRank`, a standalone Lake package with an `Init`-only Lean 4.37.1 formalization. It proves entrywise `T444 = TA + TB`, rank equivalence between `TB` and `Tcore` over `ℤ`, `𝔽₂` and `ℤ[1/2]`, the upper bounds `R_{ℤ[1/2]}(Tcore) ≤ 16`, `R_ℤ(Tcore) ≤ 17` and `R_ℤ(T444) ≤ 49`, and the lower bound `14 ≤ R_{𝔽₂}(Tcore)`.

The package builds clean with `lake build --wfail`. All 299 constants in namespace `TcoreRank` (150 theorems) depend only on `[propext, Quot.sound]`, and `leanchecker --fresh TcoreRank` exits 0. The exact value `R_{𝔽₂}(Tcore) = 17`, including exclusion of 15 and 16 products, is not proved in Lean; it comes from the SAT and Z3 refutation in this study. See [lean/README.md](lean/README.md).
