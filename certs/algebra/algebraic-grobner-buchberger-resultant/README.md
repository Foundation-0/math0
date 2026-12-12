# Exact resultants and Gröbner certificates

This repository contains 476 proof records over the integers and rationals.
The checkers reconstruct each identity from coefficients using only the
Python standard library. The constructors and checkers share no polynomial
arithmetic, division, determinant or basis code.

## Run

Use Python 3.10 or later, Make and a C11 compiler with function target
attributes, AddressSanitizer and UndefinedBehaviorSanitizer on Linux.
The native executable selects scalar, AVX2 or AVX-512F at runtime.

```sh
make check
make bench
```

`make check` sets `OMP_NUM_THREADS=1`. It runs optimized and sanitized
native tests, checks the native results in Python, verifies the two JSONL
files against [SHA256SUMS](SHA256SUMS), rejects corrupted proofs and
regenerates every record in memory. It runs the Python tests under
`-I -B`, `-I -O -B` and `-I -B -W error`.

Use `python3 -I -B verify.py` to check the committed proofs without a C
compiler or either constructor. Use `make regenerate` to rewrite the
corpus and manifest. Build products stay in `build/`.

## Results

| Check | Coverage |
| --- | --- |
| [Resultants](data/univariate.jsonl) | 440 pairs, 370 integral cofactor identities, 70 common factors, 165 product tests |
| Discriminants | 275 cases, 45 repeated factors, five binary64 failure witnesses |
| [Gröbner bases](data/multivariate.jsonl) | 12 systems in lex, grlex and grevlex, 100 critical pairs, 196 cross-order reductions |
| Normal forms | 108 probes, 834 divisions over every permutation of each basis |
| Elimination and infeasibility | Five lex intersections with the univariate ring and six proofs of the unit ideal |
| Fault injection | 1,089 Python mutations and 25 native faults per supported backend |

For a concrete division failure, take $f_1=x^2y-1$, $f_2=xy^2-x$ and
$h=xf_2$. Dividing by $(f_1,f_2)$ leaves $y-x^2$. Reversing the list
leaves zero. The reduced basis $\lbrace x^2-y,y^2-1\rbrace$ gives zero in either
order. A nonzero remainder from an arbitrary generating list cannot
establish nonmembership.

## Methods

- [Univariate certificates](UNIVARIATE.md) compare a fraction-free
  Sylvester determinant, a Bézout trace determinant, exact rational
  elimination and an integer pseudo-remainder sequence. The Bézout
  determinant includes a sign and degree-dependent leading coefficient.
- [Multivariate certificates](MULTIVARIATE.md) give both ideal inclusions,
  explicit S-polynomial cofactors, permutation checks, lex elimination
  and order-dependent degree and coefficient growth.
- [Native verifier](native/README.md) compares packed 64-bit results
  byte for byte with a separate scalar reference. The fixed batches cover
  384 degree-two through degree-four determinants, 2,688 Bézout evaluations
  and 2,000 monomial and polynomial tests. The benchmark reports median
  nanoseconds per row and speedup relative to scalar execution.

The extra tests in [robustness.py](robustness.py) cover 6,400 small
integer pairs, 80 rational pairs and 144 changes of ideal generators.

[Apache License 2.0](LICENSE)
