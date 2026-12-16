# Strang splitting, Rule 150 and Al-Battani chord bisection

Ahraz Arifuddin

`lean/TrotterFrobeniusBattani.lean` imports only `Init` in Lean 4.36.0.
All declarations are in the `Battani` namespace.

## Ordered products

For integer 2 × 2 matrices, let S(h) = exp(hA/2) exp(hB) exp(hA/2).
The Lean does not define exp or formal series coefficients: `strang1`,
`strang2`, `strang24` and `strang48` are hand-written word polynomials in
the entries of two matrices `a`, `b`, and `strangCubic` proves identities
between those polynomials, for `Mat2` over `Int` only. The extraction from
exp to these word polynomials is done by hand and checked in exact
arithmetic by the Python oracle on several integer witness pairs.
The linear and quadratic terms vanish. The cubic coefficient is

    −([A,[A,B]] + 2[B,[A,B]]) / 24.

This gives formal order O(h³). The asymmetric product exp(hA) exp(hB)
already has quadratic defect [A,B]/2. The two off-diagonal matrix units
witness a nonzero commutator.

For products of two, three and four factors, the telescoping identities
separate the terms linear in the differences from the ordered remainder.
In a product of I + Eᵢ with Σ Eᵢ = 0, every surviving term contains at
least two errors.

## Rule 150

The integer walk starts at one site and adds the current row to its two
cyclic shifts. Its mass after k steps is 3ᵏ. Over the two-element field,
`rulePower` proves that after k = 2ᵐ steps only the offsets −k, 0, k
contribute, with coincident sites combined by XOR. The proof shifts the
origin by one cell per step.

`BinaryAlgebra.dream` distributes iterated squaring over a trinomial for
every m. The degree-16 Lucas parity check uses factorials and covers all
153 triples summing to 16. Only the three vertices have odd coefficients.
On cycles of lengths 33 and 35 the proofs check the full parity row and
Hamming weight 3 at k = 1, 2, 4, 8, 16. At k = 16 the integer mass is
43,046,721.

## Chords and Chebyshev polynomials

Supplementary squared chords sum to 4R². For squared full and half chords
d and h, `bisection` proves the equivalence

    (2R² − h)² = R²(4R² − d)   ⇔   R²d = h(4R² − h).

The two coordinates of a quadratic algebra power satisfy the recurrence
Xₙ₊₂ = 2pXₙ₊₁ − q²Xₙ. Their norm gives the homogeneous Pell identity
for all integers p, q and every n ≥ 1,

    Tq(n)² + (q² − p²) Uq(n−1)² = q^(2n).

Taking q = 1 gives the ordinary Chebyshev identity. A separate theorem
specializes the result to the rational parametrization of the unit circle.

## Reproduce

Run from this directory with the pinned toolchain and Python 3.

```sh
(
  cd lean
  flock /tmp/lean_build.lock lake build
  flock /tmp/lean_build.lock lake env leanchecker --fresh TrotterFrobeniusBattani
)
python3 -I -B verify_trotter_frobenius_battani.py
python3 -I -O -B verify_trotter_frobenius_battani.py
python3 -I -B -W error verify_trotter_frobenius_battani.py
sha256sum -c SHA256SUMS
```

The Python oracle runs a deterministic set of checks (139 at present) using
integers and exact fractions. It multiplies truncated matrix series, tests products through
six factors, powers the cyclic walk matrices, and checks polynomial
coefficients through degree 12 and five rational samples. Each run rewrites
`TROTTER_FROBENIUS_BATTANI_CERT.json` and exits unsuccessfully if any check fails.
