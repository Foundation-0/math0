# Matrix-Sign Weight Duality, Chromatic-7 Discrete Stokes, Two-Photon Lindblad Splitting, and Power Digit-Sum Torus Obstructions

This standalone study formalizes 123 theorems in `Init`-only Lean 4.37.1 alongside an independent Python verifier. It gives machine-checked proofs for discrete chromatic topology, odd-degree matrix-sign polynomials, open two-photon quantum dynamics, masked diffusion decoding, and base-`B` power digit sums without Mathlib or floating-point arithmetic.

## Contents

- `MatrixSignDualityChrom7LindbladCore.lean`: 123 public theorems in `Init`-only Lean 4.37.1 (12 polynomial and integer core lemmas, 19 Pillar 1, 17 Pillar 2, 19 Pillar 3, and 56 Pillar 4; zero Mathlib, zero `Std`, zero `sorry`, zero `native_decide`, zero `ofReduceBool`, and zero `set_option` overrides).

- `check_axioms.lean`: `#print axioms` audit covering all 123 public theorems (21 zero-axiom, 7 `[propext]`, 1 `[propext, Classical.choice]`, 94 `[propext, Classical.choice, Quot.sound]`, and zero custom or compiler axioms).

- `verify_matrix_sign_duality_chrom7_lindblad.py`: self-contained Python 3 standard-library verifier using `int` and `fractions.Fraction` across all four pillars (zero floats and zero bare `assert` statements).

- `SHA256SUMS.txt`: SHA-256 manifest sealing the four study files.

## Certified Results

| Section | Certified theorems and witnesses |
|---|---|
| Polynomial and integer core (12 theorems) | Exact `List Int` polynomial evaluation (`evalPoly`), trailing-zero trimming, addition, scaling, subtraction, multiplication, positivity from nonnegative coefficients, and elementary integer square inequalities. |
| Pillar 1: Chromatic-7 Part VI Discrete Stokes, `m = 3` color barrier, and parity laws (19 theorems) | Proves the `Z` and `F_2` Square Rule (`D = 0`) for all 72 contact-consistent 3-color product squares, quantized opposite-spoke defects (`D^2 = 4`), transposition symmetry and reversal antisymmetry, and universal Discrete Stokes on open and closed walks. Proves universally that four-color cancellation fails (plus all 64 orientations at `m = 4`), proves the arithmetic implication for odd midpoint q and 2q=-A, yielding `A = 2 (mod 4)` paired with an `n = 12, m = 2` even-winding witness (`A = 4`), and proves involution sharpness against three-spoke collapse. |
| Pillar 2: Universal odd-degree matrix-sign weight duality and `Z[d]` Budnitz proof (17 theorems) | Proves universally at every odd degree `2n - 3 >= 3` (`n >= 3`) that equal weights violate equioscillation (`|r(x_{n-1})| > |r(x_n)|`), gives the exact ratios `64/7, 231/16, 10725/512, 230945/8192` for `n = 3..6`, and proves conditional equality of r_j and r_k under the assumed product equations and W>0, not existence of weights or KKT conditions. Formalizes the symbolic `Z[d]` factorization `27 B C^2 - 4 A^3 = 135 (d - 1)^2 (d + 1) R(d)` with `R(d) > 0` for all `d >= 0`, the `k = 3` odd degree 5 ceiling, and Lebesgue moment dominance at `d in {0, 1/4, 1/2, 3/4}`. |
| Pillar 3: Atomless `chi^(2)` two-photon Lindblad ellipse, McDiffuSE, and MTPC (19 theorems) | Proves column-0 coherence jump annihilation (the displayed aMatSq stores squared entries, preserving the zero pattern) (`a rho a^dag = 0, b rho b^dag = 0`), the splitting ellipse `4 k_1^2 + k_2^2 < 16 g^2` (`4x` fundamental-mode penalty), strict separation past the second-order exceptional point, universal cooperativity failure (`C = 2 M`), and the squared Safavi-Naeini brackets. Proves the 3-slot McDiffuSE confidence trap (`15/26 > 14/26 > 12/26`) and universal PUCT `Omega(1/c^2)` lower bound with thresholds `16, 6, 3, 1`. Proves list Cauchy-Schwarz, the universal `n = 2` rank-`r` CP speculative ceiling `alpha <= (r / R)^(1/2)`, Holder tightness witnesses, and one-component grid maximum and a two-component witness 9/16; the Python two-component step-1/8 grid search is finite, not a CP-2 upper bound. |
| Pillar 4: Universal base-`B` digit-sum-4 obstructions and prime torus closures (56 theorems) | Proves `s_B(n) = n (mod B - 1)`, the universal refutation `s_B(n^k) != 4` for all `B = 1 (mod 8)` and `k >= 3`, parametric sharpness at `B = n^k - 3`, mod-9 dichotomy, and mod-32 branch-2 closure. Proves Fermat's Little Theorem (via Freshman's Dream), the Euler-Fermat `q`-th power criterion, and universal 5-adic valuation descent inside `Init` alone. Proves unconditionally `s_10(n^5) != 4` (`P = {41, 271}`) and `s_10(n^83) != 4` (`p = 4649`), closes the `q = 1069` single-prime torus (`p = 62003, M = 29, 4495` triples), proves universal `p = 3 (mod 4)` survival for `(0, 0, 0)` alongside finite Lean witnesses on supplied lists and repunit identities; Python factors and checks M=1..23 and M=24 only, checks integer inequalities on supplied interval constants; Python computes intervals, but Lean neither establishes logarithm bounds nor states K_0(10)=7725, and proves the universal `a >= q c` inequality. |

## How to Replay

Run the Python verifier across all three isolated interpreter modes. All three runs exit 0 with empty stderr, byte-identical stdout SHA-256 `dabfd129e3a94a9adb35129073ed53e2bbc3d6053751e7d8c3bc00e19e03e8af`, and payload SHA-256 `9e76a65d98e0b706beb420cfc736c8b84164617ddefc141042356e12d11d277d`:

```bash
python3 -I -B verify_matrix_sign_duality_chrom7_lindblad.py > out_ib.json
python3 -I -O -B verify_matrix_sign_duality_chrom7_lindblad.py > out_iob.json
python3 -I -B -W error verify_matrix_sign_duality_chrom7_lindblad.py > out_ibwe.json
sha256sum out_ib.json out_iob.json out_ibwe.json
```

Compile `MatrixSignDualityChrom7LindbladCore.lean` with warnings treated as errors, run the fresh kernel checker, verify all axioms, and check the manifest:

```bash
TMPD="$(mktemp -d)"
lean -M 2048 -j 1 -DwarningAsError=true -o "$TMPD/MatrixSignDualityChrom7LindbladCore.olean" MatrixSignDualityChrom7LindbladCore.lean
LEAN_PATH="$TMPD:$(lean --print-libdir)" leanchecker --fresh MatrixSignDualityChrom7LindbladCore
LEAN_PATH="$TMPD:$(lean --print-libdir)" lean -M 2048 -j 1 -DwarningAsError=true check_axioms.lean
rm -f "$TMPD/MatrixSignDualityChrom7LindbladCore.olean" && rmdir "$TMPD"
sha256sum -c SHA256SUMS.txt
```

## Scope Limits

This module certifies finite combinatorial, exact polynomial, rational-interval, and elementary number-theoretic theorems inside `Init`-only Lean 4.37.1. Continuous topological Borsuk-Ulam theorems, infinite-dimensional Lindblad semigroups, transcendental Baker-Wustholz linear forms in logarithms, and prime-exponent torus sieves for arbitrary `q` beyond the certified cases remain outside this standalone file.

## Antecedents and scope of attribution

The source names Part VI, Lemma 41.3/41.4, Fig. 31, Sea/ProductCocycle.lean, Budnitz Theorems 1/2, McDiffuSE, MTPC, Safavi-Naeini's blog numbers and Logvinovich Problems 02/03 line 179 are inherited identifiers, not verified citations. No version, URL or exact source was supplied, so the correspondence and priority are unestablished. Treat this as a formalization of the displayed statements, not certified corrections or novelty relative to those sources. The uncached transitive audit was author-reported and was not replayed independently.
