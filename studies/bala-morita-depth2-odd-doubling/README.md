# Morita depth two and odd doubling

Ahraz Arifuddin

Why does 3109 reappear at slope 6? Doubling the odd slope 3 sends its entire
last lower-half bucket to bucket 2. That bucket vanishes modulo 3109.
The first shadow at slope 6 therefore loses its quadratic term and equals
$2631m$. At 3119 its second difference is 655.

At depth two the upper half contributes again. The three sources give
$Q_{3,3109}=2256m^2+2131m$ and $Q_{4,7}=3m^3+3m^2$ in the respective
prime fields. [The derivation](EXPOSITION.md) explains why only the latter
vanishes at $-1$.

## What is checked

* [Morita.lean](lean/Morita.lean) proves carry refinement, weighted sums,
  odd doubling, the width criterion, and polynomial identities with free
  parameters. The sum takes any weights with the stated addition laws.
  Coefficients run from constant term upward. Trailing zeros are retained.
* The kernel computes both decompositions from binomial weights, the degree
  drop and control, the cleared rational identity, duality and Euler and
  harmonic sums for every prime from 5 through 43, and the half-range
  formula through 53. The list length bound for the assembled shadow
  assumes $s\ge2$. At $s=1$ the harmonic cancellation is checked separately.
* The general reduction from the original binomial sum to the three sources
  is a written derivation. The [independent verifier](verify_morita_depth2_and_doubling.py)
  checks it by integer and rational arithmetic, including direct evaluation
  modulo $p^3$ for all slopes below each prime through 23 on the stated
  sample in the code and separate evaluations at 3109. The invariant search
  in the [certificate](MORITA_DEPTH2_DOUBLING_CERT.json) covers only its
  specified finite set of candidates.

## Reproduce

From this directory, check the committed files before regenerating them.

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify_morita_depth2_and_doubling.py
python3 -I -O -B verify_morita_depth2_and_doubling.py
python3 -I -B -W error verify_morita_depth2_and_doubling.py
git diff --exit-code -- MORITA_DEPTH2_DOUBLING_CERT.json SHA256SUMS
cd lean
lake build
lake env lean VerifyAxioms.lean
lake env leanchecker --fresh Morita
```

The verifier uses the Python standard library and runs 92,777 checks.
The Lean project pins 4.36.0 and imports only Init. Each theorem in
[the audit](lean/VerifyAxioms.lean) should report no dependencies on axioms.
