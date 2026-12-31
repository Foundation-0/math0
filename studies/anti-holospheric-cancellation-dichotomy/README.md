# Inverse charts, information loss and quadratic structure

This library distinguishes three questions. Can a specified observation be reconstructed? Where is the proposed inverse defined? Which metric or statistic is part of the data to be preserved?

The entry points are `Cancellation.recovery` and `Cancellation.dichotomy`. The former proves the fiber criterion for recovery on the image. The latter collects algebraic results over the rationals. Each `Bijection` includes both round trips and both domain checks. Arithmetic is total in the language, so an expression containing division must be used with its stated domain. At singularities the claims concern nonexistence of solutions of denominator-cleared equations.

## Contents

| Module under `Cancellation` | What is proved |
|---|---|
| `Chart` | For the specified matrix operations, the equation \(Y(I+X)=I-X\) has a solution exactly when the denominator determinant is nonzero. The solution is unique and the inverse uses the same formula. |
| `M2`, `M3` | Concrete rational matrices, multiplication, determinant, transpose and adjugate. Every law of the abstract argument is proved. Skew matrices correspond exactly to proper rotations with invertible \(I+U\). Each module exhibits an excluded half-turn. |
| `Scalar` | Rational circle chart and Gaussian rational disk to half-plane correspondence. Admittance excludes \(-1\), impedance excludes \(+1\). The two values are reciprocal on their common domain. |
| `Simplex` | Coordinate squaring on the nonnegative unit orthant in arbitrary finite dimension. The image comprises distributions with coordinatewise roots. A square-root hypothesis gives the entire simplex. The binary midpoint is a rational counterexample without that hypothesis. Convexity refers to probability coordinates. |
| `Dual` | Fisher pullback, inverse Hessian, path-independent dual transport, Legendre and reversed Bregman identities. The potential formulas take supplied log values. Nonnegativity uses a stated scalar supporting inequality. |
| `Order` | Separation of a concrete oblique cone by all normalized positive linear functionals, a diagonal obstruction, and the strong triangle inequality for rational inputs at every prime. Primality is expressed through divisibility. |
| `Quadratic` | On finite rational coordinate spaces the parallelogram law is equivalent to being the diagonal of a unique symmetric bilinear form. Positivity of the diagonal is a separate condition. Weighted variance satisfies this law and agrees with the centered formula for unit total weight. |

The claims do not include an analytic construction of logarithms or real square roots, a proof that a coordinate change erases intrinsic metric curvature, or tensor-semiring separation in full generality.

## Reproduction

The proof package uses Lean 4.36.0 and only `Init` plus local imports, with zero external packages, zero `sorry`, and only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The nine modules contain 82 theorem declarations. Run from this directory.

```sh
set -eu
lake build --wfail
for module in Cancellation.Chart Cancellation.M2 Cancellation.M3 Cancellation.Scalar \
              Cancellation.Simplex Cancellation.Dual Cancellation.Order \
              Cancellation.Quadratic Cancellation
do
  lake env leanchecker -v "$module"
  lake env leanchecker -v --fresh "$module"
done
python3 -I -B scripts/verify_inverse_cancellation_exact.py
```

The arithmetic script performs finite checks independently of the proofs using exact `int` and `fractions.Fraction` values, with no floating point. Repeat it with `-I -O -B` and `-I -B -W error`; all three runs produce identical output.
