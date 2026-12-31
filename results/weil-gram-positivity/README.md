# Weil Gram matrices and moment bounds

This Lean 4.36.0 package shows how a test for the size of polynomial roots can miss a failure. It gives exact examples for readers studying point counts over finite fields. The proofs use only Lean's `Init` library.

Run from this directory with the pinned toolchain.

```sh
lake build
lake env leanchecker --fresh WeilGramPositivity
lake env lean AxiomAudit.lean
```

## A quartic that passes three tests

Write `S₀` for the degree and `Sₙ` for the sum of the nth powers of the roots. For a curve with `Nₙ` points over the field of size `qⁿ`, the trace is `Sₙ = qⁿ + 1 - Nₙ` for positive n. The Gram matrix has entries `q^min(i,j) S_|i-j|`, starting at index zero.

For an elliptic curve the first two rows give the matrix with diagonal entries 2 and 2p and off-diagonal entry a. The vector `(a,-2)` gives `2(4p - a²)`. Thus a nonnegative quadratic form implies the Hasse bound. The geometric proof of nonnegativity lies outside this package.

`WeilGram.lean` computes the traces for `1 - aT + bT² - qaT³ + q²T⁴`. At `(q,a,b) = (3,2,0)` the first three leading determinants are 4, 44 and 1344. Completing squares proves strict positivity on those coordinates. The full determinant is -84672. Eliminating the leading block leaves a final coefficient of -63, and `(-4,0,0,1)` gives -36.

This example concerns a polynomial. For a positive example, squaring the roots of `X⁴ + 2X² + 9` gives `(X² + 2X + 9)²`. At `(9,-4,22)` all 15 nonempty principal minors are nonnegative. The form is a sum of two independent squares with weights 4 and 32.

## Why the degree matters

A polynomial is pure here if every root has squared modulus q. In `MomentCutoffObstruction.lean` the polynomials `X^(2m) - cX^m + q^m` have zero power sums through index `m-1`. Newton's recurrence gives `Sₘ = mc`. For any integer q at least one and m at least two, setting c to zero gives a pure polynomial. Setting `c = 2q^m + 1` gives a real root greater than q.

`no_fixed_cutoff` allows a test to see the degree, the first K sums and the whole leading block of size K+1. For m greater than K the two inputs agree. The minor on indices 0 and m has value `m²(4q^m - c²)` and changes sign. The obstruction applies to reciprocal polynomials of unbounded degree. It leaves open which of them come from curves.

The proof represents complex numbers by coordinate pairs over a complete ordered field. It derives positive nth roots from the least upper bound property. The integer sign and matrix calculations need no completeness assumption.

## Counting points on the circle

`CircleZeta.lean` counts pairs with `x² + y² = 1`. In odd characteristic the slope `y/(1+x)` accounts for every point except `(-1,0)`. At most two slopes satisfy `1+t² = 0`. A quarter turn groups the points in fours, so the field size modulo four determines how many slopes to omit.

For a prime p, the count is p minus one at residue 1, p plus one at residue 3, and two at p = 2. For a supplied field of size `p^n` the count is `p^n - χ(p)^n`, where χ is the character modulo four with values 0, 1, 0, -1 on residues 0, 1, 2, 3.

`local_zeta` checks the coefficients of the logarithmic derivative for the local factor `(1 - χ(p)T)/(1 - pT)`. Substituting `T = p^(-s)` in the Euler product gives `ζ(s-1)/L(s,χ)`. The L-function is in the denominator, so its zeros on the critical line give poles of the circle zeta function. This analytic interpretation is outside the Lean proof.

## How much mass lies at simple or double zeros?

`SimpleOrDoubleSlack.lean` takes one multiplicity m per distinct zero. N sums the multiplicities, L sums those at most two and M₂ sums their squares. Each double contributes two to L. The exact excess `2L - 3N + M₂` is two per double plus `m(m-3)` for each m at least four.

For positive N, `M₂/N ≤ c` gives `L/N ≥ (3-c)/2`. At `c = 1651/1250`, a list of 6297 singles and 401 triples attains `2099/2500`. This is sharp given that moment bound alone.

## Dependent congruences

`PadicAdditivityObstruction.lean` evaluates quadratics at `0,p,2p`. Taking differences gives diagonal entries `1,p,2p²`. For odd primes the image has index p² modulo p and p³ modulo p². Adding the three pairwise exponents gives 3 at both depths. Modulo p the first two equalities already imply the third.
