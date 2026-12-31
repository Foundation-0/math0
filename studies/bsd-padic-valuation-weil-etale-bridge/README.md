# BSD p-adic valuation and Weil–étale bridge

Pure-`Init` Lean 4.36.0 package (zero Mathlib, zero `sorry`, zero custom
axioms) formalizing the exact valuation algebra behind the strong BSD
quotient for ranks `r ≥ 2`, together with an independent exact
integer/`Fraction` verifier.

## Layout

- `pkg/` — the Lean package (`lake build --wfail`; toolchain pinned in
  `pkg/lean-toolchain`):
  - `PadicValuation.lean` — kernel-decidable `p`-adic valuation on `Nat`
    (spec, maximality, multiplicativity under Euclid's property), the
    quotient splitting `q = x + c − 2t`, the parity law `q ≡ c (mod 2)`, the
    Selmer–Sha–torsion rank identity, and the decided arithmetic `v₂`
    exponents `0, 0, 0, −1, 0` of the five tested models.
  - `CasselsTate.lean` — paired elementary divisors `⊕ᵢ(ℤ/p^eᵢ)²`: square
    order, even `p`-rank, the layer readout `b_n = 2·Σ min(eᵢ,n)`, even
    nonincreasing step widths, the plateau criterion, the level-count
    identity, and the sharp two-sided interval `b_n ≤ x_p ≤ b_n + (N−n)·d_n`.
  - `KodairaTamagawa.lean` — Tamagawa options per Kodaira fiber type,
    additive envelopes `c ∣ 12` (`v₂ ≤ 2`, `v₃ ≤ 1`), non-split
    multiplicative `c = gcd(n,2) ∣ 2`, decided component-action counts
    (inversion, Klein four), per-fiber valuation bounds and the compact bound.
  - `MazurTorsion.lean` — the 15 torsion groups, orders dividing `5040`,
    denominator costs bounded by `(8,4,2,2)` at `p = 2,3,5,7`, denominator
    dividing `5040²`.
  - `WeilEtale.lean` — Euclid-style primes, prime-power injectivity, the
    archimedean barrier (no finite Frobenius method over `ℚ`: distinct good
    primes cannot have rational log ratio), slope balance `q^χ·q^d·q^h = q^b`,
    and the characteristic-prime correction `v_{p₀}((2q−1)/q) = −f`.
  - `IsogenyTwist.lean` — isogeny jump identities `v_p(Q'/Q) = 2j − rD − w`,
    the parity law `w + ΔC_p + rD ≡ 0 (mod 2)`, the index interval, kernel
    formula consistency, prime-to-degree vanishing, quadratic-twist
    splitting, and the exact conductor-2454 jump (`v₂(Q'/Q) = −1`, equal Sha
    exponents).
  - `HeightDeterminants.lean` — the rank-2 four-height identity
    `4·det = q(e₁+e₂)q(e₁−e₂) − (q(e₁)−q(e₂))²`, Sylvester positivity
    (`Reg_∞ > 0`) versus decided examples where a `ℚ_p`-valued Gram
    determinant vanishes or is negative, the supersingular Euler-factor
    valuation `−2`, and the discreteness-of-squares comparison criterion.
- `verify_bsd_valuation_bridge.py` — independent exact verifier (integer and
  `Fraction` arithmetic only, zero float literals, zero bare asserts,
  self-auditing source hygiene).  12,461 checks; output byte-identical across
  repeated runs with distinct hash seeds and interpreter modes (see
  `verifier_output.txt`).

## Build and verify

```sh
cd pkg
lake build --wfail
for m in PadicValuation CasselsTate KodairaTamagawa MazurTorsion \
         WeilEtale IsogenyTwist HeightDeterminants; do
  lake env leanchecker -v "$m"
  lake env leanchecker --fresh "$m"
done
cd ..
PYTHONHASHSEED=1 python3 -OO -B verify_bsd_valuation_bridge.py
```

## Scope

These are theorems of integer arithmetic, lists, and decidable finite tables:
the valuation function and its laws, the Cassels–Tate readout combinatorics,
the Kodaira/Mazur tables and their envelopes, the isogeny/twist jump
identities, the function-field determinant-comparison exponent laws, and the
number-theoretic core of the archimedean barrier.  The package does not
construct elliptic curves, the Cassels–Tate pairing itself, or any comparison
of cohomology theories; classical inputs (Cassels–Tate duality, Mazur's
theorem, the Kodaira classification, Schneider/Perrin-Riou) enter as
hypotheses or as decided finite tables, exactly as stated in each module.
