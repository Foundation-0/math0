# Compact Pell and Curve Certificates with Gibbs Barrier

This study has three parts. The first is a Pure-`Init` Lean 4.36.0 proof that verifiers
for succinct certificates are sound. It covers binary quadratic norm equations and genus-0
curves with a conic model, with kernel-checked instances whose integer points have thousands
of bits. The second is an exact-arithmetic certification of the constants in a
logarithmic-gain barrier for the stock Witt/jet-elimination count used in explicit abc
proofs. The third is an exact audit of two explicit abc wrapper witnesses. See
"Scope" below for what is not claimed.

## Contents

### Track A — Squaring-chain certificates for `x² − D·y² = N` (Pure `Init`)

`lean/PellCompactCert.lean` defines a verifier for squaring-chain certificates.
A certificate is a list of steps; each step supplies a new lattice basis `(U, V)`,
a multiplier `β`, a divisor `d > 0`, and the coordinates of `x·y·β / d` in `(U, V)`
for `x, y ∈ {u, v}`. The verifier checks these identities by exact integer
arithmetic and propagates residues modulo `M` through the chain.

**Soundness** (`exists_of_verifyRes`): if all checks pass and the final norm is `N`,
there exist integers `x, y` with `x² − D·y² = N` and `x % M`, `y % M` equal to the
computed residues. The solution itself is never written down — its bit-length can be
exponential in the certificate size.

`lean/PellInstances.lean` contains kernel-checked instances closed by `decide`:

| theorem | D | CF period | solution bits | chain steps | certificate bits |
|---|---|---|---|---|---|
| `pell_1000033_exists` | 1000033 | 1165 | 1997 | 8 | 1134 |
| `pell_100000037_exists` | 100000037 | 2561 | 4380 | 8 | 1714 |

The `_residues` variants also pin `x mod 1000003` and `y mod 1000003`.

### Track A extension — Conic-model certificates for genus-0 curves (Pure `Init`)

`lean/Poly.lean` defines bivariate polynomials over `Int` as lists of
`(coeff, xexp, yexp)` terms, with evaluation, addition, multiplication, power,
composition, and a canonical-form zero test (`combineLikeTerms` + `isZeroPoly`).

`lean/CurveCert.lean` extends the Pell verifier to curves `F(x, y) = 0` that admit
a polynomial conic model. A certificate consists of:

- integer polynomials `G, H, K, q` in variables `(f₁, f₂)`;
- an integer affine map `(f₁, f₂) = (a₁₁X + a₁₂Y + b₁, a₂₁X + a₂₂Y + b₂)`;
- Pell parameters `D, N` and a squaring chain for `X² − D·Y² = N`.

The verifier checks two polynomial identities by symbolic expansion and
canonicalisation:

1. `F(G(f₁,f₂), H(f₁,f₂)) = q(f₁,f₂) · K(f₁,f₂)`;
2. `q(a₁₁X+a₁₂Y+b₁, a₂₁X+a₂₂Y+b₂) = X² − D·Y² − N`;

and runs the squaring-chain verifier for `X² − D·Y² = N`.

**Soundness** (`exists_curve_point_of_verify`): if all checks pass, there exist
integers `x, y` with `F(x, y) = 0`. The proof is pure algebra: the squaring chain
yields `X, Y` with `X² − D·Y² = N`; identity 2 gives `q(f₁,f₂) = 0` at the affine
image; identity 1 then gives `F(G(f₁,f₂), H(f₁,f₂)) = 0`.

`lean/CurveInstances.lean` contains two kernel-checked instances from the class that
`CURVES_SHORT_CERTIFICATES.md` (PR #211) leaves open: irreducible genus-0 curves of
degree > 2 with two conjugate real-quadratic places at infinity. Both are
`F = (x − y^k)² − D·y² + 1`, i.e. the conic `X² − D·Y² = −1` pulled back along the
plane automorphism `(x, y) ↦ (x − y^k, y)`. The continued-fraction period of `√D` is
odd, so every integer point has `|y| ≥ η_Y`, the `Y`-part of the fundamental unit.
No integer point can be written down in fewer bits than the table shows.

| theorem | `F` | deg | min `|y|` over all integer points | point certified | chain steps |
|---|---|---|---|---|---|
| `curve_deg4_1000033_exists` | `(x−y²)² − 1000033y² + 1` | 4 | 1987 bits | 3974 bits | 8 |
| `curve_deg6_100000037_exists` | `(x−y³)² − 100000037y² + 1` | 6 | 4366 bits | 13098 bits | 8 |

`scripts/trackA_curve_cert.py` checks, in exact arithmetic, that `deg F = 2k`, that
`F = q(x − y^k, y)` and `q = F(x + y^k, y)`, which makes the map between integer points a
bijection, that the period is odd, and that `η` is the unique norm `−1` convergent in
the first period. It also runs small smoke tests and tampering tests.

### Scope: what is and is not proved

- **Proved in Lean (soundness).** If the verifier accepts, an integer point exists, with
  the stated residues in the Pell case. This holds for every certificate, including
  ones not produced by our prover.
- **Not proved in Lean (completeness and size).** The prover and the size bound
  `O((log D + log|N|)²)` bits for the Pell chain are classical: Lagarias 1979, and
  Buchmann–Thiel–Williams 1995 for compact representations. Here they are only checked
  empirically: 33 instances, at most 10 steps, at most 1530 bits.
- **Open: `CURVE-ℤ ∈ NP` is not closed by this study.** For a general genus-0 curve with
  two conjugate real-quadratic places at infinity, a conic model `G, H, K, q` with
  coefficients of size polynomial in the input is not yet known to exist ("Lemma R").
  The verifier is sound for any such model. The instances above have models of
  constant size because they come from plane automorphisms.

### Track B — Gibbs barrier for the stock Witt count

`scripts/trackB_gibbs_barrier.py` certifies in exact rational arithmetic:

1. **Witt translation is filtered, not graded.** Mod `p`, the Witt coordinate
   `(1+x)₁` has terms of weight `< p` for `p ∈ {2,3,5,7}`.
2. **F_p kernel tomography.** For the two-centre vanishing system (centres 0 and 1),
   the true kernel appears at `T = 4g/3` for `m = 1` (vs `≈ √2·g` from the plain
   dimension count). With the `k < 0` pole charts included, `T/g` stays at `≈ √2`.
   These are small sizes (`g ≤ 36`, `m ≤ 3`). They show where the cost sits, not
   asymptotic laws.
3. **The union bound is tight.** For the Gibbs measure on Witt monomials, the exact
   tail probability satisfies `1 − (1 − q^(c+P))^m ≤ Pr[U ≥ c] ≤ m·q^c` (Rényi
   sandwich). The sandwich follows from Rényi's coupling and is confirmed in 720 exact
   rational cases. So the union bound `m·q^c` is tight up to a constant factor, and no
   tail bound of the form `exp(−βg)·poly(log m)` can hold.
4. **Logarithmic-gain barrier.** Any parametrisation satisfying the stock count
   inequality has `(t−g)/g ≥ κ/(H_m + κ)` with `κ ≥ 0.6654` (stock `B = 512p^m`)
   or `κ ≥ 0.3327` (any `B ≥ p^m`). So inside this count, for any re-parametrisation
   and any sharper tail bound, the Witt length `m` must be exponential in `1/ε`. The
   proof is a short paper argument (1-Lipschitz `E`, Rényi coupling, Jensen). The script
   certifies its constants with rigorous rational bounds on `exp` and `ln`. It is not
   formalised in Lean, and it says nothing about elimination schemes outside the stock
   count.

### Track C — Explicit abc witness audit

`scripts/trackC_witness_check.py` verifies in exact integer arithmetic that the
`projective_abc_of_Bexp` wrapper admits witnesses:

| n | witness (l, r, B_exp) | E | upstream E | log₂ D shrink |
|---|---|---|---|---|
| 2 | (13, 1191, 43) | **86** | 113 | 2²⁷ |
| 5 | (24, 4235, 67) | **110** | 149 | 2³⁹ |

Both witnesses are tight: `E−1`, `B−1`, `r−1` all fail, and `E` is optimal over
the wrapper. This is an exact audit of the wrapper's numeric hypotheses only. No Lean
instance `abc_log_le_n2` is added here, and the `exp`-form bridge to
`AbcExplicitShape 2 ((2:ℝ)^2^86)` is not proved here.

## Verification

All Lean code compiles with `-DwarningAsError=true`, zero `sorry`, zero custom
`axiom`, zero `native_decide`, zero `partial`. All public theorems depend only on
`[propext, Classical.choice, Quot.sound]`. 32 theorems in total, 11 of them audited by
`lean/CheckAxioms.lean`.

```
lake build                                    # 19 jobs, OK
lake env leanchecker -v Poly PellCompactCert PellInstances CurveCert CurveInstances CheckAxioms   # rc=0
lake env leanchecker --fresh CurveInstances   # rc=0
lake env leanchecker --fresh PellInstances    # rc=0
```

All Python scripts use exact integer/`Fraction` arithmetic only (0 `float`,
0 bare `assert`), verified by AST audit and 3-mode byte-identical output
(`-I -B`, `-I -O -B`, `-I -B -W error`):

```
cd scripts && bash audit_r4.sh
```

Totals: 48 (curve cert) + 171 (Pell cert) + 1441 (Gibbs barrier) + 128 (witness)
= **1788 exact checks, 0 failures**. The emitters `scripts/trackA_emit_pell_instances.py`
and `scripts/trackA_emit_curve_instances.py` regenerate `lean/PellInstances.lean` and
`lean/CurveInstances.lean` byte for byte:

```
python3 -I -B scripts/trackA_emit_pell_instances.py scripts lean/PellInstances.lean
python3 -I -B scripts/trackA_emit_curve_instances.py scripts lean/CurveInstances.lean
```

See `VERIFICATION_RECEIPT.md` for full receipts.
