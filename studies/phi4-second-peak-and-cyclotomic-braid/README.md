# Phi_4 Second Peak, All-Rank CRT Lift, Phi_6 Braid, and Henriksson Degeneration

Exact finite verification and Pure-`Init` Lean 4 formalization for four linked
exact-arithmetic statements around the second Davenport peak and its
cyclotomic/CRT neighbors.

## Mathematical objects

For an integer modulus `n >= 2`, rank `R >= 1`, and a primitive vector
`c in (Z/nZ)^(R+1)`, write

- `||x||_n = min(x mod n, n - (x mod n))` for the centered residue norm;
- `lambda_inf(c; n) = min_{1 <= j < n} max_i ||j c_i||_n`;
- `mu(n, R, R+1) = max_{primitive c} lambda_inf(c; n)`.

The four statements are:

1. **Rank-2 Phi_4 second peak.**  For `m >= 2`, put
   `n = m Phi_4(m) = m(m^2 + 1) = m^3 + m` with `Phi_4(m) = m^2 + 1`.
   The geometric triple `(1, m, m^2)` attains `lambda_inf = m^2`; the
   Minkowski gap identity
   `(m^2 + 1)^3 - n^2 = (m^2 + 1)^2 > 0`
   combines with the Minkowski ceiling `mu(n,2,3)^3 <= n^2` to give
   `mu(m(m^2+1), 2, 3) = m^2` when the lower bound holds.  At `m = 6`,
   `n = 216..222` has exact values `36, 32, 34, 34, 35, 35, 36`: the cliff
   persists on `217..221` and the break at `222 = 6 * 37` restores the peak.

2. **All-rank CRT lift dichotomy.**  For `R >= 2`, `m >= 2`, `1 <= k <= R`,
   let `n = m^k (m^(R+1-k) + 1)` and `g = (1, m, m^2, ..., m^R)`.  The exact
   dichotomy is `lambda_inf(g; n) = m^R` iff `k >= R - 1`; for
   `1 <= k <= R - 2` an explicit smaller multiple breaks `m^R`.  At
   `R = 3, m = 2`, the exact rank-3 table `mu(n,3,4)` for `n = 16..24` is
   `8, 7, 6, 7, 8, 7, 8, 8, 8`: `n = 18` dips to `6`, while the break at
   `n = 20 = m^2(m^2+1)` restores `8`.

3. **Phi_6 cyclotomic braid.**  With `Phi_6(x) = x^2 - x + 1`:
   `m^3 + 1 = (m+1)Phi_6(m)`, `(2m)^3 + 1 = (2m+1)Phi_6(2m)`, and
   `4 Phi_6(m) = (2m-3)(2m+1) + 7`.  Any common divisor of `Phi_6(m)` and
   `Phi_6(2m)` divides `7`; therefore
   `gcd(Phi_6(m), Phi_6(2m)) = 7` iff `m == 5 (mod 7)`, else `1`.
   (Note that `7 | Phi_6(m)` alone occurs for `m == 3 or 5 (mod 7)`; adding
   the `Phi_6(2m)` condition singles out `m == 5 (mod 7)`.)

4. **Henriksson discriminant degeneration.**  For
   `P_t(X) = 1 - tX + tX^24 - X^25`, `Q_t = P_t/(1-X)` is reciprocal of degree
   24 and `Q_t = X^12 h_t(X + 1/X)`.  The bounding quadratic degenerates via
   `(23 t^2 + 25)^2 - 2300 t^2 = (23 t^2 - 25)^2`.  All roots of `h_t` are
   real in `[-2,2]` (equivalently all roots of `P_t` lie on `|X| = 1`) at
   every sampled rational `t in [-1, 25/23]`, and at sampled rational `t`
   outside that interval some root leaves `[-2,2]`.

## Law-4 scope: proved in Lean vs checked computationally

This directory deliberately separates kernel-checked Lean facts from exact
arithmetic checks performed by the Python verifier.

### Kernel-checked in Lean (`lean/*.lean`, Pure `Init`, Lean 4.36.0)

- **Universal algebraic identities** (quantified over `Int`): the Minkowski
  gap identity; the four `Phi_6` identities `m^3+1 = (m+1)Phi_6(m)`,
  `(2m)^3+1 = (2m+1)Phi_6(2m)`, `4 Phi_6(m) = (2m-3)(2m+1)+7`,
  `Phi_6(2m) = 4 Phi_6(m) + 2m - 3`; the divisor lemma
  `d | Phi_6(m) and d | Phi_6(2m) => d | 7`; the Henriksson discriminant
  identity.
- **Concrete kernel-decided instances** (`decide`): exact `lambda_inf` values
  for `m = 2, 3, 4, 5, 6` and the `m = 6, n = 222` witness; finite CRT
  dichotomy cases `R = 2, m = 2,3, k = 1,2` and `R = 3, m = 2, k = 1,2,3`;
  first-break arithmetic; the `Fin 7` residue GCD law; and the homogeneous
  boundary identity at `t = 25/23`.
- **Trivial `rfl` checks** of definitions: `phi4`, `phi6Int`, `powNat` base
  and successor.

There are **34 public theorems** in total: 14 in `Phi4SecondPeak.lean`,
11 in `AllRankCrtLift.lean`, and 9 in `CyclotomicBraidAndHenriksson.lean`.
All 34 are listed in `lean/CheckAxioms.lean`; the output is saved in
`logs/axioms.log`.

### Checked exactly in Python (`scripts/verify_phi4_braid.py`)

The verifier is independent, integer/`Fraction` only, with zero floating
constants, zero `math` imports, and zero bare `assert` statements:

- rank-2 generator `lambda_inf(1,m,m^2; m(m^2+1)) = m^2` for `m = 2..30`;
- exhaustive rank-2 canonical search for `m = 6` (`n = 216..222`) matching
  `36,32,34,34,35,35,36`, plus symmetry validation against full enumeration
  and negative controls;
- exact rank-3 canonical search for `n = 16..24` (`8,7,6,7,8,7,8,8,8`) and
  full all-rank dichotomy checks for `R = 2..6`, `m = 2..6`, `1 <= k <= R`
  (100 CRT cases);
- `Phi_6` identities and gcd law for `m = 1..2000`;
- Henriksson discriminant identity, reciprocal transform checks, and exact
  Sturm root counts on `[-2,2]` at 12 rational samples in `[-1,25/23]` and
  8 outside samples (all 8 outside samples rejected).

**Not formalized in Lean (open/scope boundary):** the universal statement
`forall m >= 2, mu(m(m^2+1),2,3) = m^2` (including the Minkowski ceiling
theorem and the all-`m` lower bound), the all-`R,k` CRT dichotomy theorem,
the universal `Phi_6` gcd law as a single theorem over all `m`, and an
all-`t` Henriksson root-locus theorem.  These are covered here by exact
finite checks or by the universal algebraic identities only.

## Axiom audit

`lake env lean lean/CheckAxioms.lean` (`logs/axioms.log`) reports:

- **20 / 34** public theorems depend on **no axioms**.
- **14 / 34** depend only on standard Lean kernel axioms:
  - 5 on `propext` only;
  - 7 on `Quot.sound` only;
  - 2 on both `propext` and `Quot.sound`.
- **0** use `sorryAx`, custom axioms, `Classical.choice`, `native_decide`, or
  `bv_decide`.

The module headers describe this accurately: Pure `Init`, no external
imports, no `sorry`, no custom axioms; any standard kernel axioms are listed
line by line in `logs/axioms.log`.

## Reproduction

From this directory (with Lean 4.36.0/Lake available):

```sh
lake clean && lake build
lake env lean lean/CheckAxioms.lean
lake env leanchecker -v Phi4SecondPeak AllRankCrtLift CyclotomicBraidAndHenriksson
for m in Phi4SecondPeak AllRankCrtLift CyclotomicBraidAndHenriksson; do
  lake env sh -c "leanchecker --fresh $m"
done
sh scripts/audit_r4.sh
```

`leanchecker --fresh` accepts one module per invocation, so it is run
separately for each of the three modules.  Verification results are recorded
in `VERIFICATION_RECEIPT.md` and `logs/`.

## Files

- `lean/Phi4SecondPeak.lean`, `lean/AllRankCrtLift.lean`,
  `lean/CyclotomicBraidAndHenriksson.lean`, `lean/CheckAxioms.lean`
- `scripts/verify_phi4_braid.py`, `scripts/audit_r4.sh`
- `logs/lean_build.log`, `logs/axioms.log`, `logs/leanchecker.log`,
  `logs/verify_r4.log`
- `lakefile.toml` (sets `srcDir = "lean"` for each library),
  `lean-toolchain`, `lake-manifest.json`
