# Delta = 2 Segre-tangent reachability

A tensor E with integer entries is Delta = 2 reachable at a prime p when two
rank-one tensors x1 = u1*v1*w1 and x2 = u2*v2*w2 satisfy x1 + x2 = p*E
(mod p^2) entrywise. This package proves, for every prime p and all
dimensions, that E is reachable if and only if E mod p lies in the secant
set sigma_2 or in the Zariski tangent set Tan of the Segre variety.

Here sigma_2 is the set of sums of two rank-one tensors mod p. The package
also computes the exact censuses that confirm the proof and applies the
criterion to seven binary matrix-multiplication schemes.

## Contents

- `lean/`: the formal proof. 10 modules, 27 theorems, Lean 4.37.1, Init
  only. No Mathlib, no custom axioms, no `sorry`.

- `lean/`: `lake build --wfail` and `leanchecker --fresh` both pass, and
  every theorem uses only the standard axioms propext, Classical.choice,
  Quot.sound. Clean logs: `lean/lake-build.log`, `lean/leanchecker.log`.

- `src/solver.py`: exact censuses and scheme analysis, tuple based.

- `src/verify_independent.py`: independent re-derivation of every number,
  bitmask based, sharing no code with the solver.

- `data/seeds/`: seven binary matrix-multiplication schemes (4x4x4 with
  R = 47 and 4x4x5 with R = 60 rank-one terms).

- `results/`: the two JSON receipts. `reproduce.sh`: regenerates both
  receipts in three interpreter flag modes and rebuilds the Lean library.

## Main theorem

`delta2_mod_p2_iff_secant_or_tangent`: for any prime p and any tensor E,
Reach(p, E) holds if and only if Sigma2(p, E) or Tan(p, E). The mod-4 form
`delta2_mod4_iff_secant_or_tangent` states the same for Bool tensors, and
`delta2_exact_iff` gives the exact integer equation x1 + x2 = 2*EZ with
EZ mod 2 = E.

## Closed-form criteria

For a 2x2x2 core T the pencil form q(s,t) = qA*s^2 + qB*s*t + qC*t^2 decides
membership, where qA, qB, qC are built from the 2x2 minors of the frontal
slices of T.

- Odd prime p: T lies outside sigma_2 union Tan iff Cayley's
  hyperdeterminant is a non-square mod p (`isotropic_iff_cayley_square`).
  Over F_3, `not_secTan_three_iff` says the excluded tensors are exactly
  those with cayley(T) = 2 mod 3.

- p = 2: T lies outside iff all three pencil coefficients are odd
  (`not_secTan_two_iff`). Cayley's hyperdeterminant mod 2 is not a
  criterion: it is odd on 120 of the 256 tensors while only 12 are
  excluded, and the rank-2 diagonal tensor has hyperdeterminant 1 while
  lying inside sigma_2 (`cayley_mod2_not_criterion`).

- All dimensions: when all three flattening ranks of E mod p are at most 2,
  any 2x2x2 Tucker core T of E decides reachability of E through the pencil
  form of T (`reach_iff_core_isotropic`, `reach_iff_core_cayley_square`,
  `reach4_iff_core`).

- Flattening ranks at most 2 are necessary (`secTan_flat1`, `secTan_flat2`,
  `secTan_flat3`) but not sufficient.

## Exact censuses

Computed two independent ways; the solver and the verifier agree on every
field.

| census | total | rank-1 | sigma_2 | Tan | union | reach | excluded |
|---|---|---|---|---|---|---|---|
| F_2, 2x2x2 | 256 | 28 | 190 | 136 | 244 | 244 | 12 |
| F_3, 2x2x2 | 6561 | 129 | 4161 | 2241 | 5697 | 5697 | 864 |
| F_2, 2x2x3 | 4096 | 64 | 1114 | 736 | 1492 | 1492 | 2604 |

Direct mod-p^2 reachability equals sigma_2 union Tan in all three censuses.
Over F_2 the 12 excluded 2x2x2 tensors are those with all three pencil
coefficients odd; over F_3 the 864 excluded tensors are those whose
hyperdeterminant is a non-square.

## Scheme analysis

For each binary scheme the defect b = (F - T)/2 mod 2 is reduced modulo the
scheme tangent space, the span of all partial tensors e_i*v_r*w_r,
u_r*e_j*w_r, u_r*v_r*e_k.

The reduction is canonical: the tangent basis is kept in fully reduced
echelon form with lowest-bit pivots, so each coset has a unique
representative with all pivot columns cleared. Both programs implement this
definition independently and agree on every field.

| scheme | R | defect weight | tangent rank | reduced weight | reduced flattening ranks | in secTan |
|---|---|---|---|---|---|---|
| atgl | 47 | 1010 | 2117 | 34 | 5, 7, 7 | no |
| c3 | 47 | 1298 | 2117 | 74 | 5, 8, 13 | no |
| f444 | 47 | 396 | 2117 | 12 | 3, 3, 5 | no |
| optf444 | 47 | 640 | 2117 | 24 | 3, 4, 6 | no |
| path47 | 47 | 396 | 2117 | 87 | 3, 11, 8 | no |
| f445 | 60 | 1743 | 3163 | 143 | 7, 18, 14 | no |
| optf445 | 60 | 997 | 3158 | 105 | 5, 8, 13 | no |

Every canonical reduced defect has a flattening rank above 2 in at least one
mode, so that representative lies outside sigma_2 union Tan by the proved
necessary condition.

The receipt field `reduced_in_secTan` reports this check on the canonical
representative only. Deciding whether some other member of the defect coset
lies inside sigma_2 union Tan requires extracting a 2x2x2 core and applying
`reach_iff_core_isotropic`, which these receipts do not do.

## Reproduce

    ./reproduce.sh

or manually:

    python3 -I -B src/solver.py data/seeds > results/solver_receipt.json
    python3 -I -B src/verify_independent.py data/seeds > results/verifier_receipt.json
    cd lean && lake build --wfail

Both Python programs print byte-identical output under `-I -B`, `-I -O -B`
and `-I -B -W error`, exit 0, and contain no bare `assert` statements.
`SHA256SUMS` covers every file in this directory except itself.
