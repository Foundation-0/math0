# Occurrence splitting for CNF formulas, cycle polynomials on K3/K4, characteristic-2 identities, CNF-to-directed-Hamiltonian-cycle reduction, and the BSS 4/3 exponent wall

**Package:** Pure-`Init` Lean 4.36.0 (zero Mathlib, zero external packages)<br>
**Modules:** 5 submodules + root umbrella, 268 kernel-checked theorems<br>
**Companion verifier:** exact integer / rational Python script (zero floating-point arithmetic, zero bare assertions)

## Result

This package collects four independent groups of machine-checked lemmas plus a
verified bidirectional reduction from CNF satisfiability to directed
Hamiltonian cycle. It does **not** prove `VP != VNP`, `P != NP`, or an
unconditional BSS lower bound.

- `VPVNP/Bounded3CNF.lean` (97 theorems): minimal commutative-ring interface
  `CRing` with `Int` and `F2` instances; CNF syntax and evaluation; the
  weighted satisfying-assignment polynomial `weightedPoly` over an arbitrary
  commutative ring; Tseitin gate gadgets (`andClauses`, `orClauses`,
  `eqClauses`, `notBothClause`, `unitClause`); and the occurrence-splitting
  construction `splitCNF`. Proved about `splitCNF`:
  `splitCNF_eval_lift`, `splitBodyAux_bound`, `splitCNF_isThreeCNF`,
  `cycleClausesFor_copyConstant`, `splitCNF_sat_iff`,
  `weightedPoly_splitCNF`, `mem_formulaVars_splitCNF_iff`. Not proved: that
  every copy variable of `splitCNF Φ` occurs at most three times.
- `VPVNP/HamiltonianProjection.lean` (97 theorems): directed graph `DGraph`,
  edge weights, `cycleEdges`, `isHamCycle`, `cycleWeight`, `hcPolyOn`, with
  exact symbolic cycle polynomials for the complete directed graphs `K3` and
  `K4`. The second half formalizes a verified bidirectional reduction from CNF
  satisfiability to directed Hamiltonian cycle: `HCVert` (spine / corridor /
  clause vertices), `hcVerts`, `hcEdge`, `cnfToDGraph`,
  `cnfToDGraph_complete` (satisfying assignment yields an explicit
  Hamiltonian cycle `hcCycle`), `cnfToDGraph_sound` (any Hamiltonian cycle
  yields a satisfying assignment via `extractAssign`, `buffer_pred_succ`,
  `dir_step`, `dir_const`, `clause_witness`), `cnfToDGraph_sat_iff` (SAT iff
  exists directed HC), and concrete instances
  `cnfToDGraph_sat_example` / `cnfToDGraph_unsat_example`.
- `VPVNP/Char2Preservation.lean` (47 theorems): ring-homomorphism preservation
  (`RingHom`) of `weightedPoly`, `edgePoly`, `cycleWeight`, `hcPolyOn`; in
  every commutative ring with `1 + 1 = 0`, `-x = x` and the explicit `2×2` and
  `3×3` permanent/determinant polynomials coincide
  (`perm2_eq_det2_of_char2`, `perm3_eq_det3_of_char2`, with `F2`
  specializations); over `Int` they differ on all-ones matrices
  (`exists_perm2_ne_det2_Int`: `2 ≠ 0`; `exists_perm3_ne_det3_Int`: `6 ≠ 0`).
  General characteristic-2 theorem `detList_eq_permList_of_char2` (any size
  `n`); full signed-permutation lists `S3_full`, `S4_full` (checked by
  `decide`); exact `n=3` cycle-cover decompositions `perm3_cycle_cover`,
  `det3_cycle_cover`, `perm3_eq_hcPolyOn_K3`, `det3_eq_hcPolyOn_K3`,
  `det3_eq_hcPolyOn_K3_of_char2`; exact `n=4` zero-diagonal decompositions
  `perm4_eq_hcPolyOn_K4_add`, `det4_eq_neg_hcPolyOn_K4_add`,
  `det4_eq_perm4_of_char2`, `det4_eq_hcPolyOn_K4_add_of_char2`,
  `det4_eq_perm4_F2`.
- `VPVNP/BSSTransferWall.lean` (12 theorems): register-operation path costs
  bounded by `4 * T` (`pathCost_le_four_mul_length`), exclusion-step bound
  `4 * T + 3` (`ec_bound_from_path`), gate-convention bound `3 * r + 2`
  (`gateConventionBound`), and exact rational exponent scaling
  `scale a k = a / k` with strict decrease for `k > 1`
  (`ExponentTransfer.scale_pos`, `scale_lt_self`).
- `VPVNP/BSSExponentWall.lean` (15 theorems): exact-`Rat` eventual inequality
  `c * n^(3Q) + d < (a/2) * n^(4Q)` (`frontier_preservation`), the `4/3`
  specialization (`four_thirds_preservation`), the two-sided obstruction when
  `4Q < 3P` (`no_local_transport_above_four_thirds`), exact constants
  `1 / 1600^2` (`paperExponentConstant`) and its third
  (`bssExponentConstant`), and `1 < 4/3` (`fourThirds_gt_one`).

## Scope table

| Item | Formal status | Exact scope / boundary |
| --- | --- | --- |
| Weighted CNF polynomial and Tseitin gadgets | Proved in Lean | Finite CNF syntax over an abstract commutative ring with explicit `Int` and `F2` instances; no machine-time or asymptotic complexity claim. |
| Occurrence splitting: lifted satisfaction, copy-index range, 3-CNF width | Proved in Lean | `splitCNF_eval_lift`, `splitBodyAux_bound`, `splitCNF_isThreeCNF`. |
| Occurrence splitting: copy-constant converse, `splitCNF_sat_iff`, `weightedPoly_splitCNF` | Proved in Lean | `cycleClausesFor_copyConstant`, `splitCNF_sat_iff`, `weightedPoly_splitCNF`, `mem_formulaVars_splitCNF_iff`. |
| Occurrence splitting: every copy variable occurs at most 3 times | Not proved in Lean | Checked by the Python verifier on 4 finite input formulas only. |
| Directed cycle polynomials on K3/K4 | Proved in Lean | Exact evaluation on supplied cycle lists for `K3`, `K4`, and singleton cycles. |
| CNF → directed Hamiltonian cycle reduction | Proved in Lean | `cnfToDGraph`, `cnfToDGraph_complete`, `cnfToDGraph_sound`, `cnfToDGraph_sat_iff`, concrete SAT/UNSAT examples. No polynomial-size bound on the reduction is formalized. |
| Characteristic-2 identities | Proved in Lean | Ring-homomorphism preservation; `perm = det` for `2×2` and `3×3` in any ring with `1+1=0`; general `detList_eq_permList_of_char2`; `n=3` and `n=4` cycle-cover decompositions. |
| BSS path bound and `4/3` wall | Proved in Lean | Exact rational eventual inequalities and strict exponent gap obstruction; no unconditional circuit lower bound or complexity-class separation is claimed. |
| Companion Python verifier | Empirical check on finite instances | Independent exact `int` / `Fraction` implementation: CNF splitting, `cnfToDGraph` reduction with brute-force DFS Hamiltonian-cycle enumeration on 4 concrete formulas, `n=3`/`n=4` cycle-cover decompositions, characteristic-2 identities, and rational BSS inequalities. Not a proof assistant. |

The package does **not** prove `VP != VNP`, `P != NP`, or an unconditional BSS
lower bound. It proves only the algebraic preservation, path-cost, reduction,
and exact-rational exponent-wall lemmas listed above.

## Verification

```bash
lake build --wfail
for m in VPVNP VPVNP.Bounded3CNF VPVNP.HamiltonianProjection \
         VPVNP.Char2Preservation VPVNP.BSSTransferWall VPVNP.BSSExponentWall; do
  lake env "$HOME/.local/bin/leanchecker" --fresh "$m"
done
PYTHONDONTWRITEBYTECODE=1 python3 -I -B scripts/verify_vpvnp_bss.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B scripts/verify_vpvnp_bss.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error scripts/verify_vpvnp_bss.py
```

All 268 theorems depend only on subsets of
`{propext, Classical.choice, Quot.sound}` (72 use no axioms, 62 use
`[propext]`, 78 use `[propext, Quot.sound]`, and 56 use
`[propext, Classical.choice, Quot.sound]`). `leanchecker --fresh` exits 0 on
all six modules. The Python verifier prints a deterministic report and exits 0
in all three isolated modes with byte-identical standard output.

## Layout

```text
results/vpvnp-3cnf-hc-projection-bss-wall/
├── README.md
├── .gitignore
├── lakefile.toml
├── lean-toolchain
├── lake-manifest.json
├── VPVNP.lean
├── VPVNP/
│   ├── Bounded3CNF.lean
│   ├── HamiltonianProjection.lean
│   ├── Char2Preservation.lean
│   ├── BSSTransferWall.lean
│   └── BSSExponentWall.lean
└── scripts/
    └── verify_vpvnp_bss.py
```
