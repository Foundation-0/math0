<!-- SPDX-License-Identifier: Apache-2.0 -->
# Sum-vs-OR Circuit Gap & Ulas Stern Polynomial Refutation (Pure-`Init` Lean `4.36.0`)

Two standalone, zero-import Lean `4.36.0` formalizations (`331` public theorems total; zero Mathlib, zero `sorry`, zero `native_decide`, zero `Classical.choice`) paired with exact integer/rational Python verifiers (`int` and `fractions.Fraction` only).

## Mathematical Scope

### 1. `SumOrGap.lean` (`204` theorems): Disproof of Find et al. (`arXiv:1304.0513`) Question 1
- **Kronecker & `SUM`-rank foundations:** Formalizes Boolean matrices `Mat`, Kronecker products `kron`, $K_{2,2}$-freeness `IsK22Free`, disjoint rectangle partitions `IsRectPartition`, and block-diagonal `SUM`-rank additivity ($\mathrm{rank}_{\mathrm{SUM}}(I_N \otimes B) = N \cdot \mathrm{rank}_{\mathrm{SUM}}(B)$).
- **Watson $5 \times 5$ matrix ($B$):** Certifies $K_{2,2}$-freeness of the top $4 \times 5$ $K_4 \setminus \{(2,3)\}$ incidence submatrix `watsonT` ($\det = 2$) and rules out any $4$-rectangle disjoint partition via fraction-free integer Gaussian elimination (`watsonB_no_4_partition`), establishing $\mathrm{rank}_{\mathrm{SUM}}(B) = 5$.
- **Tighter $24$-rectangle partition (`|P|+|Q| = 154 < 157`):** Exhibits an explicit $24$-rectangle disjoint partition `watsonBB_rects24` of $B \otimes B$ with row-side weight $|P| = 89$, column-side weight $|Q| = 65$, and total gate-to-gate overhead $|P| + |Q| = 154$ (`watsonBB_partition24`, `watsonBB_PQ_sum`), cutting per-block wire overhead by $3$ wires per $N$ relative to the $157$-wire construction.
- **Projective plane `PG(2, q)` & universal separation (`∀` prime $q \ge 154$):** Constructs `pg2Mat p` of order $N = q^2 + q + 1$ with weight $(q+1)(q^2+q+1)$ and certifies $K_{2,2}$-freeness via Lagrange's triple-product identity mod $p$; proves the `cylinder_cut_lower_bound` and constructive `threeLayerDAG` upper bound across strict cancellation-free `SumCircuit` DAGs (`find_q1_unequal_disproof`, `find_q1_equal_size_disproof`).
- **Smallest prime witness ($q = 157$, $N = 24{,}807$, $|H_{157}| = 3{,}919{,}506$):** Certifies `97,888,422 < 97,962,843 (157-ref) < 97,987,650` (gap `99,228 = 4N`) in the unequal regime and `2,428,318,084,554 < 2,430,164,246,301 < 2,430,779,633,550` (gap `2,461,548,996 = 4N^2`) in the equal-size regime, with sharp threshold checks at $q = 153$ vs. $154$ and $q = 156$ vs. $157$.

### 2. `UlasStern18.lean` (`127` theorems): Unconditional $k = 18$ Refutation of Ulas (`arXiv:1909.10844`) Conjecture 4.2
- Formalizes exact cross-product rationals `RatQ`, Stern's polynomial recurrence `sternB`, $2 \times 2$ run-length transfer matrices (`M0Pow`, `M1Pow`), and the binary-run index decomposition of $p_{k,n} = 2^{2n+k} - 3 \cdot 2^{n+k-1} + 2^k - 3$.
- Specializes to $k = 18$ at $t_A = -4/5 < t_B = -2/3$, combining constructive tail dominance for all $n \ge 12$ (`quad_lt_of_ge_11`) with finite exact checks on $n = 4\dots 11$ to prove `ulas_k18_nonmonotone_all_ge_4` ($\forall n \ge 4,\; B_{p_{18,n}}(-2/3) < B_{p_{18,n}}(-4/5)$) and `ulas_k18_not_eventually_increasing`, alongside the sharp sign reversal at $n = 3$ (`ulas_k18_n3_sharp_threshold`).

## Scope Boundaries

- `SumOrGap.lean` proves constant-factor refutations of Find et al. Question 1 (ratio $1973/1975$ at $q = 157$, approaching $24/25$ in `asymptotic_squeeze_24_25`) over strict cancellation-free `SumCircuit` DAGs for primes $q \ge 154$; prime powers $q = p^e$ ($e \ge 2$) are unneeded for the minimal prime crossover $q = 157$, and the main $\mathrm{gap}_{\mathrm{SUM/OR}}(n) = n^{1-o(1)}$ conjecture remains open.
- `UlasStern18.lean` refutes eventual monotonicity of $B_{p_{18,n}}(t)$ on $[-1, 0]$ at $k = 18$ for all $n \ge 4$; the root-counting half of Ulas Conjecture 4.2 is outside its scope.
- `VerifyAxioms.lean` audits all `331/331` public theorems (`0` private theorems): `27` depend on `[]`, `118` on `[propext]`, and `186` on `[propext, Quot.sound]`, with zero `Classical.choice`, `sorryAx`, `Lean.ofReduceBool`, or custom axioms.

## Verification

```bash
lake build
lake env lean VerifyAxioms.lean
lake env leanchecker --fresh SumOrGap
lake env leanchecker --fresh UlasStern18
lake env leanchecker --fresh VerifyAxioms

PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_sum_or_gap.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_ulas_stern18.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_lean_axioms_coverage.py --live-lean
```
