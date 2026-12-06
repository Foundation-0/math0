<!-- SPDX-License-Identifier: Apache-2.0 -->
# Sum-vs-OR Wire Overhead `|P| + |Q| = 148` & `q = 149` Crossover (Pure-`Init` Lean `4.36.0`)

A zero-import, Pure-`Init` Lean `4.36.0` package (`306/306` public theorems reporting literal `[]` empty axioms; zero Mathlib, zero `propext`, zero `Quot.sound`, zero `Classical.choice`, zero `sorry`) paired with an exact-integer Python verifier (`verify_sum_or_gap_tighten.py` and `test_sum_or_gap_tighten.py`).

The core idea is that lowering the 24-rectangle disjoint partition overhead of $B \otimes B$ from `154` (or `157`) down to $|P| + |Q| = 63 + 85 = 148$ shifts the crossover condition $24(q+1) + (|P| + |Q|) < 25(q+1)$ down to $q \ge 148$, and since `148 = 4 * 37` is not a prime power while `149` is prime, the projective-plane separation already triggers at $q = 149$ ($N = 22{,}351$) rather than waiting until $q = 157$ ($N = 24{,}807$).

## Mathematical Scope

1. **Certified 24-Rectangle Disjoint Partition of $B \otimes B$ (`|P| = 63`, `|Q| = 85`, `|P| + |Q| = 148`):**
   - Exhibits `24` disjoint combinatorial rectangles (`Rect` over arbitrary `List Nat` row/column subsets) covering `watsonBB` across all `625` cells (`watsonBB_rects24_valid_partition`: `225` ones covered once, `400` zeros untouched, `0` overlaps) with `watsonBB_rects24_P_weight`, `watsonBB_rects24_Q_weight`, `watsonBB_rects24_PQ_sum`, `watsonBB_rects24_strictly_below_154`, and `watsonBB_rects24_strictly_below_157` (`148 < 154 < 157`).
   - Certifies $\mathrm{rank}_{\mathrm{SUM}}(B) = 5$ on the $5 \times 5$ Watson matrix (`watsonB_rank_sum_eq_5`) via an explicit score-`643` integer dual ruling out every $4$-rectangle disjoint partition (`watsonB_rank_sum_ge_5`) and an explicit $5$-rectangle witness (`watsonB_rank_sum_le_5`).
2. **Universal `PG(2, q)` Construction & Constructive `SumCircuit` Separation (`∀` prime `q >= 148`):**
   - Defines `NatPrime q` (`2 ≤ q ∧ ∀ d : Fin q, 2 ≤ d.val → q % d.val ≠ 0`), constructs `pg2Mat q` of order `pg2Size q = q^2 + q + 1`, and proves symmetry (`pg2Mat_symm`), weight `(q + 1)(q^2 + q + 1)` (`pg2Mat_weight`), and $K_{2,2}$-freeness (`pg2Mat_k22_free`) universally for all primes `q`, alongside `not_prime_power_148`, `prime_149`, and `prime_157`.
   - Proves the `cylinder_cut_lower_bound` directly on arbitrary cancellation-free `SumCircuit` DAGs (`empty`, `wire`, `overlay`, `relabel`, `gather`, `scatter`), constructs `threeLayerDAG` (`threeLayerDAG_computes`, `threeLayerDAG_wires`) and the diagonal copy circuit `copiesDAG` (`copiesDAG_computes_diag`, `copiesDAG_wires`), and establishes universal unequal and equal-size separations `find_q1_148_unequal_disproof` and `find_q1_148_equal_disproof` for every prime `q >= 148`.
3. **Certified `q = 149` and `q = 157` Separations:**
   - **`q = 149` (`N = 22,351`, `5 N = 111,755`, `|H_149| = 3,352,650`, `find_q1_q149_unequal_certified`, `find_q1_q149_equal_certified`):** unequal `83,771,548 < 83,816,250` (gap `44,702 = 2 N`, ratio `1874/1875`); equal `1,872,377,869,348 < 1,873,377,003,750` (gap `999,134,402 = 2 N^2`).
   - **`q = 157` (`N = 24,807`, `5 N = 124,035`, `|H_157| = 3,919,506`, `find_q1_q157_unequal_certified`, `find_q1_q157_equal_certified`):** unequal `97,739,580 < 97,987,650` (gap `248,070 = 10 N`, ratio `394/395`); equal `2,424,625,761,060 < 2,430,779,633,550` (gap `6,153,872,490 = 10 N^2`).

## Scope Boundaries

- Lean certifies the explicit 24-rectangle partition, `148 < 154 < 157` arithmetic inequalities, `SumCircuit` upper/lower bounds, and universal `q >= 148` separation; comparing `148` against prior `154` or `157` (`arXiv:1304.0513`) constructions is external bibliographic context rather than a formalized optimality lower bound over all `24`-rectangle partitions.
- `SumCircuit` models monotone/cancellation-free sum DAGs (`pathCount` over `Nat`); `HasSumRankLe` refers to disjoint combinatorial rectangle partition rank (`rank_SUM`), and the general asymptotic conjecture $\mathrm{gap}_{\mathrm{SUM/OR}}(n) = n^{1 - o(1)}$ remains open.
- `verify_sum_or_gap_tighten.py` independently cross-checks the `24`-rectangle partition, exhaustive $\mathrm{rank}_{\mathrm{SUM}}(B) = 5$ over all `81` rectangles, `PG(2, q)` incidence and $K_{2,2}$-freeness, all-paths DAG evaluation at `p = 2, 3`, both `q = 149` and `q = 157` bounds, and `12/12` fail-closed planted fault controls.

## Verification

```bash
cd packages/sum-or-gap-148-q149-lean

# 1. Lean 4.36.0 clean build, axiom check, and independent kernel replay (in an isolated copy):
lake build
lake env lean VerifyAxioms.lean | diff -u axioms.log -
lake env leanchecker --fresh SumOrGap154Tighten
lake env leanchecker --fresh VerifyAxioms

# 2. Exact-integer Python verifier and unittest suite across all 3 isolated modes:
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  PYTHONDONTWRITEBYTECODE=1 python3 $flags verify_sum_or_gap_tighten.py --check | sha256sum
  PYTHONDONTWRITEBYTECODE=1 python3 $flags test_sum_or_gap_tighten.py
  PYTHONDONTWRITEBYTECODE=1 python3 $flags -m unittest discover -s . -p test_sum_or_gap_tighten.py
done
```
