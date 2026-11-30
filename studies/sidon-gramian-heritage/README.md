# Sidon/Singer Difference Sets, `C1a`, `OQP #23` Bloch ETF, Discrete Combinatorial Cores, & `ISMI`/`OpenITI` Classical Heritage — Pure-`Init` Lean 4.36.0 & Pure-$\mathbb{Q}$ Study

Self-contained, zero-dependency Python (`int` / `fractions.Fraction`) and pure-`Init` **Lean 4.36.0** (`0` Mathlib, `0` external dependencies, `0` `sorry`, `0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`) formalization and exact verification suite (`21/21` zero-axiom theorems, `20/20` adversarial negative controls).

## Summary of Exact Formalizations & Witnesses

1. **Sidon / $B_2[1]$, Singer Difference Sets, `C1a`, & `OQP #23` (`7` zero-axiom Lean theorems):**
   - Universal `List Nat` Sidon difference counting bound `k(k-1) <= 2N` (`sidon_difference_counting_bound_universal`) and exact Singer modular difference sets for $q = 2, 3, 4$ in Lean (`[0,1,3]` mod `7`, `[0,1,3,9]` mod `13`, `[0,1,4,14,16]` mod `21`) plus $q \in \{2, 3, 4, 5, 7\}$ and exhaustive Erdős–Turán $N=11$ sharpness (`[0,1,4,9,11]`, `non_sidon_collision_and_erdos_turan_sharpness`) in Python.
   - Universal autoconvolution sum conservation and `24`-bin step-function bound `C_1a <= 1112/675 <= 165/100` (`c1a_autoconv_sum_and_step_bound`), paired in Python with exact `1,319`-bin AlphaEvolve V2 step-function verification (witness ratio `23131646967312383/15388639436412025`, verified `C_1a <= 23131646967312383/15388639436412025 <= 15032/10000`). The value `1.292` is an unverified external 2026 preprint (PBV2026) lower-bound claim (`>=`, not strict `<`); the independently verified literature lower bound is `>= 1.2802` (IX2026). This head does not prove a lower bound on `C_1a`.
   - Exact `d=2` Bloch tetrahedral equiangular tight frame (`oqp23_welch_etf_d2_sic_gramian_exact`): all `16` Gramian entries (`4` diagonals `= 1`, `12` off-diagonals `= 1/3`, frame potential `8`, cleared sum `192`).
2. **Discrete Matrix-Elimination, Consecutive-Cycle, Heisenberg, & Rank-Two Zero-Sum Cores (`8` zero-axiom Lean theorems):**
   - **Unit upper-triangular elimination (`unit-diameter-v2`):** Universal row-elimination correctness and move budget `<= n(n-1)` (`unit_diameter_elim_budget_universal`), `37`-term generating-function recurrence separating `1260 < 1434 = A136184(36)` (`unit_diameter_n36_vs_a136184_counterexample`), `n = 2..6` exact Cayley BFS `[1, 4, 8, 12, 19]`, and `64` order-`36` eliminations (`<= 1260` moves).
   - **Consecutive-cycle diameter (`consecutive-cycle-diameter-v2`):** Universal single-block `±1` step & jump-sequence path theorems (`consecutive_cycle_step_and_formula_bounds`, `consecutive_cycle_0_to_j_path_universal`), verified exhaustively across `253` graphs (`n <= 24`, `80,201` ordered pairs, `conj18Diam(10,5) = 3`).
   - **Heisenberg Cayley distance & pair variance (`heisenberg-distance-clt`):** Associativity + universal `a + b <= w.length` lower bound + constructive witness sandwich `a + b <= D <= a + b + 2M` (`heisenberg_group_assoc_and_word_sandwich`), universal `(a,b) in Fin M x Fin M` variance `6 * sum = M^2(M^2-1)` (`heisenberg_pair_variance_cleared_universal`), `13` Cayley BFS groups (`d <= 4`, `5,421` vertices), and DP histograms `H_14(Z/2)` (`diam=28, mode=14`), `H_7(Z/4)` (`diam=42, mode=21`).
   - **Rank-two prime-power zero-sum (`rank-two-prime-power`):** Universal sharp lower bound `4q - 4` without lifted zero-sum and extension existence (`rank_two_sharp_lower_bound_universal`), `q = 5` `17`-element extension witness (`rank_two_q5_extension_witness`), `625` differential DP-vs-brute controls (`q = 3`), and nonzero-class sweeps for `q in {5, 7, 25, 49}`.
3. **`ISMI` / `OpenITI` Classical Algebraic Heritage (`6` zero-axiom Lean theorems):**
   - **Al-Karajī (`ISMI /person/76981`, `/text/97990`):** Universal induction `sum(k^3) = (sum k)^2` and cleared `4 * sum(k^3) = n^2(n+1)^2` (`al_karaji_sum_cubes_eq_sum_sq`, `al_karaji_sum_cubes_cleared_universal`).
   - **Al-Samawʾal (`ISMI /person/24831`, `/text/102132`):** Universal `Z`-indexed Laurent monomial monoid law and table-multiplication convolution (`al_samawal_laurent_monomial_index_law`, `al_samawal_laurent_table_mul_exact`).
   - **Ibn al-Haytham (`ISMI /person/74095`, *Maqala fi misahat al-mujassam al-mukafi* / Treatise on the Measurement of the Paraboloid):** Universal summation-by-parts `(n+1) sum(k^3) = sum(k^4) + sumPrefixCubes` and exact fourth-power sum identity `30 * sum(k^4) = n(n+1)(2n+1)(3n^2+3n-1)` (`ibn_al_haytham_cube_to_fourth_identity`, `ibn_al_haytham_sum_fourth_powers_universal`), rejecting the mis-scaled denominator `15`.

## Reproducing All Checks

Requires Python 3.11+ (standard library only) and `leanprover/lean4:v4.36.0` (`lean` / `lake` / `leanchecker`) for live Lean kernel replay.

```bash
cd studies/sidon-gramian-heritage

# 1. Offline certificate + static Lean package + negative control audit
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_conjectures_heritage.py --static-lean --check

# 2. Live Lean 4.36.0 lake build + leanchecker --fresh + VerifyAxioms across 3x -I modes
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_conjectures_heritage.py --live-lean --check --json
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_conjectures_heritage.py --check --json
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_conjectures_heritage.py --check --json
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_conjectures_heritage.py --check --json

# 3. Full unit, AST hygiene, and negative-control suite
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_conjectures_heritage.py --test
```
