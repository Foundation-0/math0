# DDlog/DBSP $\mathbb{Z}$-Set Incremental Algebra & `0hq/mean` Exact CoC / Welford Invariants — Pure-`Init` Lean 4.36.0 & Pure-$\mathbb{Q}$ Study

Self-contained, zero-dependency Python (`int` / `fractions.Fraction`) and pure-`Init` **Lean 4.36.0** (`0` Mathlib, `0` external dependencies, `0` `sorry`, `0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`) formalization and exact verification suite (`24/24` zero-axiom theorems, `24/24` adversarial negative controls).

## Summary of Exact Formalizations & Witnesses

1. **DDlog/DBSP $\mathbb{Z}$-Set Incremental Algebra (`10` zero-axiom Lean theorems):**
   - Certifies abelian group axioms (`zset_abelian_group_laws_universal`), exact retraction inverse (`zset_retraction_inverse_exact`), bilinear incremental equijoin & relational join (`zset_equijoin_bilinear_delta_universal`, `zset_relational_join_sum_bilinear_universal`), and linear filter/projection (`zset_filter_and_projection_linear_universal`).
   - Proves `distinct` nonlinearity and the upstream `ddlog_distinct.rs` negative-weight phantom bug (`w = -1 -> +1`, `zset_distinct_nonlinearity_and_ddlog_neg_bug`) versus retraction-safe incremental `delta_distinct` (`zset_distinct_incremental_delta_retraction_safe`), `i64` overflow versus `PR #1081` unbounded integer arithmetic (`ddlog_i64_overflow_vs_pr1081_unbounded`), unstratified negative-cycle oscillation (`ddlog_unstratified_negative_cycle_oscillation`), and stratified acyclic DAG finite-step convergence (`ddlog_stratified_dag_exact_convergence`), backed by `120` incremental-vs-batch relational transactions and `PR #725` lineage checks.
2. **`0hq/mean` CoC Kernel, `PR #1` Checked Arithmetic & Rational/Welford Estimator Invariants (`9` zero-axiom Lean theorems):**
   - Proves exact partition sum-splitting and `Q` weighted-mean associativity (`mean_partition_sum_splitting_and_assoc_exact`), shift-invariant integer variance decomposition (`variance_shift_invariant_decomposition_exact`), nonnegativity and simulated IEEE-754 53-bit catastrophic cancellation at `K = 10^8` (`variance_nonneg_and_cancellation_wall_witness`), and Chan's parallel Welford merge (`welford_chan_parallel_merge_exact`).
   - Proves `PR #1` truncating integer division non-conservation vs exact carry (`mean_pr1_truncating_div_vs_carry_conservation`), checked signed-64 overflow soundness (`mean_pr1_checked_int_overflow_soundness`), and the two-sort Calculus of Constructions (`Prop : Type`, no `Type : Type`), `open_scopes == 0` axiom-isolation tape invariant, and de Bruijn `shift` invariants (`mean_coc_two_sort_no_type_in_type`, `mean_coc_open_scopes_zero_axiom_isolation`, `mean_coc_debruijn_shift_zero_and_scope_bound`), paired with `220` CoC differential kernel cases.
3. **Historical Corpus & Relational/Algebraic Bridges (`5` zero-axiom Lean theorems):**
   - Proves Al-Khwārizmī's *al-jabr wa-l-muqābala* group-completion equivalence (`khwarizmi_al_jabr_muqabala_group_completion_iff`), Jamshīd al-Kāshī's base-60 positional carry normalization (`kashi_sexagesimal_positional_carry_exact`, `60*sin(1°) = 814259474 / 60^5`) and fixed-radix truncation remainder wall (`kashi_fixed_radix_truncation_remainder_wall`), `Auto-Ontology` `>= 9/10` FK containment & dense surrogate-ID trap (`auto_ontology_fk_containment_and_dense_id_trap`), and filter-join incremental commutativity (`zset_filter_join_incremental_commutes`).

## Reproducing All Checks

Requires Python 3.11+ (standard library only) and `leanprover/lean4:v4.36.0` (`lean` / `lake` / `leanchecker`) for live Lean kernel replay.

```bash
cd studies/zset-incremental-coc-welford

# 1. Static certificate + Lean package hygiene + negative control audit
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_zset_incremental_coc.py --static-lean --check --json

# 2. Live Lean 4.36.0 lake build + leanchecker --fresh + VerifyAxioms across 3x -I modes
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_zset_incremental_coc.py --live-lean --check --json
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_zset_incremental_coc.py --check --json
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_zset_incremental_coc.py --check --json
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_zset_incremental_coc.py --check --json

# 3. Full unit, AST hygiene, and negative-control suite
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_zset_incremental_coc.py --test
```
