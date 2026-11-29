# Specification: DDlog/DBSP $\mathbb{Z}$-Set Incremental Algebra & `0hq/mean` Exact CoC / Rational Estimator Invariants in Pure-`Init` Lean `4.36.0`

- **Study:** `zset-incremental-coc-welford`
- **Execution Regime:** Strictly **CPU-only** (`0` GPU/CUDA, `0` PyTorch/weights, `0` floats in verifier AST)
- **Verification Stack:** Pure-`Init` Lean `4.36.0` (`0` Mathlib, `0` Std, `0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`, `0` `sorryAx`), Pure-$\mathbb{Z}/\mathbb{Q}$ `int`/`fractions.Fraction` exact arithmetic, `24` must-fail negative controls, `3x -I` bit-identical parity.

## 1. Scientific Scope & Explicit Obstructions

1. **Differential Dataflow / DDlog $\mathbb{Z}$-Set Incremental Algebra:**
   - Exact finite-domain & canonical sparse key-multiplicity $\mathbb{Z}$-sets forming an abelian group `(Z[U], +, 0, -)` with exact retraction inverse `(R + ΔR) + (-ΔR) = R`.
   - Exact bilinear incremental equijoin & summed relational join identity `Δ(R ⋈ S) = (ΔR ⋈ S) + (R ⋈ ΔS) + (ΔR ⋈ ΔS)` plus linear selection/filter `Δ(σ_p(R)) = σ_p(ΔR)` and projection `Δ(π_f(R)) = π_f(ΔR)` over `>= 120` mixed `Insert`/`DeleteValue`/`DeleteKey`/`Modify` transactions matching full batch recomputation over synthetic `Auto-Ontology` FK/bridge-table catalogs (`#756`) and citation DAGs.
   - **Exact Nonlinearity & Obstruction Witnesses:** Explicit `distinct(A + B) ≠ distinct(A) + distinct(B)` counterexample + upstream `ddlog_distinct.rs` negative-weight phantom bug (`w = -1 -> +1`) vs exact `Δdistinct(R, ΔR) = distinct(R + ΔR) - distinct(R)` retraction safety; fixed `i64` overflow (`2^63 - 1 + 1 -> -2^63`) vs `PR #1081` unbounded `int`; unstratified negative-cycle oscillation (`x -> 1 - x`, no fixed point, period 2) vs stratified acyclic DAG exact finite-step convergence (`<= N` steps) & `PR #725` `(opId, in_rec) -> out_rec` ancestor lineage soundness.
2. **`0hq/mean` Exact CoC Kernel, `PR #1` Checked Arithmetic & Rational/Welford Estimator Invariants:**
   - Exact integer/rational sum-splitting & weighted-mean associativity (`(n_A, S_A)` cross-multiplied integer form and `Q` `Pos` weighted merge without division-by-zero traps).
   - Exact shift-invariant variance decomposition in `Z`: `n * sum (x_i - c)^2 = scaledVar(xs) + (S - n*c)^2` and `n^2 * sum (x_i - c)^2 = sum (n*x_i - S)^2 + n*(S - n*c)^2`, Chan's parallel Welford merge identity, `0 <= scaledVar(xs)` nonnegativity, and simulated IEEE-754 53-bit significand catastrophic cancellation at `K = 10^8` (`sum(x_i^2) > 2^53` vs shifted `5 < 2^53`).
   - Exact `0hq/mean` `PR #1` C++/integer truncation & checked-`i64` boundary: truncating integer division breaks exact mean conservation (`3/2 + 3/2 = 2 ≠ 6/2 = 3`) unless `(S, n)` rational or Euclidean `(q, r)` residual carry is tracked; checked signed-64 arithmetic (`addChecked64`) prevents silent overflow; plus `0hq/mean` two-sort Calculus of Constructions (`Prop : Type`, no `Type : Type`), `open_scopes == 0` axiom-isolation tape invariant (`tape = initCtx` iff `frames = []`), de Bruijn `shift`/`subst` invariants, and `>= 220` CoC differential test cases.
3. **Historical Corpus & Relational/Algebraic Bridges:**
   - Exact Al-Khwārizmī *al-jabr wa-l-muqābala* balanced-cancellation group-completion equivalence (`a - b = c - d <-> a + d = c + b` and lifted Z-set equation equivalence).
   - Exact Jamshīd al-Kāshī base-60 positional carry normalization (`sexaEvalLSB(normSexa(ds)) = sexaEvalLSB(ds)`, all digits `< 60`, `60*sin(1°) = [1, 2, 49, 43, 11, 14]` scaled numerator `814259474`) & fixed-radix truncation remainder wall (`r < base^k`).
   - `NVIDIA/auto-ontology` `fk_values.py` exact rational `>= 9/10` containment & dense `1..N` surrogate-ID `_MIN_VALUE_LENGTH = 3` ambiguity trap.

## 2. Verification Scope (`gate_verification_scope`) & Execution Modes

- **In-Script Gates (`verify_zset_incremental_coc.py --check` / `--write` / `--test`):**
  1. `zset_incremental_coc_spec.md` SHA-256 lock verification & strict JSON schema check (`loads_strict_json`, strict `type(a) is type(b)`).
  2. Python AST & host hygiene check (`0` float constants, `0` `/` Div nodes, `0` `**` Pow nodes, `0` bare `assert`, `0` banned imports/calls/reflection, `0` `AnnAssign`/`NamedExpr`, `0` CRLF, `0` host home-path leaks).
  3. Static Lean `4.36.0` audit: stateful comment/string/char lexer, zero `import` in main module, zero banned tokens, `tomllib` `lakefile.toml` & `lake-manifest.json` (`packages = []`) validation, cross-bound constants check, `24/24` theorem list & `VerifyAxioms.lean` match, pinned `axiom_audit.log` zero-axiom verification.
  4. Live Lean `4.36.0` kernel execution (`--live-lean`, default on `--write` and `--check`; `--static-lean` available for unit tests): copies sources into an isolated tempdir, runs `lake build`, `lake env leanchecker --fresh ZSetIncrementalAndCoC`, and `lake env lean VerifyAxioms.lean` (`RC=0`, stdout parity with `axiom_audit.log`), leaving zero `.lake` in workspace.
  5. Pure-`Z`/`Q` independent verifier across Family 1, Family 2, Family 3, and `24/24` must-fail negative controls.
  6. Mode-conditional `zset_incremental_coc_certificate.json` and `REPORT.md` exact deterministic parity (`--check` fails closed on any drift).
- **External CLI Gates (executed outside `--write`/`--check`):**
  1. `3x` isolated `-I` (`-I -B`, `-I -O -B`, `-I -B -W error`) `verify_zset_incremental_coc.py --check --json` bit-identical parity via `cmp -s` and live Lean `--live-lean --check --json`.
  2. `3x` isolated `-I` `verify_zset_incremental_coc.py --test` full unit and negative-control suite.
  3. Clean working tree hygiene audit (`0` `.lake`, `0` `__pycache__`, `0` CRLF, `0` symlinks, `0` host-path leaks).

## 3. Verification Gates

- **`lean_zero_axioms_24_of_24`:** All `24/24` public theorems in `ZSetIncrementalAndCoC.lean` compile under `leanprover/lean4:v4.36.0` with `packages = []`, zero `import`, zero banned tokens, `leanchecker --fresh` `RC=0`, `VerifyAxioms.lean` `RC=0`, and `#print axioms` strictly `[]` (`Classical.choice = propext = Quot.sound = sorryAx = 0`).
- **`ddlog_zset_incremental_and_dag_exact`:** Abelian group laws, exact bilinear join/linear filter-projection, `distinct` nonlinearity + `ddlog_distinct.rs` negative-weight phantom witness vs retraction-safe `Δdistinct`, `i64` wraparound vs `PR #1081` unbounded `int`, unstratified negative-cycle oscillation vs stratified DAG convergence + `PR #725` lineage, and `120/120` incremental vs batch equivalence verified.
- **`mean_coc_rational_variance_and_pr1_exact`:** Partition sum-splitting & `Q` weighted-mean associativity, shift-invariant variance decomposition, `0 <= scaledVar`, 53-bit catastrophic cancellation witness at `K = 10^8`, Chan parallel Welford merge, `PR #1` integer truncation obstruction + checked `i64` soundness, and `220/220` CoC differential kernel/scope/de Bruijn cases verified.
- **`heritage_ast_r5_24_parity_audit`:** Al-Khwārizmī group-completion equivalence, Al-Kāshī sexagesimal carry + `814259474 / 60^5` `sin(1°)` + truncation remainder, `Auto-Ontology` `9/10` containment + dense-ID trap, `0` AST float/div/pow/assert/banned imports/leaks, `24/24` negative controls killed, and `3x -I` bit-identical parity.

## 4. Machine-Readable Locked Configuration

```json
{
  "ddlog_spec": {
    "dag_num_nodes": 6,
    "fk_containment_den": 10,
    "fk_containment_num": 9,
    "fk_min_value_len": 3,
    "min_incremental_transactions": 120,
    "neg_cycle_period": 2,
    "overflow_witness_a": 9223372036854775807,
    "overflow_witness_b": 1
  },
  "execution_mode": "cpu_only_pure_q_and_pure_init_lean436",
  "expected_r5_controls": 24,
  "gates": {
    "ddlog_zset_incremental_and_dag_exact": "Z-set abelian group, bilinear join, linear filter/proj, distinct delta retraction safety, PR#1081 unbounded int, negative-cycle vs stratified DAG, PR#725 lineage, and 120/120 incremental=batch edits verified",
    "heritage_ast_r5_24_parity_audit": "Khwarizmi group-completion, Kashi base-60 carry & remainder, Auto-Ontology 9/10 trap, 0 AST float/div/pow/assert/leaks, 24/24 R5 killed, and 3x -I parity",
    "lean_zero_axioms_24_of_24": "All 24 public theorems compile under leanprover/lean4:v4.36.0 with packages=[], pass leanchecker --fresh RC=0, and print 0 axioms in VerifyAxioms.lean",
    "mean_coc_rational_variance_and_pr1_exact": "Sum-splitting, Q weighted-mean assoc, shift-invariant variance, K=10^8 53-bit cancellation witness, Chan Welford merge, PR#1 truncating div + checked i64, and 220/220 CoC kernel/scope/de Bruijn cases verified"
  },
  "heritage_spec": {
    "kashi_sexa_base": 60,
    "kashi_sin1_denom_pow": 5,
    "kashi_sin1_digits": [
      1,
      2,
      49,
      43,
      11,
      14
    ],
    "kashi_sin1_scaled_num": 814259474
  },
  "lean_spec": {
    "allow_packages": [],
    "cross_bound_constants": {
      "distinctCounterExA": [
        1
      ],
      "distinctCounterExB": [
        1
      ],
      "distinctNegWeightWitness": -1,
      "expectedTheoremCount": 24,
      "f64ExactIntLimit": 9007199254740992,
      "fkContainmentDen": 10,
      "fkContainmentNum": 9,
      "i64MaxBound": 9223372036854775807,
      "i64MinBound": -9223372036854775808,
      "kashiSexaBase": 60,
      "kashiSin1Digits": [
        1,
        2,
        49,
        43,
        11,
        14
      ],
      "kashiSin1ScaledNum": 814259474,
      "negCyclePeriod": 2,
      "shiftCancelBaseK": 100000000,
      "stratifiedDagNodes": 4
    },
    "expected_theorem_count": 24,
    "forbidden_axioms": [
      "Classical.choice",
      "propext",
      "Quot.sound",
      "sorryAx",
      "Lean.ofReduceBool",
      "Lean.ofReduceNat",
      "Lean.trustCompiler"
    ],
    "module": "ZSetIncrementalAndCoC",
    "theorem_names": [
      "zset_abelian_group_laws_universal",
      "zset_retraction_inverse_exact",
      "zset_equijoin_bilinear_delta_universal",
      "zset_relational_join_sum_bilinear_universal",
      "zset_filter_and_projection_linear_universal",
      "zset_distinct_nonlinearity_and_ddlog_neg_bug",
      "zset_distinct_incremental_delta_retraction_safe",
      "ddlog_i64_overflow_vs_pr1081_unbounded",
      "ddlog_unstratified_negative_cycle_oscillation",
      "ddlog_stratified_dag_exact_convergence",
      "mean_partition_sum_splitting_and_assoc_exact",
      "variance_shift_invariant_decomposition_exact",
      "variance_nonneg_and_cancellation_wall_witness",
      "welford_chan_parallel_merge_exact",
      "mean_pr1_truncating_div_vs_carry_conservation",
      "mean_coc_two_sort_no_type_in_type",
      "mean_coc_open_scopes_zero_axiom_isolation",
      "mean_coc_debruijn_shift_zero_and_scope_bound",
      "mean_pr1_checked_int_overflow_soundness",
      "khwarizmi_al_jabr_muqabala_group_completion_iff",
      "kashi_sexagesimal_positional_carry_exact",
      "kashi_fixed_radix_truncation_remainder_wall",
      "auto_ontology_fk_containment_and_dense_id_trap",
      "zset_filter_join_incremental_commutes"
    ],
    "toolchain": "leanprover/lean4:v4.36.0",
    "verify_module": "VerifyAxioms"
  },
  "mean_spec": {
    "coc_budget_depth": 160,
    "coc_budget_steps": 2000000,
    "f64_exact_int_limit": 9007199254740992,
    "min_coc_corpus_cases": 220,
    "shift_base_k": 100000000,
    "trunc_div_witness_n1": 2,
    "trunc_div_witness_n2": 2,
    "trunc_div_witness_s1": 3,
    "trunc_div_witness_s2": 3
  },
  "oracle_class": "exact",
  "r5_controls": [
    "r5_zset_dropped_deletion_delta",
    "r5_zset_broken_group_inverse",
    "r5_zset_bilinear_missing_cross_term",
    "r5_zset_distinct_naive_linear_add",
    "r5_ddlog_distinct_negative_weight_phantom",
    "r5_ddlog_i64_wrap_overflow_accepted",
    "r5_ddlog_negative_cycle_claimed_fixed_point",
    "r5_ddlog_pr725_missing_derivation_ancestor",
    "r5_auto_ontology_dense_surrogate_id_fk",
    "r5_mean_zero_count_division_trap",
    "r5_mean_partition_associativity_tamper",
    "r5_variance_catastrophic_f64_cancellation",
    "r5_variance_shift_decomposition_tamper",
    "r5_welford_parallel_merge_missing_delta_sq",
    "r5_mean_pr1_trunc_div_claimed_conservative",
    "r5_mean_coc_type_in_type_injection",
    "r5_mean_coc_open_scopes_axiom_smuggle",
    "r5_mean_coc_debruijn_capture_shift_bug",
    "r5_mean_pr1_unchecked_i64_overflow",
    "r5_heritage_khwarizmi_sign_flip_completion",
    "r5_heritage_kashi_bad_sexagesimal_carry",
    "r5_lean_forbidden_axiom_classical_choice",
    "r5_lean_forbidden_sorry_token",
    "r5_lean_theorem_count_or_spec_sha_tamper"
  ],
  "schema": "math0.zset_incremental_coc_spec.v1",
  "study": "zset-incremental-coc-welford",
  "title": "DDlog/DBSP Z-Set Incremental Algebra & 0hq/mean Exact CoC / Rational Estimator Invariants in Pure-Init Lean 4.36.0"
}
```
