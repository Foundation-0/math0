# Specification: Strongly-Polynomial LP (`D_+ D_- = I` / Sparse Farkas) & Constructive Rational `ParityGamesInPtime` Oracle in Pure-`Init` Lean `4.36.0`

- **Study:** `studies/strongly-poly-lp-parity/`
- **Execution Regime:** Strictly **CPU-only** (`0` GPU/CUDA, `0` PyTorch/weights, `0` floats in verifier AST)
- **Methodology:** Constructive pure-`Init` Lean `4.36.0` (`0` Mathlib, `0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`, `0` `sorryAx`), Pure-$\mathbb{Q}$ `fractions.Fraction` exact arithmetic, R5 must-fail negative controls, `3x -I` bit-identical parity, and explicit galactic/Mathlib barrier quarantines.

## 1. Scientific Scope & Explicit Quarantines

1. **Strongly-Polynomial LP Primitives (`D_+ D_- = I` & Sparse Farkas):**
   - Formalize and verify exact **Reciprocal Diagonal Scaling (`D_+ D_- = I`)** preserving primal feasibility, dual feasibility, complementarity, objective invariance, and Farkas infeasibility certificates across row scaling `(A, b) -> (D_+ A, D_+ b)` and column scaling `(A, c, x) -> (A D_-, D_- c, D_+ x)`.
   - Formalize and verify **Sparse Farkas & Constructive Carathéodory Reduction (`|supp(y)| <= rank(A) + 1`)** via exact null-vector conic pivoting (`y' = y - theta z`) over `[A^T; b^T]` restricted to `supp(y)`, demonstrating exact `ratBits` compression on ill-conditioned $d \le 16$ LP/Farkas instances.
   - **Barrier Quarantine:** Explicitly formalize and log the galactic threshold $D(d) = (d+1)^6$ and compression modulus $M = (D+1)A^{D+1}$ (`D(1..4) = [64, 729, 4096, 15625]`, $2^{D(d)+1} > 2^{64}$ for all $d \ge 1$), plus `LinearProgramming.json` `enable_nanoda: false` and rational-RAM-only boundary (no overclaiming $\mathbb{R}$ Theorem 1, QP, LCP, or `games.tex` Theorem 11).
2. **Constructive Rational `ParityGamesInPtime` Oracle:**
   - Extract the constructive $\mathbb{Q}$ discounting & sign-oracle core into zero-Mathlib pure-`Init` Lean `4.36.0` (quarantining upstream `Classical.choice` and Mathlib $\mathbb{R}$):
     - Base stopping rate $t = \frac{1}{8N}$, vertex stopping probabilities $s_i = t^{q_i+1}$ (min-priority parity convention: Even wins iff smallest priority seen infinitely often is even), value-radius bound $R = 4(8N)^d$.
     - Universal contraction $7/8 \le 1 - s_i < 1$, universal $\ell_\infty$ Bellman contraction for both Even ($\max$) and Odd ($\min$), strict separation dichotomy $[0, 1/4] \sqcup [3/4, 1]$ (`gap >= 1/2`), `point` unit-interval bounds, and exact constructive local Bellman sign oracle (`answer`).
   - Verify concrete non-trivial parity games (including a coupled 6-vertex mixed-priority `{0,1,2,3}` game and ladder games up to `N = 16`) via exact rational linear-system policy iteration, exact Bellman fixed-point check, explicit Even/Odd winning strategies + constructive rational progress measures, and exact bit-width crossover (`bigR 16 8 = 2^58 < 2^64` vs `bigR 16 10 = 2^72 > 2^64`) against universal trees.
3. **Cross-Pollination Bridge (`Foundation-0/quotient-lp-bounds`, `Foundation-0/math0`, `Foundation-0/cave-expedition`):**
   - Prove universal 1-cochain gauge-shift telescoping (`c' = c + d^0(h) >= 0`), solve & verify the `quotient-lp-bounds` 32-state coupled 2-resource Farkas peeling tower (`sum_H = 124`), prune a redundant 1-cochain Farkas dual certificate down to `|supp(y)| <= rank(A) + 1`, and verify round-trip parity-game progress certificates cleanly in pure $\mathbb{Q}$.

## 2. Verification Scope (`gate_verification_scope`) & Execution Modes

- **In-Script Gates (`verify_strongly_poly_lp_parity.py --check` / `--write` / `--test`):**
  1. `strongly_poly_lp_parity_spec.md` SHA-256 lock verification & strict JSON schema check (`loads_strict_json`, strict `type(a) is type(b)`).
  2. Python AST & host hygiene check (`0` float constants, `0` `/` Div nodes, `0` `**` Pow nodes, `0` bare `assert`, `0` banned imports, `0` CRLF, `0` raw home-path leaks).
  3. Static Lean 4.36.0 audit: stateful comment/string/char lexer, zero `import`, zero banned tokens, `tomllib` `lakefile.toml` & `lake-manifest.json` (`packages = []`) validation, `parse_lean_int_or_list_defs` spec cross-binding, `20/20` theorem list & `VerifyAxioms.lean` match, pinned `axiom_audit.log` zero-axiom verification.
  4. Live Lean 4.36.0 kernel execution (`--live-lean`, default on `--write` and `--check`; `--static-lean` available for unit tests): copies sources into an isolated tempdir, runs `lake build`, `lake env leanchecker --fresh StronglyPolyLPAndParity`, and `lake env lean VerifyAxioms.lean` (`RC=0`, stdout parity with `axiom_audit.log`), leaving zero `.lake` in workspace.
  5. Pure-$\mathbb{Q}$ constructive solver & independent verifier across Pillar 1 (Strongly-Poly LP & Farkas), Pillar 2 (Parity Oracle), Pillar 3 (cross-pollination + quarantines), and `20/20` R5 must-fail negative controls.
  6. Mode-conditional `strongly_poly_lp_parity_certificate.json` and `REPORT.md` exact deterministic parity (`--check` fails closed on any drift).
- **External CLI Gates (executed outside `--write`/`--check`):**
  1. `3x` isolated `python3 -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) `verify_strongly_poly_lp_parity.py --check --json` and `--live-lean --check --json` bit-identical stdout parity.
  2. Direct temp-dir `lake build`, `lake env leanchecker --fresh StronglyPolyLPAndParity`, and `lake env lean VerifyAxioms.lean == axiom_audit.log`.
  3. CI hygiene & AST audit (`0` `.lake`, `0` `__pycache__`, `0` CRLF, `0` symlinks, `0` leaks, `0` float/div/pow/assert).

## 3. Verification Gates (`G1..G4`)

- **`G1 (Pure-Init Lean 4.36.0 Zero-Axiom Kernel):`** All `20/20` theorems in `StronglyPolyLPAndParity.lean` compile under `leanprover/lean4:v4.36.0` with `packages = []`, zero `import`, zero banned tokens, `leanchecker --fresh` `RC=0`, `VerifyAxioms.lean` `RC=0`, and `#print axioms` strictly `[]` (`Classical.choice = propext = Quot.sound = sorryAx = 0`).
- **`G2 (Strongly-Poly LP D_+D_-=I, Sparse Farkas & Barrier Quarantine):`** Exact `D_+ D_- = I` invariance, Carathéodory conic support reduction achieving `|supp(y)| <= rank(A) + 1` on every infeasible test system, strict max `ratBits` reduction via reciprocal scaling + Frank–Tardos rounding on ill-conditioned $d \le 16$ LPs vs unscaled pure-$\mathbb{Q}$ baseline, explicit `D = (d+1)^6` quarantine verified, and `quotient-lp-bounds` 32-state coupled peeling `sum_H = 124` + cochain Farkas pruning verified.
- **`G3 (Constructive Rational ParityGamesInPtime Oracle & Crossover):`** Exact rational stopping-game fixed points satisfy `[0, 1/4] U [3/4, 1]` dichotomy (`0` middle-band values), local Bellman sign oracle agrees 100% with exact fixed-point inequalities, explicit Even/Odd winning strategies + constructive rational progress measures pass on coupled & ladder games (`N = 2..16`), and `R = 4(8N)^d` vs universal-tree 64-bit word crossover at `N = 16, d = 10` (`2^72 > 2^64`) is verified.
- **`G4 (Pure-Q AST, R5 20/20 & Hygiene Discipline):`** `0` AST float/div/pow/assert/banned imports, `20/20` R5 must-fail negative controls killed, `--test` passes 100%, `3x -I` bit-identical parity holds, and `0` `.lake`, `0` `__pycache__`, `0` CRLF, and `0` leaks.

## 4. Machine-Readable Locked Configuration

```json
{
  "bridge_spec": {
    "cochain_farkas_m": 8,
    "cochain_farkas_n": 5,
    "cochain_farkas_rank_a": 3,
    "coupled_2agent_states": 32,
    "coupled_2agent_sum_h": 124
  },
  "execution_mode": "cpu_only_pure_q_and_pure_init_lean436",
  "expected_r5_controls": 20,
  "lean_spec": {
    "allow_packages": [],
    "expected_theorem_count": 20,
    "forbidden_axioms": [
      "Classical.choice",
      "propext",
      "Quot.sound",
      "sorryAx",
      "Lean.ofReduceBool",
      "Lean.ofReduceNat",
      "Lean.trustCompiler"
    ],
    "module": "StronglyPolyLPAndParity",
    "theorem_names": [
      "q_eqv_and_ring_laws_universal",
      "reciprocal_scaling_product_eq_identity_universal",
      "reciprocal_scaling_dot_invariance_universal",
      "row_scaling_preserves_feasibility_universal",
      "col_scaling_preserves_lp_and_obj_universal",
      "farkas_weak_duality_dichotomy_universal",
      "farkas_scaling_invariance_universal",
      "caratheodory_conic_pivot_reduction_universal",
      "parity_discount_contraction_bounds_universal",
      "parity_bigR_pos_and_monotone_universal",
      "parity_dichotomy_gap_universal",
      "parity_bellman_contraction_universal",
      "parity_point_unit_interval_universal",
      "parity_bellman_sign_oracle_equivalence_universal",
      "parity_coupled_game_fixed_point_dichotomy",
      "parity_even_and_odd_progress_measures_certified",
      "quotient_lp_cochain_gauge_telescoping_universal",
      "quotient_lp_farkas_pruned_witness_certified",
      "frank_tardos_galactic_degree_quarantine",
      "parity_bigR_vs_universal_tree_crossover"
    ],
    "toolchain": "leanprover/lean4:v4.36.0",
    "verify_module": "VerifyAxioms"
  },
  "lp_farkas_spec": {
    "caratheodory_max_support_excess": 1,
    "galactic_d_values": [
      1,
      2,
      3,
      4
    ],
    "galactic_degree_exponent": 6,
    "galactic_expected_degrees": [
      64,
      729,
      4096,
      15625
    ],
    "ill_conditioned_dims": [
      2,
      4,
      8,
      12,
      16
    ],
    "scaling_identity": "D_plus * D_minus = I"
  },
  "oracle_class": "exact",
  "parity_oracle_spec": {
    "bigR_base_factor": 8,
    "bigR_coeff": 4,
    "coupled_game_d": 4,
    "coupled_game_n": 6,
    "coupled_game_owners": [
      0,
      1,
      0,
      1,
      0,
      1
    ],
    "coupled_game_priorities": [
      2,
      3,
      0,
      1,
      2,
      1
    ],
    "crossover_d_below_64": 8,
    "crossover_d_word64": 10,
    "crossover_n": 16,
    "dichotomy_gap_q": "1/2",
    "discount_denom_factor": 8,
    "even_lower_bound_q": "3/4",
    "ladder_max_n": 16,
    "odd_upper_bound_q": "1/4"
  },
  "r5_controls": [
    "r5_broken_reciprocal_scaling_product",
    "r5_non_positive_diagonal_scaling",
    "r5_farkas_nonneg_rhs_dot",
    "r5_farkas_negative_multiplier",
    "r5_farkas_nonzero_transpose",
    "r5_caratheodory_support_exceeds_rank_plus_one",
    "r5_caratheodory_pruned_corrupt_dot",
    "r5_feasible_perturbed_system_rejects_farkas",
    "r5_parity_invalid_discount_t_ge_1",
    "r5_parity_flipped_owner_witness",
    "r5_parity_priority_plus_one_witness",
    "r5_parity_bogus_even_strategy_odd_cycle",
    "r5_parity_bogus_progress_measure_non_decreasing",
    "r5_parity_dichotomy_middle_band_value",
    "r5_parity_bellman_oracle_sign_tamper",
    "r5_cochain_negative_reduced_cost",
    "r5_lean_forbidden_axiom_classical_choice",
    "r5_lean_forbidden_sorry_token",
    "r5_lean_theorem_count_tamper",
    "r5_spec_sha_or_galactic_threshold_tamper"
  ],
  "schema": "math0.spec.strongly_poly_lp_parity.v1",
  "study": "strongly-poly-lp-parity",
  "title": "Strongly-Polynomial LP (D_+D_-=I / Sparse Farkas) & Constructive Rational ParityGamesInPtime Oracle in Pure-Init Lean 4.36.0",
  "verification_gates": {
    "g1_lean_zero_axioms_20_of_20": "All 20 public theorems compile under leanprover/lean4:v4.36.0 with packages=[], pass leanchecker --fresh RC=0, and print 0 axioms in VerifyAxioms.lean",
    "g2_strongly_poly_lp_farkas_and_quarantine": "D_+D_-=I scaling invariance, Caratheodory support <= rank(A)+1, max ratBits cut on ill-conditioned d<=16 LPs, D=(d+1)^6 quarantine, and quotient-lp-bounds 124 peeling + Farkas round-trip verified",
    "g3_parity_games_rational_oracle_and_crossover": "ParityGamesInPtime t=1/(8N), R=4(8N)^d, [0,1/4] U [3/4,1] dichotomy, local Bellman sign oracle, Even/Odd winning progress measures, and N=16 d=10 64-bit crossover vs universal trees verified",
    "g4_pure_q_ast_r5_parity_audit": "0 AST float/div/pow/assert/leaks, 20/20 R5 killed, 3x -I bit-identical --check & --live-lean, and clean CI hygiene PASS"
  }
}
```
