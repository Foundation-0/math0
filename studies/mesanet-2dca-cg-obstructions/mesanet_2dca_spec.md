# Specification: Exact Pure-`Init` Lean `4.36.0` & Pure-$\mathbb{Q}$ Analysis of `MesaNet` CG (`fla-org` Bugs) & `2-DCA` Eckart-Young Rank Obstructions

- **Study:** `mesanet-2dca-cg-obstructions`
- **Execution Regime:** Strictly **CPU-only** (`CUDA_VISIBLE_DEVICES=""`, `0` GPU allocations, `0` PyTorch imports, `0` AST float/div/pow/assert nodes in verifier)
- **Verification Stack:** Pure-`Init` Lean `4.36.0` (`0` Mathlib, `0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`, `0` `sorryAx`), Pure-$\mathbb{Q}$ `fractions.Fraction` exact arithmetic, `24` deep semantic must-fail negative controls, `3x -I` bit-identical parity.

---

## 1. Scientific Scope & Explicit Boundaries

1. **Pillar 1 — `MesaNet` Exact SPD Regularized System $(H_t + \Lambda)^{-1} q$, CG Guarantees, & Constructive `fla-org` Bug Witnesses:**
   - Formalize and verify exact SPD positivity ($x^\top (H_t + \Lambda) x \ge \lambda_{\min} \|x\|^2 > 0$) for outer-product Gram recurrences $H_t = \gamma_t H_{t-1} + \beta_t k_t k_t^\top \succeq 0$ ($\gamma_t, \beta_t \ge 0$) and $\Lambda = \mathrm{diag}(\lambda_i) \succeq \lambda_{\min} I$ ($\lambda_{\min} = 1/4$), guaranteeing uniqueness of $x^* = (H_t + \Lambda)^{-1} q$, quadratic energy optimality $\phi(x^* + \delta) - \phi(x^*) = \frac{1}{2}\delta^\top A \delta > 0$, and spectral condition bound $\kappa(H_t + \Lambda) \le 1 + \|H_t\|/\lambda_{\min} \le 1 + 4\|H_t\|$ (for $\Lambda = \lambda_{\min} I$).
   - Formalize and verify exact **Conjugate Gradient (`CG`)**: step energy descent $\phi(x_{k+1}) - \phi(x_k) = -\frac{1}{2}\frac{\|r_k\|^4}{p_k^\top A p_k} < 0$, full inductive residual orthogonality ($r_i^\top r_j = 0$) and $A$-conjugacy ($p_i^\top A p_j = 0$) for all $i \neq j$, linear independence of nonzero orthogonal vectors, constructive dimension ceiling ($\ge n+1$ vectors in $\mathbb{Q}^n$ dependent), and exact finite-$n$ termination ($r_k = 0$ in $\le n$ steps) verified across $n \in \{2, 3, 4, 6, 8, 12, 16\}$.
   - **Constructive `fla-org/flash-linear-attention` (`292cfdaf`) Bug Witnesses:**
     1. **`fixed-30` / Early-Truncation Residual Floor & Adaptive `eps=1e-4` Step Cut:** Explicit $n=4$ (`diag(1,10,100,1000)`) and $n=32$ (`diag(1^2..32^2)`) SPD witnesses where fixed truncation (`k=2` on $n=4$, `k=30` on $n=32$) fails relative tolerance $\|r_k\|^2 > 10^{-8}\|r_0\|^2$, while exact CG reaches $r_n = 0$; plus `16`-head `32x32` bimodal-head benchmark (`14` fast low-rank heads + `2` slow ill-conditioned heads) showing dynamic relative stopping ($\epsilon = 10^{-4}$) cuts mean CG steps from `30` by `>= 2.0x` (`30 -> 59/8 = 7.375` steps, `240/59 = 4.07x`).
     2. **`BF16-store` / Symmetric-Drift & SPD-Break + Stagnation Witness:** Explicit exact IEEE-754 `BF16` (`7`-bit mantissa RNE in pure $\mathbb{Z}/\mathbb{Q}$) witness $H_{\text{exact}} = [[1027/8, 515/256], [515/256, 65/2048]]$ (`det = 1795/65536 > 0`, SPD) whose `BF16` storage yields `det = -1/4096 < 0` (indefinite), asymmetric accumulation witness (`bf16(bf16(64+1/4)+1/4) = 64 != 64+1/2`), `BF16` CG residual oscillation/stagnation (`||r_k||^2/||r_0||^2 > 11` after 10 steps vs `0` in 2 exact steps), and exact rational $L D L^\top$ Cholesky/symmetry guard catching every violation.
     3. **`no-cap` / Condition Blowup & Screaming `b_gamma = 399/400` Bound:** Unregularized singular Gram witness ($\Lambda = 0$, $\det(H_t) = 0$) vs $\Lambda \succeq \frac{1}{4}I$, plus repeated-token `" "` screaming cap $0 \le \gamma_t \le b_\gamma = 399/400$ (`s_gamma = 1 - (1 - b_gamma) beta^2`) guaranteeing $(1 - b_\gamma) h_t \le \beta \implies \kappa(H_t + \frac{1}{4}I) \le 1601$ for all $t \ge 0$ (vs uncapped linear divergence $\kappa = 1 + 4t = 8001$ at $t=2000$).

2. **Pillar 2 — `2-DCA` Exact Eckart–Young–Mirsky Rank Obstructions & `Thms 4.1–4.3` / `Lemma C.1`:**
   - Formalize exact rational Frobenius orthogonal invariance $\|U E V^\top\|_F^2 = \|E\|_F^2$, exact rational Bessel orthogonal projection inequality, and the universal Abel-summation Eckart–Young lower bound $\|\Sigma - B\|_F^2 \ge \sum_{i=r+1}^n \sigma_i^2$ for all rank-$\le r$ matrices $B = L R^\top$ (with constructive rational nullspace basis via RREF + Gram–Schmidt).
   - Certify needle-in-a-haystack rank-$r$ collapse obstructions (`>= (n - r) c^2`) on $c I_n$, exact rational Hadamard-scaled orthogonal attention ($c \cdot \frac{1}{2}H_4$, $c \cdot \frac{1}{4}H_{16}$), and Vandermonde-Gram matrices, contrasted with `0` error when $\mathrm{rank}(M) \le r$ and `GRN-v1/v2` bypass exactness on $c I_n + u v^\top$.
   - Formalize `Theorems 4.1–4.3`, `Proposition 4.4`, and universal cleared-radical `Lemma C.1` (`2dr'_* + T'(T'-1)/2 = 2dr_*`, `GRN-v1/v2/v3` excess-risk gains $G_1, G_2$, and `k-DCA` `k=2` `T=24` `[anchor, mid_sum, prev_1, prev_2]` `6x` stack compression).
   - **Boundary:** Infinite-dimensional Gaussian `ReLU` expectations ($\pi(d+1)$) and nonlinear `rank_BN(f)` (Jacot 2023) remain outside pure-`Init` $\mathbb{Q}$.

3. **Pillar 3 — Algebraic & Precision Bridges (`CUES`, Cochain `ActGram-EF`, `HoloSphere S_fast`, `BF16/FP32`, `U8U8`/Freivalds, `Weft`, `Al-Kāshī`):**
   - Prove exact algebraic isomorphism between `MesaNet` $G_t (H_t + \Lambda)^{-1}$ ($\Lambda \ge 1/4$), `CUES` whitened edit $G (C + \Lambda)^{-1}$ (`ridge_rel = 1/20`), and $1/D$-floored `ActGram-EF` (`alpha = 1/16`, 1-cochain `sum_H = 2973/128`), plus `HoloSphere S_fast` (`gamma=9/10, eta=3/20`) as 1-step online GD limit vs exact `MesaNet` collinear-key optimality (`38/43` vs `21/80`), paired with the non-Abelian `CayleySU2` obstruction (`249856/117649 > 0`).
   - Certify `BF16` (`1/128`) vs `FP32` (`1/8388608`) recurrent memory precision cliff at $\kappa_{\max} = 1601$, `U8U8` `n <= 33025` overflow boundary + `GF(2^61 - 1)` Freivalds CG matvec fault detection, `Weft` `16 B` zero-drift spinor rollback, and `Al-Kāshī` `L = 1/625` 1D contraction vs multi-dim CG transient Euclidean residual spike `||r_1|| > ||r_0||` separation.

---

## 2. Verification Scope & Execution Modes

- **In-Script Gates (`verify_mesanet_2dca.py --check` / `--write` / `--test`):**
  1. `mesanet_2dca_spec.md` SHA-256 lock verification & strict JSON schema check (`parse_strict_json`, strict `type(a) is type(b)`).
  2. Python AST & host hygiene check (`0` float constants, `0` `/` Div nodes, `0` `**` Pow nodes, `0` bare `assert`, `0` `importlib`/`builtins`/dunder/wrapper bypasses, `0` CRLF, `0` host home-path leaks).
  3. Static Lean 4.36.0 audit: stateful comment/string/char/`r#"..."#`/interpolated lexer, zero `import`, zero banned tokens, `tomllib` `lakefile.toml` & `lake-manifest.json` (`packages = []`), `parse_lean_nat_defs` spec cross-binding, `20/20` theorem list & `VerifyAxioms.lean` match, pinned `axiom_audit.log` zero-axiom verification.
  4. Live Lean 4.36.0 kernel execution (`--live-lean`, default on `--write` and `--check`; `--static-lean` explicit opt-out for `--test`): isolated tempdir `lake build`, `lake env leanchecker --fresh MesaNetAnd2DCA`, and `lake env lean VerifyAxioms.lean` (`RC=0`, exact `axiom_audit.log` parity), leaving zero `.lake` in workspace.
  5. Pure-$\mathbb{Q}$ exact solver & independent verifier across Pillars 1–3 and `24/24` deep semantic must-fail controls.
  6. Mode-conditional `mesanet_2dca_certificate.json` and `REPORT.md` exact deterministic parity (`--check` fails closed on any drift).
- **External CLI Gates (executed outside `--write`/`--check`):**
  1. `3x` isolated `-I` (`-I -B`, `-I -O -B`, `-I -B -W error`) `verify_mesanet_2dca.py --check --json` bit-identical parity via `cmp -s` and live Lean `--live-lean --check --json`.
  2. `3x` isolated `-I` `verify_mesanet_2dca.py --test` full unit and negative-control suite.
  3. Clean working tree hygiene audit (`0` `.lake`, `0` `__pycache__`, `0` CRLF, `0` symlinks, `0` host-path leaks).

---

## 3. Verification Gates

- **`lean_zero_axioms_20_of_20`:** All `20/20` public theorems in `MesaNetAnd2DCA.lean` compile under `leanprover/lean4:v4.36.0` with `packages = []`, zero `import`, zero banned tokens, `leanchecker --fresh` `RC=0`, `VerifyAxioms.lean` `RC=0`, and `#print axioms` strictly `[]` (`Classical.choice = propext = Quot.sound = sorryAx = 0`).
- **`mesanet_spd_cg_and_fla_bugs`:** Exact SPD positivity/uniqueness, full CG Krylov orthogonality & `<= n` termination verified on `n in [2,3,4,6,8,12,16]`, Bug-1 `fixed-30` (`n=32`) & `k=2` (`n=4`) residual floor violations + `16`-head `32x32` bimodal `eps=1e-4` step cut `>= 2.0x` (`4.07x`), Bug-2 `BF16` indefinite/asymmetry/stagnation caught by exact $L D L^\top$ guard, and Bug-3 singular $\Lambda=0$ vs $\lambda_{\min} \ge 1/4$ + `b_gamma = 399/400` screaming cap ($\kappa \le 1601$) verified.
- **`dca_eckart_young_and_bridges`:** Universal Frobenius invariance + Eckart–Young lower bound verified on `n in [4,8,16]`, `H_4`/`H_16` Hadamard & Vandermonde matrices, exact `rank <= r` zero error & `GRN-v1/v2` bypass exactness, `Lemma C.1` cleared-radical identities + `2-DCA` `k=2` `6x` stack compression, and Pillar 3 (`CUES`/cochain/`S_fast`/`U8U8`/`BF16-FP32`/`Weft`/`Al-Kāshī`) bridges & obstructions verified.
- **`pure_q_ast_r5_24_parity_audit`:** `0` AST float/div/pow/assert/banned imports, `24/24` deep semantic must-fail controls killed, `--test` passes 100%, `3x -I` bit-identical parity holds, with `0` `.lake`, `0` `__pycache__`, `0` CRLF, and `0` leaks.

---

## 4. Machine-Readable Locked Configuration

```json
{
  "execution_mode": "cpu_only_pure_q_and_pure_init_lean436",
  "expected_r5_controls": 24,
  "gates": {
    "dca_eckart_young_and_bridges": "Eckart-Young Frobenius rank bounds on H4/H16/Vandermonde, GRN Thms 4.1-4.3 + Lemma C.1, 2-DCA k=2 compression, and CUES/Cochain/S_fast/U8U8/BF16-FP32/Weft/Al-Kashi bridges verified",
    "lean_zero_axioms_20_of_20": "All 20 public theorems compile under leanprover/lean4:v4.36.0 with packages=[], pass leanchecker --fresh RC=0, and print 0 axioms in VerifyAxioms.lean",
    "mesanet_spd_cg_and_fla_bugs": "Exact SPD/CG <=n termination verified across n<=16, Bug-1 fixed-30 floor + >=2x bimodal eps=1e-4 step cut, Bug-2 BF16 SPD/symmetry/stall caught by LDL^T guard, and Bug-3 lambda>=1/4 + b_gamma=399/400 screaming cap verified",
    "pure_q_ast_r5_24_parity_audit": "0 AST float/div/pow/assert/leaks, 24/24 R5 killed, and 3x -I bit-identical --check parity"
  },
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
    "module": "MesaNetAnd2DCA",
    "theorem_names": [
      "mesanet_outer_product_psd_universal",
      "mesanet_recurrence_preserves_spd_universal",
      "mesanet_spd_unique_solution_and_energy_min_universal",
      "mesanet_kappa_spectral_floor_bound_universal",
      "mesanet_cg_step_energy_descent_and_orthogonality_universal",
      "mesanet_cg_krylov_inductive_orthogonality_universal",
      "orthogonal_nonzero_dim_termination_universal",
      "fla_bug1_fixed_truncation_residual_floor_witness",
      "fla_bug2_bf16_spd_drift_and_cholesky_guard_witness",
      "fla_bug3_nocap_singular_and_screaming_bgamma_bound",
      "dca_orthogonal_frobenius_invariance_and_bessel_universal",
      "dca_eckart_young_diagonal_lower_bound_universal",
      "dca_eckart_young_rank_collapse_and_exact_regime",
      "dca_grn_excess_risk_compensation_universal",
      "dca_lemma_c1_iso_parameter_rank_bounds_universal",
      "dca_theorem_4_3_and_prop_4_4_tradeoff_universal",
      "bridge_cues_cochain_whitened_gram_equivalence_universal",
      "bridge_holosphere_sfast_vs_mesanet_exact_separation",
      "bridge_bf16_fp32_precision_floor_and_freivalds_u8u8",
      "bridge_weft_rollback_and_al_kashi_contraction"
    ],
    "toolchain": "leanprover/lean4:v4.36.0",
    "verify_module": "VerifyAxioms"
  },
  "oracle_class": "exact",
  "pillar1_spec": {
    "b_gamma_q": "399/400",
    "bf16_mantissa_bits": 7,
    "bimodal_head_count": 16,
    "bimodal_head_dim": 32,
    "bug1_early_dim": 4,
    "bug1_fixed30_dim": 32,
    "bug2_bf16_witness_h_q": [
      [
        "1027/8",
        "515/256"
      ],
      [
        "515/256",
        "65/2048"
      ]
    ],
    "cg_test_dims": [
      2,
      3,
      4,
      6,
      8,
      12,
      16
    ],
    "cg_tol_eps_q": "1/10000",
    "fixed_cg_steps": 30,
    "fp32_mantissa_bits": 23,
    "lambda_min_q": "1/4",
    "min_step_cut_factor": 2,
    "screaming_kappa_cap_q": "1601/1",
    "screaming_max_steps_t": 2000
  },
  "pillar2_spec": {
    "eckart_young_dims": [
      4,
      8,
      16
    ],
    "grn_v3_xi_den": 5,
    "hadamard_orders": [
      4,
      16
    ],
    "kdca_k": 2,
    "kdca_layers_t": 24,
    "kdca_stack_slots": 4,
    "lemma_c1_cases": [
      {
        "d": 16,
        "r_star": 10,
        "t": 4
      },
      {
        "d": 64,
        "r_star": 40,
        "t": 8
      },
      {
        "d": 512,
        "r_star": 256,
        "t": 24
      }
    ],
    "rank_caps": [
      1,
      2,
      4,
      8
    ],
    "vandermonde_dim": 4,
    "vandermonde_nodes_q": [
      "0/1",
      "1/2",
      "1/1",
      "2/1"
    ]
  },
  "pillar3_spec": {
    "cochain_alpha_q": "1/16",
    "cochain_sum_h_q": "2973/128",
    "cues_ridge_rel_q": "1/20",
    "freivalds_p_exp": 61,
    "kashi_contraction_L_q": "1/625",
    "sfast_eta_q": "3/20",
    "sfast_gamma_q": "9/10",
    "su2_commutator_sq_q": "249856/117649",
    "u8u8_max_n": 33025
  },
  "r5_controls": [
    "r5_p1_zero_lambda_singular_gram_rejected",
    "r5_p1_non_symmetric_h_rejected",
    "r5_p1_indefinite_matrix_cg_rejected",
    "r5_p1_cg_step_non_orthogonal_residual_rejected",
    "r5_p1_cg_step_non_conjugate_direction_rejected",
    "r5_p1_cg_energy_increase_rejected",
    "r5_p1_bug1_fixed30_false_convergence_rejected",
    "r5_p1_bug1_step_cut_below_2x_rejected",
    "r5_p1_bug2_bf16_indefinite_admitted_as_spd_rejected",
    "r5_p1_bug2_bf16_asymmetric_drift_missed_rejected",
    "r5_p1_bug3_uncapped_gamma_screaming_bound_rejected",
    "r5_p1_kappa_floor_violation_rejected",
    "r5_p2_eckart_young_rank_violation_rejected",
    "r5_p2_non_orthogonal_transform_frobenius_rejected",
    "r5_p2_grn_excess_risk_mismatch_rejected",
    "r5_p2_lemma_c1_violated_budget_rejected",
    "r5_p2_kdca_invalid_slot_compression_rejected",
    "r5_p3_non_unitary_su2_smuggled_rejected",
    "r5_p3_freivalds_corrupt_matvec_missed_rejected",
    "r5_p3_u8u8_overflow_n33026_admitted_rejected",
    "r5_p3_bf16_precision_floor_bypass_rejected",
    "r5_lean_forbidden_axiom_classical_choice",
    "r5_lean_forbidden_sorry_token",
    "r5_spec_sha_or_report_parity_tamper"
  ],
  "schema": "math0.mesanet_2dca_spec.v1",
  "study": "mesanet-2dca-cg-obstructions",
  "title": "Exact Pure-Init Lean 4.36.0 & Pure-Q Analysis of MesaNet CG (fla-org Bugs) & 2-DCA Eckart-Young Rank Obstructions"
}
```
