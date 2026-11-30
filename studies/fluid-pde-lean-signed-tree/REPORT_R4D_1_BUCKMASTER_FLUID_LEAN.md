# Round 4D Arm R4D-1 (`AUDIT-052`): Cross-Repo Lean 4 Forensic Tomography of `tristanbuckmaster/{navier-stokes,fluid_lean}` vs. `openai/NavierStokesAndEuler` & Pure-$\mathbb{Q}$ `SignedTree` Multifrontal Schur-Complement Certifier

> **Audit ID:** `AUDIT-052` (`SF-01 #24` $\cap$ `SF-04` $\cap$ `AUDIT-002`/`015R`/`027`/`041`)  
> **Owner:** `spectral-prover` (Wave 2 — Round 4D, Arm R4D-1)  
> **Oracle Class:** `exact+anchor` (100% pure Python 3 stdlib `int` + `fractions.Fraction`; **ZERO floats** anywhere in code or emitted JSON; **ZERO bare `assert`s**)  
> **Honest Law-4 Novelty Rating:** **`N1`** (commit-pinned empirical 3-repo Lean 4 / Comparator forensic audit recorded as an external record + exact pure-$\mathbb{Q}$ executable verifier & adversarial refutation suite for Alpöge–Buckmaster's multifrontal `Certificate.SignedTree` Schur-complement coercivity engine; all upstream mathematical proofs quarantined as `N0`)  
> **External Governance:** Strictly **READ-ONLY** on all external repositories (`0` external PRs, issues, or comments).

---

## 0. Executive Summary

> **Standalone vs. External Audit Boundary:** In standalone `math0`, external third-party Lean 4 repositories (`tristanbuckmaster/navier-stokes`, `tristanbuckmaster/fluid_lean`, `openai/NavierStokesAndEuler`) are **not vendored**. Running `buckmaster_fluid_lean_audit.py` and `test_r5_buckmaster_fluid_lean.py` in this tree recomputes **100% of Parts 2–4 live** (pure-$\mathbb{Q}$ `SignedTree` multifrontal Schur-complement verifier, `6/6` adversarial mutants, Nov 20 weight shift, 2D Kuhn/Sperner parity, `10/10` R3 controls, and full `canonical_sha256` integrity against `buckmaster_fluid_lean_certificate.json`), while Part 1 explicitly emits `"external_repos_verified_in_this_run": false` (and fails closed with `FileNotFoundError` under `--require-live-repos`). Section 2 below records the externally executed `AUDIT-052` forensics snapshot (counts not vendored) against the pinned third-party commits.

We perform a commit-pinned, zero-false-positive forensic audit across the three landmark fluid-PDE formalization repositories below and their `comparator*.json` configurations (external record; file/line counts are not vendored and not recomputed in standalone `math0`):
1. **`tristanbuckmaster/navier-stokes`** (`ad53419de079eb8f95f60313473374624a348546`, pushed `2026-11-20`, Lean `v4.33.1`, L. Alpöge & T. Buckmaster — conditional formalization of **unforced 3D Navier–Stokes** finite-time blow-up on $\mathbb{R}^3$ and $\mathbb{T}^3$ via a backward discretely self-similar profile with 19-fold azimuthal symmetry).
2. **`tristanbuckmaster/fluid_lean`** (`d0124689230b58b4f86e7b90ac59de06404b3b6b`, pushed `2026-09-08`, Lean `v4.32.2`, Claude / Anthropic under L. Alpöge — three unconditional **forced** blow-up formalizations: `affinecore`, `boussinesq-blowup`, `euler-blowup`).
3. **`openai/NavierStokesAndEuler`** (`f9e8bc5b38b6e212696e8a30e3e91517af887bbd`, pushed `2026-09-10`, Lean `v4.34.0-rc2`, GPT-6 Astra / Codex — unconditional **forced** 3D Navier–Stokes Clay alternatives (C)/(D) and **unforced** 3D Euler blow-up).

**Five Verified Findings:**
1. **Zero Proof-Body Trust Escapes (external `aletheia v1.2.0 --lean-audit` record):** the external audit of the three pinned clones recorded `0` `sorry` / custom `axiom` / `native_decide` / `debug.skipKernelTC` / `implemented_by`/`extern`/`unsafe`/`partial def` outside the intentional Comparator Challenge specification files. Those counts come from the unvendored external clones and are **not recomputed in standalone `math0`**.
2. **`CS-10` Comparator Config & External-Kernel Trust Gap (external record):** the external run recorded `enable_nanoda: false` on all of `tristanbuckmaster/navier-stokes`' `comparator*.json` files (comparator audit failing there, passing on the other two repos) and `0` `decide +kernel` calls in `navier-stokes` versus thousands inside `fluid_lean`'s kernel-closed interval certificates. Counts are from the unvendored clones and **not recomputed in standalone `math0`**.
   - **Unrebuilt 20-Nov-2026 Patch:** `README.md:45–49` of `navier-stokes` discloses that the 20 November 2026 cell-layer patch (`modeWeight` changed from $m^2+\frac14$ to $(|m|+\frac12)^2$) **was not rebuilt** when assembled; the exact rational algebra $(|m|+\frac12)^2 - (m^2+\frac14) \equiv |m| \ge 0$ (strictly relaxing the azimuthal remainder bound for all $m \neq 0$, e.g. by exact factor **`1521/1445`** at Appendix C's $\kappa = 19$) **is recomputed live in-tree** (Part 3, `nov20_weight_shift`).
3. **Exact Pure-$\mathbb{Q}$ Verification of Alpöge–Buckmaster's Multifrontal `Certificate.SignedTree` Coercivity Engine (`CellLayerChallenge.lean:2051–2210`, `SF-01 #24`):**
   We extract the exact finite-dimensional spectral core of `tristanbuckmaster/navier-stokes` — a **multifrontal sparse Schur-complement elimination tree (`SignedTree`)** with weighted-Gershgorin enclosures (`PassesRealNodeEnclosure`), telescoping `NullPair` (`+N, -N`) balancing, positive/negative columns $F_+, F_-$, and root-count guard `|Column| <= |B|` (`PassesPivotCount`) — and implement a zero-float verbatim pure-$\mathbb{Q}$ verifier:
   - Certifies both an **exact zero-slack 3-node multifrontal tree with `NullPair` cancellation** and a **perturbed weighted-Gershgorin interval-enclosure tree** ($E, F \ge 0$, $R_\nu \neq 0$, non-uniform weights $w_j > 0$), proving via exact first-nonzero-pivot 1x1/2x2 hyperbolic symmetric congruence inertia (`AUDIT-041`) and Bareiss leading minors (`AUDIT-027`) that $M_{\mathrm{total}} \succeq D_{\mathrm{slack}} - F_- F_-^\top$, global inertia is `(4, 0, 2)` (`n_- = 2 \le |B| = 2`, `n_+ = 4 \ge |A| = 4`), the restriction to $\ker(F_-^\top)$ is strictly PD `(4, 0, 0)` (all `4/4` leading minors $> 0$, `R_opt = R_{H4} = 4`), positive `AUDIT-002 R_opt` holds on $M_{\mathrm{total}}$, and inertia is `0`-residual $O(6, \mathbb{Q})$ Householder invariant.
   - Kills **`6/6` adversarial `SignedTree` mutants** (violating `row_bound`, `slack_le`, `root_front_nonneg`, `column_count > |B|`, `every_variable_pivoted`, and `error_matrix_nonneg`), proving every clause of `PassesRealNodeEnclosure` and `PassesPivotCount` is load-bearing.
4. **Exact 2D Sperner Grid-Simplex Witness for `FixedPointBox.lean:49–61` (`AUDIT-015R` Bridge):** Pure-$\mathbb{Q}$ verification of the discrete Kuhn-triangulation Sperner labeling (`lab x i := x i != 0 ∧ f(pt x) i <= pt x i`) on $[0, 1]^2$ at odd resolution $p = 7$ (`98` Kuhn simplices), certifying exact odd parity (`1` complete simplex) enclosing the unique rational fixed point `(1/2, 1/2)`.
5. **Bidirectional Symbiosis:** Documents concretely how `fluid_lean`'s `decide +kernel` fixed-point rational tables + our `AUDIT-027` Reduced Bareiss PSD / `AUDIT-015R` Bernstein box certifiers provide a direct zero-float blueprint for replacing external Arb/FLINT verification of `SignedTree` enclosures with kernel-decided rational certificates.

---

## 1. Strict Law-4 `N0` Prior-Art Quarantine

All PDE theorems, Lean 4 formalizations, Brouwer/Sperner fixed-point theory, Gershgorin circle / Sylvester inertia / multifrontal LDL$^\top$ theory, and the upstream repositories (`tristanbuckmaster/navier-stokes`, `tristanbuckmaster/fluid_lean`, `openai/NavierStokesAndEuler`) are quarantined as **`N0`**. The honest **`N1`** contribution of `AUDIT-052` is the commit-pinned empirical 3-repo `aletheia v1.2.0` forensic comparison, the verbatim pure-$\mathbb{Q}$ executable `SignedTree` Schur-enclosure & Sperner verifier, and the adversarial mutant refutation suite.

---

## 2. External Three-Repo Forensic Comparison (External `AUDIT-052` Record — Not Recomputed In Standalone `math0`)

The pinned external audit targets were `tristanbuckmaster/navier-stokes` (`ad53419de079eb8f95f60313473374624a348546`, Lean `v4.33.1`), `tristanbuckmaster/fluid_lean` (`d0124689230b58b4f86e7b90ac59de06404b3b6b`, Lean `v4.32.2`), and `openai/NavierStokesAndEuler` (`f9e8bc5b38b6e212696e8a30e3e91517af887bbd`, Lean `v4.34.0-rc2`). The per-file / per-line / comparator / `decide +kernel` / `sorry` counts from that external `aletheia v1.2.0` run are not vendored in `math0` and are **not reproduced here**; receipts from external tools or corpora that are not vendored in this repository are not reproducible from it — the in-repo test suite and tamper matrix are the reproducible evidence.

### Key Architectural & Trust-Boundary Contrast (qualitative, external record)
- **Mathematical Scope:** `fluid_lean` proves **forced** 2D Boussinesq & 3D Euler blow-up unconditionally; `openai/NavierStokesAndEuler` proves **forced** 3D Navier–Stokes (Clay alternatives (C)/(D)) and **unforced** 3D Euler unconditionally; `tristanbuckmaster/navier-stokes` proves **unforced** 3D Navier–Stokes (disproving Clay (A)/(B)) **conditionally on `CellSystemCondition`**, whose numerical certificate and 128-bit Arb/FLINT interval checker are external and not yet released.
- **20-Nov-2026 Unrebuilt Patch (`navier-stokes/README.md:45–49`):** `modeWeight k = |k| + 1/2` satisfies $(|m|+\frac12)^2 - (m^2+\frac14) = |m| \ge 0$, relaxing `AzimuthalBounded` by exact factor **`1521/1445`** at $\kappa = 19$ — this exact rational factor **is** recomputed live in-tree (Part 3). The textual sync across `AdjointRemainderAzimuthalParts.lean`, `AdjointRemainderAzimuthal.lean`, `CellLayerChallenge.lean`, and `StatementDefs.lean` is an external-record observation; the formal kernel rebuild of the patched tree remains pending.

---

## 3. Multifrontal `SignedTree` Schur-Complement Verifier (`SF-01 #24`)

From `CellLayerChallenge.lean:2089–2210`, each node $\nu$ of `SignedTree A B` satisfies
$$R_\nu := M_\nu - D_{\mathrm{piv}}(\delta_\nu) - F_{+,\nu} F_{+,\nu}^\top + F_{-,\nu} F_{-,\nu}^\top - S_\nu, \qquad w_i \sum_j \frac{|(R_\nu)_{ij}| + E_{ij} + F_{ij}}{w_j} \le r_i,$$
with `slack(ν, j) <= δ_ν(j) - r_j` (`slack > 0`), `front[root] >= 0`, every variable pivoted, and `|Column| <= |B|`. Telescoping all internal fronts and cancelling `NullPair (+N, -N)` pairs proves
$$M_{\mathrm{total}} = \sum_{l \in \mathrm{Leaves}} L_l \;\succeq\; D_{\mathrm{slack}} - F_- F_-^\top \quad \Longrightarrow \quad n_-(M_{\mathrm{total}}) \le |B|, \;\; M_{\mathrm{total}}|_{\ker(F_-^\top)} \succ 0.$$

- **Exact 3-Node Tree (`|A|=4, |B|=2`, `1` `NullPair`, `2` negative columns):** `PassesRealNodeEnclosure` & `PassesPivotCount` PASS; global inertia `(4, 0, 2)`, surplus PSD `(4, 2, 0)`, restricted $\ker(F_-^\top)$ strictly PD `(4, 0, 0)` (all `4/4` leading Bareiss minors $> 0$, `R_opt = R_{H4} = 4`), positive `AUDIT-002 R_opt` on $M_{\mathrm{total}}$, `0`-residual $O(6, \mathbb{Q})$ Householder invariant.
- **Perturbed Weighted-Gershgorin Tree ($E, F \ge 0$, $R_\nu \neq 0$, non-uniform $w > 0$, `max_gershgorin_ratio = 1`):** PASSES all enclosure bounds; global inertia `(4, 0, 2)`, surplus PSD `(6, 0, 0)`, restricted $\ker(F_-^\top)$ strictly PD `(4, 0, 0)`.
- **Adversarial Mutant Suite:** **`6/6` KILLED** (`row_bound`, `slack_le`, `root_front_nonneg`, `column_count > |B|`, `every_variable_pivoted`, `error_matrix_nonneg`), plus `6` additional structural/enclosure mutant tests in `test_r5_buckmaster_fluid_lean.py` and `10/10` R3 type/domain negative controls.

---

## 4. Exact Reproduction Commands (4-Mode Isolated `-I` R4 + Certificate Integrity)

- **Standalone Certificate (`buckmaster_fluid_lean_certificate.json`):** `canonical_sha256 = e392f987c51719f3b8f3c0311a1cd84b2609b41799c4f0133d70721b33774e3b` (matches live standalone `run_all_audits()` directly; verified in `test_05_certificate_file_integrity_and_zero_floats`).
- **4-Mode Isolated `-I` Stdout SHA-256 (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`):**
  - `buckmaster_fluid_lean_audit.py`: `5c359cb3773f6ddd8e6926368fce5be128962cc94674b5bfdda4ef55fa91ccfc`
  - `test_r5_buckmaster_fluid_lean.py`: `9f3cb0fe3353b04c26d275cd8613ade6f51296584ad4e0727330888a664fb067` (`5/5` tests OK, including fail-closed `--require-live-repos` refusal when external clones are absent).

```bash
for f in "-I -B" "-I -O -B" "-I -B -W error" "-I -O -B -W error"; do
  PYTHONDONTWRITEBYTECODE=1 python3 $f buckmaster_fluid_lean_audit.py | sha256sum
  PYTHONDONTWRITEBYTECODE=1 python3 $f test_r5_buckmaster_fluid_lean.py 2>/dev/null | sha256sum
done

# Fail-closed check when external third-party Lean 4 clones are absent (exits nonzero):
PYTHONDONTWRITEBYTECODE=1 python3 -I -B buckmaster_fluid_lean_audit.py --require-live-repos
```
