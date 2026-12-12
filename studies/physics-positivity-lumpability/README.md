# EFT Positivity-Cone Exclusion (`P6`) & Coarse-Graining Lumpability (`P11`)

Dispersion positivity bounds on effective field theory (EFT) Wilson coefficients and exact Markovian coarse-graining lumpability are both cone-and-contraction questions in disguise. One asks whether a tuple of low-energy moments $(c_2, c_3, c_4, \dots)$ lies inside the Stieltjes moment cone of positive ultraviolet spectra—or admits an exact Farkas dual polynomial separating it from every causal, unitary completion. The other asks whether a coarse-graining surjection $\Pi$ commutes with microscopic evolution $\Phi_{\mathrm{micro}}$ against a contractive macroscopic evolution $\Phi_{\mathrm{macro}}$, and how the one-step defect $\delta = \|\Pi\Phi_{\mathrm{micro}} - \Phi_{\mathrm{macro}}\Pi\|_1$ telescopes across arbitrary horizon $T$ while coarse-graining monotonically collapses $\ell_1$ distinguishability.

Both parts sit here in `Foundation-0/math0` rather than in a standalone repository for a plain reason: the underlying inequalities—Hankel/Stieltjes moment positivity, quadratic Farkas exclusion, Kemeny–Snell lumpability, and data-processing monotonicity—are classical foundations (`N0/N1`). What this study adds is a completely constructive, zero-axiom Pure-`Init` Lean `4.36.0` formalisation (`28/28` public theorems depending on literally `[]` axioms, cold-replayed by `leanchecker --fresh`), paired with an exact-$\mathbb{Z}/\mathbb{Q}$ rational certificate generator and a zero-shared-code verifier (`measured_live_experiment = false`).

## Scope & Honest Accounting

- **Novelty tier:** `N0/N1` constructive foundations (classical dispersion moment inequalities and Markov coarse-graining bounds mechanised without Mathlib, `propext`, `Classical.choice`, or `Quot.sound`).
- **Verification basis:** Exact Pure-`Init` Lean `4.36.0` kernel proofs (`leanchecker --fresh RC=0`) plus exact-$\mathbb{Q}$ Python certificates (`fractions.Fraction`, zero floats, zero bare `assert`s) cross-checked bit-for-bit across `-I -B`, `-I -O -B`, and `-I -B -W error`.
- **Empirical claim boundary:** `measured_live_experiment = false`. No physical apparatus, laboratory scattering data, or floating-point PDE solver is claimed here; every witness is exact over $\mathbb{N}$ or $\mathbb{Q}$.

## Formalised Core (`PhysicsPositivityLumpability.lean`)

Every audited public theorem in `VerifyAxioms.lean` (`28/28`) depends on zero axioms (`[]`) and builds with `-DwarningAsError=true` and zero `sorry`/`omega`/`simp`:

1. **`P6` — Discrete Stieltjes/Hankel Positivity & Farkas Exclusion (`12` theorems):**
   - Non-negativity of cleared-denominator moments $c_2, c_3, c_4$ for arbitrary finite positive spectra `L : List SpectralTerm`.
   - Sharp single-mass boundary equality $c_2 c_4 = c_3^2$ (`p6_single_mass_hankel_sharp_eq`).
   - Universal Hankel PSD ($c_3^2 \le c_2 c_4$, `p6_hankel_psd_universal`) and shifted Stieltjes PSD ($c_4^2 \le c_3 c_5$, `p6_shifted_stieltjes_psd_universal`) for arbitrary spectra.
   - Universal Farkas soundness: whenever $\beta^2 \le 4\alpha\gamma$, every positive UV spectrum satisfies $\beta c_3 \le \alpha c_2 + \gamma c_4$ (`p6_farkas_certificate_soundness`), so any strict violation rules out all positive UV completions (`p6_farkas_exclusion_contradiction`).
   - Canonical Farkas builder soundness for any Hankel-violating tuple with $c_2 > 0$ (`p6_canonical_farkas_sound`, `p6_hankel_violation_excluded_by_farkas`) and concrete acausal exclusion of $(1, 2, 3)$ via $(4, 4, 1)$ (`p6_concrete_acausal_1_2_3_excluded`).
2. **`P11` — Commutative Coarse-Graining Lumpability Telescope (`4` theorems):**
   - Contraction stability under arbitrary iteration $T$ (`p11_contraction_iter_sound`).
   - Universal $T$-step commutation telescope `dist (pi (micro^T x)) (macro^T (pi x)) <= T * delta` (`p11_lumpability_commutation_telescope`).
   - Exact lumpability corollary ($\delta = 0 \implies$ zero error at every horizon $T$, `p11_exact_lumpability_zero_error`) and defect monotonicity (`p11_lumpability_defect_monotone`).
3. **Finite-Capacity $\ell_1$ Monotonicity & Stochastic Contraction (`10` theorems):**
   - Constructive `natAbsDiff` metric axioms and coordinate-sum data-processing inequality (`natAbsDiff_add_le`).
   - Universal arbitrary-partition coarse-graining monotonicity `l1CoarsePartition partition <= l1FinePartition partition` (`p11_general_coarse_graining_monotonicity`), concrete 4-to-2 projection bound, strict intra-block capacity loss witness (`0 < 2`), and exact 2×2 scaled column-stochastic $\ell_1$ contraction (`p11_scaled_stochastic_2x2_contraction`).
4. **Diminishing-Returns Layer-Peeling Stop Witness (`2` theorems):**
   - Exact finite yield partition $(8, 4, 3, 0, 0) = 15$ halting cleanly at Layer 4+ (`physics_peel_total_buildable_eq_15`, `physics_peel_yield_monotone_and_halts`).

## Exact-$\mathbb{Q}$ Oracle & Independent Verifier

- **`physics_positivity_lumpability_oracle.py`** computes exact rational certificates (`physics_positivity_lumpability_cert.json`) across:
  - `4` positive UV spectra (single-mass sharp boundary $\det H_2 = 0$, two-mass $H_2$-interior/$H_3$-boundary, three- and four-mass full interiors) checked against exact Lagrange double-sum and Vandermonde triple-sum SOS identities with zero residual and zero false exclusions.
  - `7` three-moment acausal/non-unitary tuples plus `1` higher-order degree-4 SOS witness passing $\det H_2 > 0, \det S_2 > 0$ while failing $\det H_3 < 0$ ($v^\top H_3 v = -1/16$).
  - `3` exact reversible 4-state Markov chains under detailed balance with the same stationary distribution $\pi = (1/3, 1/3, 1/6, 1/6)$ and equilibrium-averaged $\Phi_{\mathrm{macro}}$: quotient-symmetrised ($\|R\|_1 = 0$, zero error for $T=1\dots 8$), broken-symmetry ($\|R\|_1 = 1/4$), and slow intra-block mixing ($\|R\|_1 = 1/4$ with strictly larger $T=2$ memory leakage).
  - `4` distribution pairs confirming $\|\Pi p - \Pi q\|_1 \le \|p - q\|_1$ with tight inter-block equality and complete intra-block horizon collapse.
- **`test_physics_positivity_lumpability.py`** imports nothing from the oracle, re-checks AST hygiene (zero floats, zero bare `assert`s), canonical JSON SHA-256, all `P6` and `P11` invariants from scratch, and `4/4` negative mutation controls.

## Reproducing Locally

```bash
cd studies/physics-positivity-lumpability

# 1. Pure-Init Lean 4.36.0 build, 28/28 [] axiom audit, and cold kernel replay
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh PhysicsPositivityLumpability

# 2. 3-mode isolated exact-Q oracle parity + independent verifier
PYTHONDONTWRITEBYTECODE=1 python3 -I -B physics_positivity_lumpability_oracle.py | diff -u physics_positivity_lumpability_cert.json -
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B physics_positivity_lumpability_oracle.py | diff -u physics_positivity_lumpability_cert.json -
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error physics_positivity_lumpability_oracle.py | diff -u physics_positivity_lumpability_cert.json -

PYTHONDONTWRITEBYTECODE=1 python3 -I -B test_physics_positivity_lumpability.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B test_physics_positivity_lumpability.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error test_physics_positivity_lumpability.py
```
