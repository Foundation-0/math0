# Beyond-2D Tensors, Active-Pixel Silicon-Hypersphere, Klein $V_4$ Codon Torus, & Al-Bīrūnī Stereographic Invariants — Pure-`Init` Lean 4.36.0 & Pure-$\mathbb{Q}$ Study

Self-contained, zero-dependency Python (`int` / `fractions.Fraction`) and pure-`Init` **Lean 4.36.0** (`0` Mathlib, `0` Std, `0` external dependencies, `0` `sorry`, `0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`) formalization and exact verification suite (`22/22` zero-axiom theorems, `20/20` adversarial R5 negative controls).

## Summary of Exact Formalizations & Witnesses

1. **Pillar 1 — Beyond-2D Tensor Algebras & Niemeier Lattice $A_8^3$ (`8` zero-axiom Lean theorems):**
   - Exact `Monarch-2` factorization (`monarch2_factorization_eq_dense`, `1/8` compression `8192 < 65536`) and `TT` ($\chi=2$) Kronecker-sum parameter reduction (`tt_rank2_kronecker_sum_and_param_reduction`).
   - Even Clifford algebra $\mathrm{Cl}^+(3,0) \cong \mathbb{H}$ (`clifford_even_cl30_iso_quaternion`) and `SU(2) -> SO(3)` exact integer-scaled double-cover homomorphism (`su2_to_so3_double_cover_homomorphism`).
   - Constructive Cayley–Dickson octonions $\mathbb{O}$ over $\mathbb{Z}^8$: Degen eight-square norm preservation (`octonion_degen_eight_square_norm`) and explicit Fano-plane non-associativity `[e_1, e_2, e_4] = 2 e_7 != 0` breaking parallel prefix scans (`octonion_fano_nonassoc_and_scan_obstruction`).
   - 24D Niemeier lattice $A_8^3$: exact `8x8` Cartan determinant `9`, `216` norm-2 roots, ternary glue code $|G_{\text{glue}}| = 27$ with even norm $\ge 4$ and overlattice `det = 1`, contrasted against Leech $\Lambda_{24}$ (`0` norm-2 roots, `196,560` minimal norm-4 vectors; `niemeier_a8_cartan_and_216_roots`, `niemeier_a8_cubed_glue_unimodular_and_even`).
2. **Pillar 2 — Active-Pixel Silicon-Hypersphere ($T^2 \hookrightarrow S^3 \to S^2$), `Cayley 2x2`, & Wave-Grid (`7` zero-axiom Lean theorems):**
   - Rational Clifford torus embedding $T^2 \hookrightarrow S^3$ (`clifford_torus_s3_embedding_exact`) and Hopf fibration $S^3 \to S^2$ mapping $T^2$ to the equator $z=0$ (`hopf_s3_to_s2_rational_and_clifford_equator`).
   - Rational `Cayley 2x2` $SO(2)$ isometry & group composition (`cayley_2x2_so2_isometry_and_group_law`), acute cone vs antipodal sign-flip obstruction (`cayley_acute_cone_and_antipodal_obstruction`), and zero drift over $10^4$ steps vs Euler blowup and integer-emulated IEEE-754 binary32 drift (`euler_step_blowup_vs_cayley_conservation`).
   - Conformal stereographic metric positivity (`conformal_stereographic_metric_positivity`) and discrete periodic torus Laplacian zero-sum + symplectic Verlet energy conservation (`torus_laplacian_zero_sum_and_discrete_wave_energy`), backed by a pure-$\mathbb{Q}$ $16\times 16$ spatial vs spectral $H_{16}$ active-pixel wave-grid benchmark.
3. **Pillar 3 — Klein $V_4$ Codon Torus Decomposition (`4` zero-axiom Lean theorems):**
   - Exact orthogonal Klein $V_4$ irrep decomposition `1056 + 1024 + 1024 + 992 = 4096` (`klein_v4_group_and_irrep_dimensions`), commuting dinucleotide envelope projector `496 + 3600 = 4096` (`klein_v4_envelope_projector_commutation_and_rank`), exact rational invariants `447/512`, `1/32`, `705/256`, and U-statistic debiasing (`klein_v4_isotropy_447_512_and_palindromic_1_32`, `klein_v4_wobble_norm_705_256_and_u_stat_debias`), with explicit statistical quarantine of confounded phylogenetic/numerology claims.
4. **Pillar 4 — Al-Bīrūnī Stereographic Projection & `2/1` Flat-Lattice Obstruction (`3` zero-axiom Lean theorems):**
   - Exact rational stereographic north/south-pole sphere invariants (`biruni_asturlab_stereographic_sphere_invariant`), circle-to-line/circle pullback & conformal rim stretch (`biruni_stereographic_circle_line_and_rim_blowup`), and the Al-Bīrūnī–Ibn Sīnā `2/1` flat-lattice diagonal obstruction ($M^2 \ne 2N^2$, `biruni_ibn_sina_flat_diagonal_2_to_1_obstruction`), anchored by `biruni_corpus_manifest.json`.

## Reproducing All Checks

Requires Python 3.11+ (standard library only) and `leanprover/lean4:v4.36.0` (`lean` / `lake` / `leanchecker`) for live Lean kernel replay.

```bash
cd studies/hypersphere-tensors-torus

# 1. Live Lean 4.36.0 lake build + leanchecker --fresh + VerifyAxioms + exact oracle parity across 3x -I modes
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_hypersphere_tensors_torus.py --live-lean --check --json
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_hypersphere_tensors_torus.py --check --json
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_hypersphere_tensors_torus.py --check --json
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_hypersphere_tensors_torus.py --check --json

# 2. Full unit, wave-grid, AST hygiene, and 20/20 R5 negative-control suite
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_hypersphere_tensors_torus.py --test
```
