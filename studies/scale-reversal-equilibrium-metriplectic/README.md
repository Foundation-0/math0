# Scale reversal, equidistant equilibrium and time-quotient flow

This study asks when changing a scale changes the answer. It uses mathematical proofs and exact examples to connect the size of an object, the shape of an equilibrium and the memory of a moving system.

A small device may cost more to keep steady and a large one more to carry. Add the costs and the result can be U-shaped. If a budget cuts that curve twice, there is a window of usable sizes. With a discrete menu of sizes, even an open window can contain none. Dividing a three-term force by its positive middle factor gives the same threshold question, subject to the allowed range of distances.

A restoring force points outward on one side of equilibrium and inward on the other. Around one centre this picks a distance. The ruler determines the shape, which can be a circle or a diamond.

For six identical charges on a sphere, the optimal arrangement is an octahedron. It attains the unordered Coulomb energy bound $6\sqrt{2}+3/2$. Closing the gaps between samples of a circle still leaves a choice of how to connect them. Axis-aligned stairs approach the circle while keeping length $8R$.

A camera that records only the spread of dye loses the velocities needed to predict the next picture. In the reversible model, turning those velocities around pairs an entropy rise with a fall. This is Loschmidt reversal. The clock question is separate. The Schwarzschild lapse for a hovering clock tends to zero in the usual coordinates, while a freely falling clock crosses the horizon in finite proper time.

A symmetric linear gradient flow has real modes and cannot sustain an intrinsic oscillation. A smooth nonlinear gradient can spiral inward even as its energy falls.

A spin gives a model with two parts. The Landau–Lifshitz–Gilbert (LLG) equation turns the spin and damps its energy. A GENERIC extension adds a reservoir so the turn preserves total energy and damping converts spin energy into heat while raising entropy. The combination of reversible and dissipative motion is called metriplectic.

In a fixed plane, a turn preserves amplitude and a factor $0<c<1$ shrinks it. That shrinkage limits the buildup of errors from repeated kicks, but it also erases part of the stored signal.

The proxy cost $L(c)=A/(1-c)+B/c$ prices both effects. For $A,B>0$ its unique minimum is $(\sqrt A+\sqrt B)^2$ at $c=\sqrt B/(\sqrt A+\sqrt B)$. The substitution $r=(1-c)/c$ gives $L=A+B+A/r+Br$, bringing the problem back to the first budget window.

| Study | Lean theorems | Exact rational checks |
|---|---:|---:|
| [Scale reversal](SCALE_REVERSAL_DUALITY.md) | 40 | 882 |
| [Equidistant equilibrium](EQUILIBRIUM_EQUIDISTANCE.md), including the closed-path lemma | 62 | 4,026 |
| [Time reversal and metriplectic flow](TIME_QUOTIENT_METRIPLECTIC.md) | 54 | 14,379 |
| Total | 156 | 19,287 |

## Reproduce the checks

Run both blocks from the repository root. The Lean block uses the version in `lean/lean-toolchain` (4.33.1) and the Mathlib revision in `lean/lake-manifest.json`. With the project's pinned dependencies and their build cache in place, the Python runs and Lean checks work offline.

```bash
set -euo pipefail
study=studies/scale-reversal-equilibrium-metriplectic
out=$(mktemp -d)
trap 'rm -r "$out"' EXIT
for name in scale_reversal_duality equilibrium_equidistance time_quotient_metriplectic; do
  script="$study/verify_$name.py"
  python3 -I -B "$script" >"$out/normal" 2>"$out/normal.err"
  python3 -I -O -B "$script" >"$out/optimized" 2>"$out/optimized.err"
  python3 -I -B -W error "$script" >"$out/strict" 2>"$out/strict.err"
  for mode in normal optimized strict; do test ! -s "$out/$mode.err"; done
  cmp "$out/normal" "$out/optimized"
  cmp "$out/normal" "$out/strict"
  printf '%s ' "$name"
  sha256sum <"$out/normal"
done
```

| Verifier | SHA-256 of stdout in all three modes |
|---|---|
| `verify_scale_reversal_duality.py` | `56566188012e97a03223f5890304ebeebba1780bc83ec57ad5e25ed8e3567ca1` |
| `verify_equilibrium_equidistance.py` | `ff6030b866595b06594cd1da57f7292d52ed0aabf9af3145de56ef136d6098a9` |
| `verify_time_quotient_metriplectic.py` | `8622b5ef3dad63ffc9a31c1f2d5b741c7707d772b2e89308eb6f1b5b4070c136` |

```bash
(
  set -euo pipefail
  cd lean
  out=$(mktemp -d)
  strict_config=$(mktemp --suffix=.toml .math0-check.XXXXXXXX)
  trap 'rm -r "$out" "$strict_config"' EXIT
  sed '/^\[leanOptions\]/i moreLeanArgs = ["-DwarningAsError=true"]\n' lakefile.toml >"$strict_config"
  modules=(ScaleReversalDuality EquilibriumEquidistance PureGradientFlow TimeQuotientMetriplectic)
  targets=()
  sources=()
  for module in "${modules[@]}"; do
    targets+=("+Math0.$module")
    sources+=("Math0/$module.lean")
    printf 'import Math0.%s\n' "$module"
  done >"$out/AxiomAudit.lean"
  lake -f "$strict_config" build "${targets[@]}"
  awk '
    FNR == 1 { nested = "" }
    /^namespace Math0\./ { prefix = $2 "." }
    /^namespace H2$/ { nested = "H2." }
    /^theorem / {
      name = $2
      if (name !~ /^Math0\./) name = prefix nested name
      print "#print axioms " name
    }
  ' "${sources[@]}" >>"$out/AxiomAudit.lean"
  lake env lean -DwarningAsError=true "$out/AxiomAudit.lean"
)
```

The final command prints one report per theorem. The only dependencies it reports are `propext`, `Classical.choice` and `Quot.sound`. The inventory covers all 195 declarations extracted from the four source files, including 39 definitions, abbreviations and structures.

## Theorem and definition inventory

Unqualified names are relative to the module namespace. In the two-path section, `H2` is a nested namespace as well as the name of the structure.

### [ScaleReversalDuality](../../lean/Math0/ScaleReversalDuality.lean)

#### Positive roots and cost windows

- **Theorems.** `positiveRoot`, `equalPowersGap`, `equalPowersBound`, `equalPowersAttained`, `equalPowersSharp`, `weightedGap`,
  `weightedBound`, `weightedAttained`, `weightedSharp`, `noInfraredRounding`.

- **Definitions.** `phi`.

#### Sign crossings and the quadratic fold

- **Theorems.** `twoTermFlip`, `sameSignControl`, `discriminantIdentity`, `negativeWellIff`, `subcriticalPositive`,
  `criticalTouch`, `doubleReversalIff`.

- **Definitions.** `quad`, `DoubleReversal`.

#### Shrinkage and optimal risk

- **Theorems.** `riskExcess`, `riskMinUnique`.

- **Definitions.** `risk`.

#### Two-path matrix, form and determinant

- **Theorems.** `H2.coherenceNonneg`, `H2.coherenceZero`, `H2.diagonalNonneg`, `H2.detNonneg`, `H2.psdIff`.

- **Definitions.** `H2.form`, `H2.PSD`, `H2.coherence`.

- **Structures.** `H2`.

#### Visibility and predictability

- **Theorems.** `H2.visibilitySq`, `H2.waveParticle`, `H2.normalizedGap`.

- **Definitions.** `H2.visibility`, `H2.predictability`.

#### Pure and mixed detector bounds

- **Theorems.** `H2.detectorPolynomial`, `H2.detectorBound`, `H2.subnormalizedBound`, `H2.mixedDetectorBound`.

- **Definitions.** `H2.detector`, `H2.characteristic`.

#### Dephasing, outcomes, pinching and uniform updates

- **Theorems.** `H2.dephaseCoherence`, `H2.dephasePSD`, `H2.branchOutcomes`, `H2.pinchBranches`, `H2.pinchKills`,
  `H2.pinchStrict`, `H2.pinchFiber`, `H2.pinchPSD`, `H2.uniformUpdateResidual`.

- **Definitions.** `H2.dephase`, `H2.pinch`, `H2.branch`.

### [EquilibriumEquidistance](../../lean/Math0/EquilibriumEquidistance.lean)

#### Radial potential, stable shells and counterexamples

- **Theorems.** `hasDerivAt_V`, `hasDerivAt_neg_F_at_min`, `V_sub_min`, `V_min_le`, `V_eq_min_iff`, `F_pos_iff`, `F_neg_iff`,
  `F_zero_iff`, `shell_exists_iff`, `strictMin_iff_forceReversal`, `deriv_zero_of_forceReversal`,
  `quartic_well_flat_second_derivative`, `strictMin_without_forceReversal`, `equilibrium_set_eq_sphere`.

- **Definitions.** `V`, `F`.

#### Norms, rotations and lattice surface energy

- **Theorems.** `l2_rot_invariant`, `l1_not_rot_invariant`, `linf_not_rot_invariant`, `l1_quadrant_is_segment`,
  `corners_shared`, `isotropic_gauge_is_euclidean`, `lattice_box_energy`.

- **Definitions.** `rot`.

#### Integer points on circles

- **Theorems.** `no_lattice_points_three_mod_four`, `pythagorean_family`, `pythagorean_witnesses`,
  `radius_two_pow_only_corners`.

#### Repeated rational rotations, density and zero length

- **Theorems.** `gpow_norm`, `gpow_mod_five`, `gpow_never_returns`, `w_pow_coe`, `w_infinite_order`,
  `one_point_one_turn_dense`, `series_has_zero_length`, `one_rotation_forces_round`.

- **Definitions.** `gpow`, `w`.

#### Six-point Coulomb and inverse-square energy bounds

- **Theorems.** `gram_sum_nonneg`, `gram_sq_sum_ge`, `lp_bound`, `dist_sq_eq`, `coulomb_certificate`, `thomson_six`,
  `riesz_six`, `octa_unit`, `sqrt_four`, `octa_attains`, `lp_tight`, `thomson_six_equality`.

- **Definitions.** `octa`.

- **Abbreviations.** `E3`.

#### Staircase length and convergence in position

- **Theorems.** `monotone_l1_length`, `stairLength_eq`, `perimeter_gap`, `angle_mem`, `angle_mono`, `cx_antitone`,
  `cy_monotone`, `circle_stair_length`, `circle_chords_l1_length`, `cy_step`, `cx_step`, `stair_near_circle`,
  `circle_near_stair`.

- **Definitions.** `edist2`, `stairLength`, `cx`, `cy`, `OnStair`.

#### Chord perimeter and the staircase obstruction

- **Theorems.** `ngon_lt_circle`, `ngon_tendsto`, `staircase_obstruction`.

- **Definitions.** `ngonPerimeter`.

### [PureGradientFlow](../../lean/Math0/PureGradientFlow.lean)

#### Closed paths with nonincreasing energy

- **Theorems.** `Math0.PureGradientFlow.pureGradientFlow_noPeriodicOrbit`.

### [TimeQuotientMetriplectic](../../lean/Math0/TimeQuotientMetriplectic.lean)

#### Observation, closure and Loschmidt reversal

- **Theorems.** `quotient_roundtrip`, `no_decoder`, `macro_closure`, `reverse_edge`, `loschmidt`.

#### Linear modes and generator versus flow gains

- **Theorems.** `gradient_discriminant`, `gradient_real_spectrum`, `skew_discriminant`, `anisotropic_threshold`,
  `generator_coordinates`, `generator_norm_sq`, `generator_strict_iff`, `flow_norm`, `flow_strict`.

- **Definitions.** `disc`, `rate`.

#### Spin precession, tangency and dissipation

- **Theorems.** `llg_split`, `llg_tangent`, `llg_energy`.

- **Definitions.** `llg`.

#### Rational turns and the residual

- **Theorems.** `turn_radius`, `turn_many`, `residual_split`.

- **Definitions.** `turn`, `radiusSq`.

#### Rotations, damping and retention

- **Theorems.** `step_coordinates`, `phase_angle`, `phase_unit`, `phase_nonreal`, `gradient_step`, `step_norm`,
  `iterate_phase`, `iterate_norm`, `symplectic_retention`, `kick_decay`, `common_retention`.

- **Definitions.** `phase`, `step`.

#### Sharp accumulation of bounded kicks

- **Theorems.** `gain_succ`, `gain_nonneg`, `gain_identity`, `gain_strict`, `gain_one`, `kick_bound`, `uniform_bound`,
  `aligned_norm`, `aligned_trajectory`, `kick_sharp`, `linear_worst_case`, `sharp_limit`, `cancelling_pair`.

- **Definitions.** `gain`, `kicked`, `aligned`.

#### The cost minimum and budget window

- **Theorems.** `loss_excess`, `loss_lower`, `optimum_interior`, `loss_eq_iff`, `loss_attained`, `odds_window`,
  `rational_example`, `rational_window`, `real_excess`, `real_optimum`.

- **Definitions.** `loss`.

## Scope

**N0.** The core inequalities, geometry and dynamics use established mathematics. Lean checks the propositions in the inventory. The Python checks cover the specified rational cases and finite examples. The clock derivation, nonlinear spiral, heat reservoir and exact decoding threshold have written derivations in the notes.

**N1.** Some combinations and counterexamples sharpen the questions posed here, including a feasible continuous window with no available grid point, and the difference between suppressing errors and preserving decodable memory. These are local refinements. Priority in the literature remains open.

The material examples use assumed forces and stresses. The learning examples either use fixed mathematical operators, quote a bounded earlier experiment or specify a control for future experiments. The proposed training, quantization and diffusion experiments remain unrun here.
