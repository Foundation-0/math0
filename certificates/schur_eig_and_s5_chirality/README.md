# Best measurements for one question, and why five letters do not turn in four dimensions

Two groups of exact results, proved in Lean 4 with no outside library. The first is about choosing a measurement when only part of the unknown matters. The second is about representing the permutations of five objects by rotations.

## The idea in plain words

**Measuring for a purpose.** Several sensors give noisy readings. You care about a target `Y`. The sensors also react to things you do not care about. A *probe* is a weighted sum of the sensors, and its *score* is the strength of the target in the reading divided by the strength of everything else.

A good probe first cancels the unwanted part. A probe that follows the loudest reading, or the sensor that looks most related to `Y`, can fail badly.

**Updating after a reading.** Each reading changes the covariance matrix of the sensors. There are two versions of that matrix: one for unknown `Y` and one for known `Y`. The library proves that each can be updated on its own, and that the scores then multiply up to a ratio of determinants. Logarithms are not needed.

**Rotations and five objects.** The 120 ways to reorder five objects form the group `S₅`. The 60 even ones form `A₅`. In four dimensions `A₅` can act by rotations without losing information, provided `√5` is available. `S₅` cannot.

If all 120 reorderings act by four by four matrices of determinant one, every even reordering must act as the identity. In five dimensions the problem disappears.

## Terms

- **Covariance blocks**: `XX` for the sensors, `YY` for the targets, `XY` between them (`Joint`).
- **`cond`**: the covariance of the sensors when `Y` is known, `XX - XY YY⁻¹ XYᵀ` (the *Schur complement*).
- **`signal`**: the difference `XX - cond`.
- **`snr`**: `S = aᵀ signal a / (aᵀ cond a + s)` for a probe `a` and noise variance `s`.
- **`score`**: the same with noise `s |a|²`, so rescaling `a` changes nothing.
- **`Rep K 5 d`**: a map from permutations of five letters to `d` by `d` matrices over `K` that respects products.
- **`sgn`**: `1` for even permutations and `-1` for odd ones.

## Part A: measurements (`SchurEig/`)

All numbers are rational. Matrix sizes and the number of readings are arbitrary unless a table says otherwise.

### Updating and the product rule (`ChainRule.lean`)

| Lean theorem | Statement |
|---|---|
| `Joint.full_observe` | Updating the blocks is the same as updating the whole matrix of `(X, Y)` |
| `schur_downdate_comm` | Updating first and then fixing `Y` gives the same matrix as fixing `Y` first and then updating |
| `chain_rule` | Both facts for any number of readings, together with `∏ (1 + S) · det YY(after) = det YY(before)` |
| `gains_eq_det_ratio` | `∏ (1 + S) = det YY(before) / det YY(after)` |
| `gains_eq_batch_ratio` | The same product equals `det(D + A XX Aᵀ) / det(D + A cond Aᵀ)`, with the probes as rows of `A` and the noise on the diagonal of `D` |
| `Example.three_steps` | Three sensors, two targets, three readings: all three expressions equal `2648306/8281` |

### A strong shared disturbance (`Nuisance.lean`)

The sensors are `X₁ = Y + ρ M U` and `X₂ = M U` with independent `Y` and `U` of variance one.

| Lean theorem | Statement |
|---|---|
| `best_score`, `best_is_max` | The probe `(s + M², -ρ M²)` scores `(s + M²) / (s (s + M² (1 + ρ²)))`, and no probe scores more |
| `best_floor` | This is at least `1 / ((1 + ρ²) s)`, whatever `M` is |
| `naive_score`, `naive_collapse` | Using `X₁` alone scores `1 / (ρ² M² + s)` |
| `loading_score`, `loading_collapse` | The direction `(ρ, 1)`, along which `U` enters, scores below `1/M²` |
| `max_variance_collapse` | Any probe of largest variance scores at most `1 / (M² (1 + ρ²) - 1 + s)`, if `M² ≥ 1` |
| `second_sensor_score` | Using `X₂` alone scores exactly zero |
| `gains_exact` | For `ρ = 1`, `M = 10`, `s = 1/10` the best probe is better by `1002001/2001` (about 500.75) and by `2002`. For `ρ = 2`, `M = 50`, `s = 1/4` it is better than `X₁` by `400050001/50001` (about 8000.8) |

### What changes the answer and what does not (`Invariance.lean`, `Nuisance.lean`)

| Lean theorem | Statement |
|---|---|
| `target_invariance` | An invertible change of the target variables changes no score |
| `sensor_invariance` | Replacing `X` by `Q X` and `a` by `Q a` changes no score if `Qᵀ Q = I` |
| `nuisance_invariance` | An invertible change of the disturbance variables leaves `cond` as it is |
| `stretch_changes_score` | Stretching one sensor does change a score, so `Qᵀ Q = I` is needed |
| `reversal` | Asking about `U` instead of `Y` makes the probes `(1, -ρ)` and `(0, 1)` change places, for every `ρ`, `M ≠ 0` and `s > 0` |
| `reversal_exact` | For `ρ = 1`, `M = 10`, `s = 1/10` the scores are `5` and `0` for `Y`, `0` and `1000` for `U` |

### A wrong noise level (`NoiseMismatch.lean`)

The probe is built with noise `h` although the true value is `s`.

| Lean theorem | Statement |
|---|---|
| `loss_eq` | The lost fraction is `ρ² M⁴ (h - s)² / ((s + M²)(ρ² M² h² + s ((h + M²)² + ρ² M⁴)))` |
| `underestimate_safe` | For `0 ≤ h ≤ s` it is at most `ρ²/(1 + ρ²) · s/M²` |
| `loss_mono` | For `h ≥ s` it grows with `h` |
| `overestimate_collapse` | For `h ≥ M²` at most `4 (1 + ρ²) s / (ρ² M²)` of the score is kept |
| `loss_lt_half_at_scale` | At `h² = M² s (1 + ρ²)/ρ²` less than half is lost |
| `losses_exact`, `collapse_exact` | For `ρ = 1`, `M = 10`, `s = 1/10`: below `1/2000` when `h` is 100 times too small, and above `99/100` for every `h ≥ 100` |

### An unknown correlation between two sensors (`Minimax.lean`)

Both sensors have a known correlation with the target. Their correlation `c` with each other was never measured. It is only known that all correlations together are possible. `IsMinimax I r₁ r₂ s a v` says that `a` scores at least `v` for every possible `c`, and that no probe can promise more.

| Lean theorem | Known facts | Possible `c` | Best probe and promised score |
|---|---|---|---|
| `first_minimax` | Correlations `4/5`, `3/5`, noise `1/25` | `[0, 24/25]` | `(1, 0)` with `8/5` |
| `second_minimax` | Also a fourth variable with correlations `3/5`, `-3/5` to the sensors | `[0, 7/25]` | `(83, 50)` with `482/145` |
| `third_open_minimax` | Correlations `1/2`, `1/2`, noise `1/10` | `[-1/2, 1]` | `(1, 1)` with `5/16` |
| `third_chain_minimax` | Also a chain of four variables with the sensors at its ends: neighbours correlated `2/3`, second neighbours uncorrelated | `[-1/2, -1/3]` | `(1, 1)` with `15/8` |

`third_six_times` states that the last value is exactly six times the one before it. Each interval is proved in both directions (`first_interval`, `second_interval`, `third_interval`, `chain_target_interval`).

`first_plug_in` shows the danger of guessing: at `c = 0` the probe `(1, 1)` seems to score `49/3`, but it promises only `49/51`.

## Part B: permutations of five letters (`S5Chirality/`)

`K` is any field of characteristic zero. The statements therefore apply to the real numbers, although the real numbers are not constructed here.

| Lean theorem | Statement |
|---|---|
| `s5_hom_sl4_kills_a5` | If `φ : S₅ → GL₄(K)` respects products and every `φ(g)` has determinant one, then `φ(g) = I` for every even `g` |
| `s5_dim_four_dichotomy` | Without the determinant condition: `φ` is trivial on `A₅`, or `det φ(g) = sgn(g)` for every `g` |
| `s5_kills_a5_of_one_odd` | One odd permutation whose determinant is not `-1` is enough |
| `s5_hom_sl4_image` | With determinant one, at most two matrices occur |
| `diagRep_facts` | Two do occur, for `diag(1, 1, sgn, sgn)` |
| `s5_not_embeds_so4`, `s5_blocks_kill_a5` | The same for rotations, and for any number of four dimensional blocks at once |
| `frobenius_det` | The main step: four by four matrices with `C⁵ = I`, `F⁴ = I`, `F C = C² F` and `C ≠ I` have `det F = -1` |

No invariant form, no basis and no list of irreducible representations is assumed.

**The proof in short.** Take the five-cycle `C : x ↦ x + 1` and the four-cycle `F : x ↦ 2x`, so `F C = C² F`. All four powers `C, C², C³, C⁴` are conjugate and have one common trace. The Cayley-Hamilton identity leaves two values for it, `4` and `-1`. The value `4` forces `C = I`, and then every even permutation acts trivially.

The value `-1` gives `I + C + C² + C³ + C⁴ = 0`. For `G = F, F², F³` all products `C^k G` are conjugate to `G`, so `5 tr G = 0`. The characteristic polynomial of `F` is then `x⁴ + det F`, and `F⁴ = I` gives `det F = -1`.

The faithful actions are explicit:

| Lean theorem | Statement |
|---|---|
| `stdRep_facts` | Over the rationals `S₅` acts on four coordinates by integer matrices. It preserves the form `I + J` (`J` is all ones), has determinant `sgn`, and separates all 120 permutations |
| `s5_in_o4` | If `s² = 5` in `K`, `S₅` acts by orthogonal four by four matrices with determinant `sgn`. The even ones are rotations |
| `signedRep_rotation`, `signedRep_injective` | The matrices `sgn(g) P(g)` are rotations in five dimensions and separate all 120 permutations |
| `four_versus_five` | All three facts side by side over the numbers `a + b √5`, built in `GoldenField.lean` |

## Shared tools (`ExactMatrix/`)

Finite sums, matrices and determinants of every size over a commutative ring. `det` is the expansion along the first row. `Alternating.eq_det` characterizes it, `det_mul` is the product rule, and `det_add_outer` is the rule for adding `u vᵀ`.

## Points that are easy to get wrong

1. The sensor `X₂` alone carries no information about `Y`. Its score is `0`, not of order `1/M²`. The direction `(ρ, 1)` has the `1/M²` behaviour.
2. The scale `h = M √(s (1 + ρ²)/ρ²)` is not where more than 99 percent is lost. Less than half is lost there. The loss above 99 percent is proved from `h = 100` on in the example.
3. The ratios 500.75 and 8000.8 are rounded. The table gives the exact fractions.
4. Over the rationals this library gives `A₅` as rotations of the form `I + J`. The version with orthogonal matrices uses `√5`.

## Scope

`N0` marks a known fact with a new Lean proof. `N1` marks an elementary consequence worked out here with explicit constants. No literature search was made for `N1`, and no priority is claimed.

| Result | Level | Not covered |
|---|---|---|
| Rank one updates, determinant rules, one signal direction | `N0` | |
| Product rule in the form of `chain_rule` | `N0` | The link to information in nats is a remark. Logarithms and probability are not formalized |
| Formulas for the two sensor model, wrong noise level | `N1` | Other sensor models |
| Promised scores with an unknown correlation | `N1` | Other correlations than the ones listed |
| The obstruction for `S₅` | `N0` | Positive characteristic |

Choosing measurements by such scores goes back to Elfving (1952), Kiefer (1959) and Lindley (1956), and is surveyed by Chaloner and Verdinelli (1995). The update formulas are due to Sherman, Morrison and Woodbury (1950).

The obstruction also follows from the character theory of Frobenius and Schur: the four dimensional irreducible representations of `S₅` are the standard one and its product with the sign, and both have determinant `-1` on a transposition.

## Check it yourself

Lean 4.37.1 is selected by `lean-toolchain`. The Python files use only the standard library and were run with Python 3.14.8.

```bash
sha256sum -c SHA256SUMS
lake build --wfail
lake env lean Audit.lean
for m in ExactMatrix SchurEig S5Chirality; do lake env leanchecker --fresh $m < /dev/null; done
python3 -I -B oracle/verify.py
python3 -I -B oracle/faults.py python
python3 -I -B oracle/faults.py lean
```

`Audit.lean` reads every declaration from the compiled files and fails if one uses an axiom other than `propext`, `Classical.choice` and `Quot.sound`. It counts 305 theorems: 290 written as `theorem`, and 15 proof fields and instances.

`oracle/verify.py` recomputes the numbers by elimination, by listing all 120 permutations and from the character table. `oracle/faults.py` plants 19 mistakes in the Python file and 21 in the Lean files, one at a time, and confirms that each is rejected.
