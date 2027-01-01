# Comparator proof sources

**All four modules are `uncompiled_source`.** Three contain proposed proofs of the upstream declarations. Dimension ten contains supporting results and a separate mathematical blueprint. No compilation, elaboration, kernel check or fresh replay has been performed. The manifest seals source bytes only.

## Source parity

The reference is `openai/math` under `refs/ComparatorChallenges`. The parent package sets `autoImplicit` to false, fixes Lean 4.34.1 and pins Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Each row preserves all imports and all definitions before the target, including the original namespaces. The static verifier checks original header bytes through the newline following `:= by`. It pins the entire reference digest as well, so a change in the proposition behind an abbreviation is detectable.

| File | Qualified target | Header | Status |
|---|---|---|---|
| `FiniteCongruenceGraph_Solution.lean` | `OAI.FiniteCongruence.graph_criterion` | Exact | `uncompiled_source` |
| `EuclideanRamseyNine_Solution.lean` | `OAI.EuclideanRamsey.NineStatement.nine_circle_configuration` | Exact | `uncompiled_source` |
| `GaussianFiniteEntropy_Solution.lean` | `OAI.RepeatedLocalization.FiniteEntropy.finite_expected_regularization` | Exact | `uncompiled_source` |
| `DimensionTenPair_Lemmas.lean` | `OAI.DimensionTen.main_pair` | Absent | `uncompiled_source`, partial |

## Proof and API review

### Congruences

The first direction takes the intersection of every compatible setoid identifying a pair. Applying the inverse order isomorphism gives a color whose lower cuts recover precisely the original relations. Identity marks every seed. Admissible maps preserve generated paths by composition. A list covering tuple disagreements permits one coordinate change at a time, so the closure is compatible even for operations with no inputs. In the opposite direction, recursive head and tail enumeration lists all self-maps on the same carrier. Replacing inadmissible entries by the identity preserves the exact family of admissible operations up to repetition. Filtering ordered pairs of any congruence supplies nonempty seeds, and their color join recovers that congruence.

The four imports are unchanged. Their public closure contains `Setoid.le_def`, `Setoid.eqvGen_le`, `Relation.EqvGen.setoid`, `Finset.sup_le_iff`, `Finset.le_sup` and `Equiv.ofBijective`. The source uses core `Fin.cases`, `List.finRange` and `List.get_of_mem` because this closure omits `Fintype.equivFin`. The order-direction audit changed the bottom step to `φ.le_symm_apply.mp bot_le`. Check implicit endpoints of setoid inclusions, tuple arity reduction and `map_rel_iff'` first during elaboration. Tactics include structural induction, `by_cases`, rewrites, destructuring and restricted simplification.

### Seven points and nine points

`seven_circle_configuration` uses a lift to the square-zero extension of the complex numbers to realize prescribed derivatives. Formal smoothness over the generated algebra follows through localization, a transcendence basis and separability. The derivative of a node is `I * z ^ 3`. The shifted rows of the inverse Vandermonde matrix reconstruct a copy from its squared distances. Bilinearity gives a monic degree-six identity after multiplication by the square of the node. Row six extracts the leading coefficient and kills all lower powers. Seven floor residues modulo 32 give a dimension-independent coloring. Its total rounding error is at most seven, whereas 16 is the nearest possible distance to a multiple of 32. Restriction along the inclusion of the first seven indices completes the nine-point obstruction.

Check `TrivSqZeroExt.fstHom`, `kerIdeal_sq`, `Algebra.FormallySmooth.liftOfSurjective`, `Matrix.nonsing_inv_mul` and `dotProduct_self_star_eq_zero` at the pinned version. Only the zero-vector argument uses a Hermitian norm. The square expansion is bilinear. The order of the factors in `sq_sub_sq` was corrected during review. Potential elaboration issues include the locally installed algebra, instance diamonds, scalar actions and rewriting under sums. Polynomial manipulations use `field_simp`, `ring`, `abel` and `linear_combination`. The residue calculation uses `omega`, `exact_mod_cast` and `linarith`. A local module heartbeat allowance is set to 1,200,000.

### Conditional entropy

The candidate chooses `n₀ = 3`. Its tree lemmas establish dyadic nesting, first-heavy uniqueness, measurable log selection and regularity of the stopped law on positive terminal fibers. The drift estimate in `Drift.balance` handles dimension three by separating the exceptional children at levels one and two.

`Tree.child_cost` uses `Real.volume_pi_Ico_toReal`, `Measure.rnDeriv_mul_rnDeriv`, the two restriction formulas and `llr_smul_left` and `llr_smul_right`. On a positive branch the change in log likelihood is the log of the volume ratio minus the log of the mass. `InformationTheory.klDiv_ne_top_iff` and `InformationTheory.toReal_klDiv_of_measure_eq` give finiteness and the identity for probability laws. The countable sum uses `hasSum_integral_iUnion`, `Summable.of_nonneg_of_le` and `ENNReal.ofReal_tsum_of_nonneg`. The zero-mass case does not assume finite child divergence.

`Tree.split_budget` bounds the expected divergence, depth increment and unused allowance after one step. `Tree.remaining_bound` uses induction on remaining fuel. Heavy branches advance at least one level. The only residual that needs another attempt has mass below one half. `Tree.fuel_bounds` specializes to the initial law, and `Tree.sufficient_fuel_bounds` applies monotone convergence and `ae_lt_top` to rule out infinite runs. Integrals are converted by `hasFiniteIntegral_iff_ofReal` and `ofReal_integral_eq_lintegral_ofReal`. See [the detailed argument](GAUSSIAN_PROOF_PLAN.md).

Review conditional-measure instances, log-integral rewrites, casts of level differences and simplification of the stopped Boolean first during elaboration. The stopping comparison uses the ordinary `decide` already in the upstream definition. The proof unfolds that comparison without evaluating the theorem by reflection. The module has a local heartbeat allowance of 1,200,000. Five finite laws check the two potentials with exact rational products. The dimension-two obstruction remains a separate arithmetic and mathematical check.

### Dimension ten

`PairLemmas.fixed_ppt` gives a candidate proof for the two prescribed maps. The tensor expansion uses `Matrix.mul_kronecker_mul` and `Matrix.conjTranspose_kronecker`. The adjoint reverses the factors, and `Finset.sum_comm_cycle` moves the Kraus index to the front. `fixed_nonzero` reduces a nonzero Choi matrix to one product entry. The unscaled value is 1296. The exact replay obtains the scaled entry 648 and the leading Choi diagonal 10,077,696. The module sets a heartbeat limit of 1,200,000. Three of the ordinary `decide` sites cover 256 pencil identities in `pencil_integer` and two six-entry columns in `test_entry`.

`pair_from_polynomials` reduces product exclusion and failure of entanglement breaking to concrete arithmetic and a root action. `Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero` and `exists_linearIndependent'` supply a nonzero evaluation minor. `RingEquiv.map_det` transports it before scalar extension. `Matrix.det_mul_row` supplies the column scaling, and `Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero` supplies the quadratic tests. The Gram argument uses `Matrix.rank_self_mul_conjTranspose` and `Matrix.posSemidef_iff_eq_sum_vecMulVec`.

The [blueprint](DIMENSION_TEN_BLUEPRINT.md) records both sets of integer coordinates. The Lean source uses the compact set with at most 35 decimal digits per coefficient. Its first ten coefficient rows have determinant 4 modulo 13. The original pseudo-remainders give 11. `coordinate_minor` uses the 100 entries of a right inverse modulo 13, `Fin.sum_univ_def`, `ZMod.intCast_eq_intCast_iff'` and determinant transport. `form_divisible` proves the desired polynomial identities conditionally on the successful reduction of 36 closed batches of integer equalities. These cover all 1,296 ordered pairs. The checks use a signed quotient in base 10¹⁰⁰. `Polynomial.IsRoot.dvd_coeff_zero` and `Polynomial.divX_mul_X_add` justify one evaluation because each difference coefficient has absolute value below the base. The checker also replays ordinary integer polynomial division. Export the Lean witness with `python3 -I -B verify_dimension_blueprint.py --compact`. The original export remains available via `--certificate`.

The dimension module contains 44 ordinary `decide` sites. The 36 batches, the modular inverse, four entry and coefficient bounds, the pencil identity and two columns exhaust them. All are finite. The cost of the integer reductions is the main new elaboration risk. Check `check00` through `check55` separately if a heartbeat or recursion limit is reached.

`all_perms` applies `orderOf_eq_prime` with a local prime fact, `Equiv.Perm.isCycle_of_prime_order'`, `Equiv.Perm.card_support_eq_two`, `Equiv.swap_apply_apply` and `Equiv.Perm.swap_induction_on`. `root_transport` uses `Equiv.Perm.exists_extending_pair` for ordered selections. The terminal reduction `pair_from_two_primes` still needs a characteristic-zero field embedded in ℂ with twenty distinct roots of `eliminant` and two automorphisms inducing the specified permutations. The modular calculations in Python support this step mathematically. Their Frobenius lifts remain outside the Lean source. `main_pair` is absent. Trace normalization, rank 80 and the count for 18 tests are mathematical strengthenings outside the target.

The [independent review](LEAN4_FULL_SOLVES_AUDIT.md) records source locations and additional checks. Reading declarations cannot establish successful instance synthesis, termination of tactics or the final proof dependencies.

## Reproduction and deferred build

Run the following from this directory with Python 3.10 or later. The dimension and static verifiers work with the four modules alone. The independent verifier requires the upstream references, which are omitted here. Its default command exits 1 and prints `FAIL FileNotFoundError input error` when those inputs are absent. Both source verifiers support `--require-all`. With the required inputs present, that mode deliberately returns status 1 while the dimension-ten target is missing.

```sh
python3 -I -B verify_lean4_solutions_static.py
python3 -I -O -B verify_lean4_solutions_static.py
python3 -I -B -W error verify_lean4_solutions_static.py
python3 -I -B verify_dimension_blueprint.py
python3 -I -B verify_lean4_solutions_independent.py
sha256sum -c SHA256SUMS.txt
```

**Post-blitz only.** Use a fresh isolated checkout with the exact toolchain and dependency graph in the serialized pool. Copy one candidate at a time to a temporary module under the upstream `ComparatorChallenges` library. Keep the original challenge out of that module's imports, since both declare the same names. An example for the graph source, with `SOURCE_DIR` pointing to this package and the working directory set to the upstream Lean project, follows.

```sh
cp "$SOURCE_DIR/FiniteCongruenceGraph_Solution.lean" ComparatorChallenges/FiniteCongruenceGraph_Solution.lean
lake build +ComparatorChallenges.FiniteCongruenceGraph_Solution
lake env leanchecker --fresh ComparatorChallenges.FiniteCongruenceGraph_Solution
```

The example above is a staging build. Use the metadata paths for the final isolated comparison, with one module in scope at a time.

| Candidate | Metadata solution module |
|---|---|
| Congruences | `OAI.Algebra.Universal.GraphCriterion` |
| Circle | `OAI.Combinatorics.EuclideanRamsey.NineStatement` |
| Entropy | `OAI.Probability.Localization.Main` |
| Dimension ten, when complete | `OAI.Analysis.Quantum.DimensionTen.Main` |

Repeat serially for the other solution files. Check the dimension-ten support module separately. Check the installed fresh checker's accepted module argument in the pool. In a separate inspection module import just the candidate and use `#print axioms` on the qualified target. Compare the elaborated statement and its definitions against the reference in a separate environment. Only `propext`, `Quot.sound` and `Classical.choice` are permitted by metadata. Reject any missing target, placeholder warning, failed replay or unexpected dependency. Re-run all audits after edits and regenerate the manifest. Neither a clean static transcript nor a build of a supporting module qualifies as acceptance of the absent theorem.
