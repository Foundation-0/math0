# Shtukas over Spec(Z): finite models and exact comparison checks

This study compares two definitions of shtukas over Spec(Z). One is the definition in Peter Scholze's course "Jugendtraum" (December 2026), where footnote 6 says the relation to the other definition "is not clear to me". The other is the `ShtukaCondition` and `ShtukaOf` structures in the `constantterm/gln` repository.

The study does not settle that relation. It organizes proposed comparisons into layers, with finite models and exact sample checks. The full comparison arguments are not included: `SHTUKA_JUGENDTRAUM_REPORT.md`, cited by the Lean source, is not shipped. Source-definition fidelity and general comparison statements are not established here.

## Reported source audit (not independently checked here)

The `constantterm/gln` challenge file defines a structure `ShtukaOf` with seven fields: `low`, `scale`, `value`, `frobenius`, `short`, `unique`, `algebra`. The `unique` field is an independent axiom. It is not derived from `low` plus `short`.

It says that among all competitor families satisfying the height bound (`low`) and the shortness bound (`short`), exactly one generic-sameness class exists at every admissible truncation.

A separate file defines `ShtukaCondition`, which describes a family of jet filtrations of a fixed vector space over a characteristic-zero field, indexed by a real scale parameter, with legs at strictly increasing scales. Each leg carries a type, which is a multiset of integers.

## Layer-by-layer results

### T5: proposed affine-Grassmannian relative position identification (sampled only)

The `pos(A,B)` function in the gln sources takes two jet filtrations and returns a multiset of integers. The proposed comparison identifies `pos(A,B)` with the elementary-divisor exponents of the two Rees lattices `reesLattice A` and `reesLattice B` over the ring `K[[t]]`.

In other words, the proposed identification says leg types are exactly the relative positions of two lattices in the affine Grassmannian of GL_n over `K((t))`. The proposed argument uses a common adapted basis, but its full proof is not supplied. The Lean model takes the basis cells as input.

An independent check that does not use a common basis, computing elementary divisors from determinantal divisors of the relative matrix, agrees on all 150 tested pairs over Q and F_3.

### T4: dominance-order leg fusion (conditional skeleton and finite tests)

The proposed general inequality says that for any three filtrations A, B, C, the relative positions satisfy `pos(A,C)` is dominated by `pos(A,B) + pos(B,C)` in dominance order. The maximum entry is subadditive, the minimum entry is superadditive, and the degree is additive.

In the Lean integer-list model, the rank-three inequality follows from supplied maximum, minimum and degree hypotheses; their application to general filtrations is not proved here. For n = 4 the middle inequality was checked exhaustively in the enumerated F_2 finite filtration model across 3,947,535 triples. The n ≥ 5 claim is conditional on a building-theoretic inequality referred to in the original report, which is not supplied here.

The naive entrywise sharpening, which would compare sorted sequences componentwise, is false: a counterexample exists over F_2 at n = 2.

### Minimal 3-leg census (finite model)

In the finite model of a chain starting and ending at 0, one nontrivial leg is impossible. Two legs force the second type to be the negative of the first. For three legs, the smallest L1-weight found is 4, and five type sequences attain that minimum in the tested ranks n = 2, 3, 4. A proof that this census holds for every n ≥ 2 is not included.

### S1: finite R-stable lattice pinning (proposed; arithmetic model only)

The `low` and `short` fields constrain a family of lattices. The proposed finite-rank abstraction asks whether an R-stable lattice with fixed covolume has finitely many possibilities and whether a unit discriminant enforces uniqueness. The Lean results only formalize concrete integer matrix closure and index/discriminant arithmetic (including `unique_of_unit_disc` under its explicit hypothesis); neither a general pinning theorem nor its converse is established here.

The earlier report proposed an Eichler-order example. The shipped model checks membership in two specified orders and elementary counterexamples to weakened divisibility constraints; it does not classify all maximal orders or prove the general sharpness claim.

### S2: degree balance is blind to the twist (integer-degree model)

In `ShtukaCondition`, the chain of filtrations closes with the identity: the last filtration equals the first, both zero. In Scholze's Definition 2.5 and Remark 2.6(a), the chain closes with a Frobenius pullback `F_S^*`. Degree conservation, which says the sum of leg degrees is zero, holds in both cases.

The Lean model proves a telescoping identity and that total degree balance cannot distinguish the supplied equal-degree closing endpoints. It does not formalize arbitrary degree-type invariants of the original structures. The missing data are a semilinear closing isomorphism, legs as divisors on a curve, and mixed characteristic.

### S3: proposed real-place obstructions (finite arithmetic model)

In the reported comparison, the archimedean data in `ShtukaCondition` are a dense subgroup of the positive reals acting by dilation. The proposed obstruction is that any homomorphism from the real Weil group to the positive reals kills the quaternionic element j, because j squared is -1 and the positive reals are torsion-free. So the dilation action sees only the absolute value and cannot detect the sign that separates real from quaternionic slope algebras.

The proposed comparison with slopes uses a parity dichotomy in the grading model. If the normalization constant is even, every slope is integral and no quaternionic object is ever reached.

If it is odd, the simplest building block of the gln theory, the bar of type `1 :: 0^{n-1}`, would need an antilinear map squaring to -1 on a one-dimensional complex space, which is impossible. The finite graded-filtration model exhibits two filtrations of the same type with different relative positions. This illustrates a potential loss of information; no functor to Scholze's `Isoc_R` is constructed or proved to have this property. The Weil-group and slope-algebra conclusions remain unproved in this package.

### Honest Q2.2 gap

Neither source contains an arithmetic tensor-complexity lower bound. The nearest bare inequality is the `algebra` field's additive-level closure: the level of a product is at most the sum of the levels. The finite calculation tests the additive-level rule and a counterexample to a max-sharpening; it does not establish an arithmetic tensor-complexity bound.

## Verification

The Python verifier `verify_shtuka_bedrock.py` uses only integer and rational arithmetic, with no floating point and no bare `assert` statements. It runs in three interpreter modes and produces byte-identical output each time. All 156 checks pass and all 36 adversarial mutations are rejected. See `R4.txt` for the hashes and `verify_stdout.txt` for the full output. T5 agrees on 150 sampled Rees pairs; the 315 general samples and finite census are not universal proof certificates. Labels in the historical receipt are names of checks, not claims of general proof.

The Lean file `ShtukaJugendtraumBedrock.lean` contains 34 theorem declarations using only `import Init`. These are identities in the cell-list contingency model (`posL` is defined as the list of j−i), integer telescoping/degree balance, conditional integer inequalities for fusion, integer matrix closure and index/discriminant facts, Gaussian-integer norm and parity facts, and concrete decidable examples. None directly formalizes `ShtukaCondition`, `ShtukaOf`, Rees lattices, real Weil groups, slope algebras or a comparison with Scholze’s definitions. It builds with `lake build`, passes strict re-elaboration with `-DwarningAsError=true`, and passes `leanchecker --fresh`. The axiom audit in `Audit.lean` confirms every theorem uses a subset of `{propext, Classical.choice, Quot.sound}`. See `lean_receipt.txt`.

## Reproduce

You need `elan` with Lean `v4.37.1` and Python 3.

```sh
# Python exact verifier, three modes, byte-identical output
python3 -I -B verify_shtuka_bedrock.py
python3 -I -O -B verify_shtuka_bedrock.py
python3 -I -B -W error verify_shtuka_bedrock.py

# Lean build and independent re-check
lake build
lake env lean -DwarningAsError=true ShtukaJugendtraumBedrock.lean
lake env leanchecker --fresh ShtukaJugendtraumBedrock
lake env lean Audit.lean
```

## Scope and limits

- No equivalence, functor, or implication between `ShtukaCondition`/`ShtukaOf` and Scholze's shtukas over Spec(Z) is claimed. Scholze gives no definition of the latter in the text, so a comparison theorem cannot yet be stated.

- S1 and S3 are represented only by finite arithmetic fact patterns, not proofs of the proposed lattice, order or real-place claims. No report is available here to prove the general reductions.

- Theorem T4 for n at least 5 rests on a cited building-theoretic inequality. The n = 4 middle case is verified only over F_2.

- The earlier source audit did not locate the requested arithmetic tensor-complexity lower bound; the underlying sources were not independently rechecked here.
