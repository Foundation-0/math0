# Shtukas over Spec(Z) and the constantterm/gln definitions: an exact bedrock comparison

This study compares two definitions of shtukas over Spec(Z). One is the definition in Peter Scholze's course "Jugendtraum" (December 2026), where footnote 6 says the relation to the other definition "is not clear to me". The other is the `ShtukaCondition` and `ShtukaOf` structures in the `constantterm/gln` repository.

The study does not settle that relation. It cuts it into layers and proves what can be proved exactly on each one.

## Source audit

The `constantterm/gln` challenge file defines a structure `ShtukaOf` with seven fields: `low`, `scale`, `value`, `frobenius`, `short`, `unique`, `algebra`. The `unique` field is an independent axiom. It is not derived from `low` plus `short`.

It says that among all competitor families satisfying the height bound (`low`) and the shortness bound (`short`), exactly one generic-sameness class exists at every admissible truncation.

A separate file defines `ShtukaCondition`, which describes a family of jet filtrations of a fixed vector space over a characteristic-zero field, indexed by a real scale parameter, with legs at strictly increasing scales. Each leg carries a type, which is a multiset of integers.

## Layer-by-layer results

### Theorem T5: leg types are affine-Grassmannian relative positions

The `pos(A,B)` function in the gln sources takes two jet filtrations and returns a multiset of integers. This study proves that `pos(A,B)` equals the elementary-divisor exponents of the two Rees lattices `reesLattice A` and `reesLattice B` over the ring `K[[t]]`.

In other words, leg types are exactly the relative positions of two lattices in the affine Grassmannian of GL_n over `K((t))`. The proof uses a common adapted basis for the two filtrations.

An independent check that does not use a common basis, computing elementary divisors from determinantal divisors of the relative matrix, agrees on all 150 tested pairs over Q and F_3.

### Theorem T4: dominance-order leg fusion

For any three filtrations A, B, C, the relative positions satisfy `pos(A,C)` is dominated by `pos(A,B) + pos(B,C)` in dominance order. The maximum entry is subadditive, the minimum entry is superadditive, and the degree is additive.

For rank n at most 3 these three facts give the full dominance inequality. For n = 4 the middle inequality was checked exhaustively over F_2 across 3,947,535 triples.

The naive entrywise sharpening, which would compare sorted sequences componentwise, is false: a counterexample exists over F_2 at n = 2.

### Minimal 3-leg census

A `ShtukaCondition` chain starts at 0 and ends at 0. One leg is impossible. Two legs force the second type to be the negative of the first. For three legs, the minimum possible L1-weight of the three types is 4, and for every n at least 2 there are exactly 5 type sequences achieving that minimum.

### Layer S1: finite R-stable lattice pinning

The `low` and `short` fields constrain a family of lattices. In a finite-rank abstraction, an R-stable lattice with fixed covolume is pinned to a finite set of possibilities. The pin is unique if and only if the discriminant of R is plus or minus 1.

This is sharp: an Eichler order of level N sits inside exactly 2 maximal orders at mutual index N. Minimal counterexamples show that dropping the height bound at n = 1 or weakening the shortness bound at n = 2 both break uniqueness.

### Layer S2 obstruction: degree balance is blind to the twist

In `ShtukaCondition`, the chain of filtrations closes with the identity: the last filtration equals the first, both zero. In Scholze's Definition 2.5 and Remark 2.6(a), the chain closes with a Frobenius pullback `F_S^*`. Degree conservation, which says the sum of leg degrees is zero, holds in both cases.

This study proves that no degree-type invariant can distinguish a chain closing with the identity from one closing with a degree-preserving twist. The missing data are a semilinear closing isomorphism, legs as divisors on a curve, and mixed characteristic.

### Layer S3: real-place obstructions

The archimedean data in `ShtukaCondition` are a dense subgroup of the positive reals acting by dilation. Any homomorphism from the real Weil group to the positive reals kills the quaternionic element j, because j squared is -1 and the positive reals are torsion-free. So the dilation action sees only the absolute value and cannot detect the sign that separates real from quaternionic slope algebras.

Any grading normalization that sends jet jumps to slopes faces a dichotomy. If the normalization constant is even, every slope is integral and no quaternionic object is ever reached.

If it is odd, the simplest building block of the gln theory, the bar of type `1 :: 0^{n-1}`, would need an antilinear map squaring to -1 on a one-dimensional complex space, which is impossible. A functor from graded filtrations to Scholze's `Isoc_R` forgets relative position: two filtrations of the same type but different relative position become isomorphic.

### Honest Q2.2 gap

Neither source contains an arithmetic tensor-complexity lower bound. The nearest bare inequality is the `algebra` field's additive-level closure: the level of a product is at most the sum of the levels. Its sharp finite form is proved and the naive max-sharpening is refuted.

## Verification

The Python verifier `verify_shtuka_bedrock.py` uses only integer and rational arithmetic, with no floating point and no bare `assert` statements. It runs in three interpreter modes and produces byte-identical output each time. All 156 checks pass and all 36 adversarial mutations are rejected. See `R4.txt` for the hashes and `verify_stdout.txt` for the full output.

The Lean file `ShtukaJugendtraumBedrock.lean` contains 34 theorems using only `import Init`. It builds with `lake build`, passes strict re-elaboration with `-DwarningAsError=true`, and passes `leanchecker --fresh`. The axiom audit in `Audit.lean` confirms every theorem uses a subset of `{propext, Classical.choice, Quot.sound}`. See `lean_receipt.txt`.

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

- The S1 results concern a finite-rank abstraction with lattices, orders, and covolume, not the ultrafilter objects in the original definitions.

- Theorem T4 for n at least 5 rests on a cited building-theoretic inequality. The n = 4 middle case is verified only over F_2.

- The tensor-complexity lower bound requested in the source brief could not be located in the provided sources.
