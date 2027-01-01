# Which terms of a 48-product 4×4 matrix formula can be integral?

This is a Lean 4 proof about one published formula that multiplies two 4×4 matrices with 48 multiplications. The formula has fractional coefficients. We prove that no rational change of basis can make more than 32 of its 48 terms integral, and that 32 is reached only by one particular set of terms. The proof uses only the Lean core library, with no `sorry`, no extra axioms and no axiom of choice.

## The question

A bilinear formula for matrix multiplication is a list of terms. Term t is a triple of matrices (U_t, V_t, W_t). The formula is correct when the sum over t of U_t(i,j) V_t(k,l) W_t(h,g) equals 1 if j = k, l = h and g = i, and 0 otherwise. These are the Brent equations.

Other formulas come from the same one by a change of basis. Pick invertible rational matrices P, Q, R and nonzero rational numbers α_t, β_t, γ_t with α_t β_t γ_t = 1 for each term. The new terms are α_t P U_t Q⁻¹, β_t Q V_t R⁻¹ and γ_t R W_t P⁻¹.

Call a term integral if every product U_t(a,b) V_t(c,d) W_t(e,f) is an integer. An integer formula needs all 48 terms integral. How many can be integral at once?

The formula is the rank-48 ⟨4,4,4⟩ scheme `4x4x4_m48_201.json` from Sidebottom's collection (see the last section). Its U and V entries include ±1/2, and its W entries include ±2.

## Results

A is the set of 32 terms that are integral in the published formula. B is the other 16.

| Statement | Lean theorem |
|---|---|
| The formula satisfies all 4096 Brent equations over ℚ | `q444_satisfies_brent` |
| After any change of basis, a set I of integral terms has \|I\| + \|I ∩ B\| ≤ 32 | `q444_integrality_rigidity_32` |
| Hence \|I\| ≤ 32, and at least 16 terms stay fractional | same |
| \|I\| = 32 holds exactly when I = A | same |
| The same bound when the three factors themselves have integer entries | `q444_integrality_rigidity_32_factors` |
| The bound is reached: with no change of basis, all of A is integral | `q444_bound_attained` |
| If all of A is integral after a change of basis, then each of P, Q, R is a rational multiple of an integer matrix with an integer inverse | `q444_equality_unimodular` |
| Both conclusions at once, from \|I\| = 32 | `q444_rigidity_at_32` |
| Corollary: in the 40-product ⟨3,3,6⟩ formula of the same collection, no term can be made integral | `q336_no_integral_term` |

The general results behind these hold for any shape and any commutative ring.

| Statement | Lean theorem |
|---|---|
| tr(U_i V_a W_b U_j V_a' W_b') does not change under any change of basis, where {a, a'} = {b, b'} = {i, j} | `six_word_trace_gauge_invariant` |
| That trace is integral when terms i and j are integral | `integral_pair_has_int_trace` |
| A conflict graph in which each vertex of B has at least 2d neighbours in A and each vertex of A at most d neighbours in B: an independent set I has 2\|I ∩ B\| ≤ \|A \ I\| | `biregular_conflict_bound`, `conflict_count_bound` |
| If X is an invertible rational matrix and every product X(i,r) X⁻¹(s,j) is an integer, then X is a rational multiple of an integer matrix with an integer inverse | `normalizer` |

## Why it is true

1. **A trace that cannot change.** In the word U_i V_a W_b U_j V_a' W_b' each change-of-basis matrix meets its inverse, so the word becomes P (word) P⁻¹ times the product of the six multipliers. That product is α_i β_i γ_i α_j β_j γ_j = 1. The trace is therefore the same in every formula of the orbit.

2. **Two integral terms give an integral trace.** Each monomial of the trace uses one entry of each of U_i, V_i, W_i, U_j, V_j, W_j. It is a product of one outer product entry of term i and one of term j. So the trace is a sum of products of integers.

3. **256 conflicts.** For 256 pairs (i in A, j in B) a suitable word has trace 1/2. So i and j are never integral together. The kernel checks each of these traces, and that every term of A has 8 conflicts and every term of B has 16.

4. **Counting.** If k terms of B are integral, their 16k conflicts land on at least 2k terms of A, which must be fractional. So at most 32 − k terms are integral, and 32 forces k = 0 with all of A integral.

5. **Equality.** In each of the three cyclic orders (U V W, V W U, W U V) the products of a term change by conjugation with P, Q or R. Sixteen products of terms of A, of length one or two, form a basis of the 4×4 integer matrices: the 16×16 matrix of the basis has an integer inverse. 

   If all of A is integral, conjugation by P sends every matrix unit E_rs to an integer matrix. Then every X(i,r) X⁻¹(s,j) is an integer. Write X as a rational c times a primitive integer matrix X₀. A Bézout combination of the entries of X₀ equals 1, so c X⁻¹ is an integer matrix too, and it is the inverse of X₀.

Steps 1, 2 and 4 are proved for general rings and graphs. Step 3 and the basis in step 5 are finite checks evaluated by the Lean kernel with `decide +kernel`. No compiled code is trusted.

## How ℚ is handled

The rational numbers in Lean's core library use the axiom of choice in Lean 4.37.1, and so do the core gcd lemmas. This package therefore builds its own ℚ as the quotient of fractions a/d with d > 0 by a d' = a' d (`FmmRigidity.Q`). It proves the ring laws, the embedding of the integers, and an extended Euclidean algorithm from scratch. Every theorem then depends only on `propext` and `Quot.sound`.

## What this does not show

- It concerns this formula and its orbit under change of basis. A different 48-product formula, not in this orbit, may still be integral.

- The Lean statements do not include the standard fact that a change of basis preserves the Brent equations. The bound holds for every transformation either way.

- An integer matrix with an integer inverse has determinant ±1. That last step is not stated in Lean.

- Integral terms are defined by outer products. The factor version follows (`outerIn_of_factorsIn`); the converse, rescaling an integral outer product to integer factors, is not formalized.

- The argument and the certificates come from an earlier computational study of this formula. The Lean proof checks them. It does not add a new bound.

## Checking it

You need Lean 4.37.1 (`elan` reads `lean-toolchain`). There are no other dependencies.

```sh
lake build --wfail
lake env lean AxiomAudit.lean
for m in FmmRigidity $(ls FmmRigidity/*.lean | sed 's/\.lean$//; s#/#.#g'); do
  lake env leanchecker --fresh "$m" < /dev/null
done
sha256sum -c SHA256SUMS
```

`AxiomAudit.lean` prints the axioms of the main theorems and fails if any declaration of the package uses an axiom other than `propext` and `Quot.sound`.

## Files

| File | Contents |
|---|---|
| `FmmRigidity/Ring.lean` | A small commutative ring class, finite sums, subring predicates |
| `FmmRigidity/Matrix.lean` | Rectangular matrices, associativity, trace cyclicity |
| `FmmRigidity/Gauge.lean` | Schemes, the change-of-basis action, theorems 1 and 2 |
| `FmmRigidity/Bipartite.lean` | Counting in a conflict graph, theorem 3 |
| `FmmRigidity/Rational.lean` | ℚ as a quotient, without choice |
| `FmmRigidity/IntBridge.lean` | Integer matrices inside rational matrices |
| `FmmRigidity/Content.lean` | Extended Euclid, Bézout, the normalizer lemma |
| `FmmRigidity/Data444.lean` | The 48 terms, the 256 conflicts, the three bases |
| `FmmRigidity/Q444.lean` | Brent equations, conflicts, the bound of 32 |
| `FmmRigidity/Unimodular444.lean` | The unimodular bases and the equality case |
| `FmmRigidity/Data336.lean`, `FmmRigidity/Q336.lean` | The ⟨3,3,6⟩ corollary |

## Source and license

The two formulas are from [gsidebottom/mat_mul](https://github.com/gsidebottom/mat_mul/tree/a39a5b6cb900de9a6f461277a1b99b5418b37bcd), files `oblique/base/4x4x4_m48_201.json` and `products/base/3x3x6_m40_DPS-accurate.json`, under the Apache License 2.0 (copy in `LICENSE.mat_mul`).

Here they are scaled to integers and flattened row-major. An earlier computational check found the ⟨4,4,4⟩ formula equivalent, under a change of basis, to the rank-48 algorithm of [Dumas, Pernet, Sedoglavic, Stapleton and Tichavský](https://arxiv.org/abs/2609.12027). That equivalence is not part of the Lean proof.
