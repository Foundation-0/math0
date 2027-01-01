# Adversarial audit of the three Lean modules

**Verdict.** The three files are ready for the scheduled compilation and fresh kernel replay. Their status remains `uncompiled_source`. This review covered 551 lines and 40 theorem declarations against Lean and Mathlib 4.34.1. It found one ambiguity in the permutation argument, now corrected. Neither elaboration nor kernel acceptance has been observed.

| File | Lines | Theorems | Main check |
| --- | ---: | ---: | --- |
| `IntegralSpectralGestalten.lean` | 160 | 18 | Degree conservation under independent matchings, both adjoint laws and failure cases |
| `WeilLiPolyaObstructions.lean` | 196 | 12 | Quadratic forms, a negative rational Li sum and real root counts |
| `NonErasingSKICube.lean` | 195 | 10 | Atomic multiplicity, leaf balance, reversal and fibre capacity |

Each file imports only `Mathlib`, declares its own namespace and closes it. The source scan found no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `partial` or local instance declaration. This concerns the submitted text. A dependency audit of the elaborated declarations still requires the compiled environment.

The import supplies the standard `CommRing` instance for integers and `Field` instances for rationals, reals and complex numbers. The order tactics apply only to ordered types. The complex calculations use `linear_combination` and ring normalisation.

The other tactic calls use `ring` for polynomial identities, `norm_num` for closed arithmetic, `linarith` or `nlinarith` for inequalities and `omega` for discrete additive goals. `DecidableEq` on natural numbers, integers and finite indices suffices for the concrete tests. The proofs never require decidable equality on the term type.

## Split filtrations and trace duality

**Lines 7 to 43.** Each line of a jet has an integer weight. The cut falls by one exactly at that weight. After `split_ifs`, the remaining comparisons are integer arithmetic for `omega`. Combining finite sums before applying `Finset.sum_congr` leaves the product of two cut differences.

Its expansion has signs `+,-,-,+`. All subtractions take place in the commutative ring of integers. Only the indices and lengths are natural numbers.

The revision at line 43 uses `Equiv.sum_comp e Q`. In Mathlib's `Algebra/BigOperators/Group/Finset/Defs.lean`, the additive versions of the declarations at lines 421 and 750 have different signatures. The permutation variant also takes a finite set and a support proof. The equivalence variant sums over the whole type, exactly what `deg` needs. The explicit name removes the ambiguity in field notation.

**Lines 45 to 100.** The induction adds the leg from piece `m` to piece `m+1` using `Finset.sum_range_succ`. The previous terminal degree cancels. Closure identifies the two remaining endpoints. The independent check recovered jumps by mixed differences of intersection ranks on 6,561 four-state paths with two labelled weights in `{-1,0,1}`. It also tried all eight choices of line matching on the displayed loop.

| Transition | Sorted jumps | Degree |
| --- | --- | ---: |
| `(0,0) to (1,1)` | `(1,1)` | 2 |
| `(1,1) to (0,2)` | `(-1,1)` | 0 |
| `(0,2) to (0,0)` | `(-2,0)` | -2 |

The labelled closing jump is `(0,-2)`. Sorting preserves its degree. The finite instances for `Fin n` supply the summation domain. `Fin.sum_univ_two` and the vector evaluation rules reduce the two coordinates. The open transition from 0 to 1 has defect 1. Zero lines or zero cuts force zero defect, which establishes minimality in these two parameters.

**Lines 102 to 160.** The four rational entries avoid matrix coercions. Expansion of the trace gives the ordinary dot product of the entries. Both adjoint identities are trilinear, so checking the 64 triples of matrix units checks every coefficient. The Gram matrix on those units is the identity.

The diagonal jump has trace zero and squared height `2e²`. For the rotation, omitting the transpose changes `tr(Jᵀ J) = 2` to `tr(J J) = -2`. In rank one the negated pairing preserves both adjoint identities and takes value `-1` on the unit. It loses the positive normalisation.

## Weil, Li and Jensen witnesses

**Lines 7 to 63.** The Weil forms use the ordered field of rationals. The independent verifier reads the arithmetic expressions and reconstructs the matrix from the power sums `2, a, a² - 2q`. It compares 336 evaluations, including a grid of three distinct values per variable for identities of separate degree at most two.

The vector `(-a,2)` detects a negative first form when `a² > 4q`. At `q = 5`, the traces `-3` and `2` give determinants 11 and 16. For trace `-3`, every row of the three-coordinate matrix is orthogonal to `(5,3,1)`.

The reciprocal pair `11/5, 20/11` has product 4. The transformed coordinates are `-100/21, 121/21`, strictly on opposite sides of `1/2`. All denominators are nonzero. The sum of their reciprocals is `-441/12100`, one quarter of the determinant `-441/3025`. The rational type annotations keep division out of natural number arithmetic. The power index is one.

**Lines 65 to 148.** Three divided differences over the complex field exclude a fourth distinct cubic zero. Each cancellation has an explicit nonzero factor. Both open-interval intermediate value lemmas require continuity on the closed interval. The decreasing version reverses the endpoint values for the middle interval.

Strict containment separates the three real roots. The coefficient casts pass from natural numbers through the reals to the complex numbers. Injectivity of `Complex.ofReal` preserves distinctness.

The sequence `11,25,29,25,11` gives Turán differences `306,216,306`. Independent Sturm counts and Sylvester resultants give the following results. Coefficients are in ascending order.

| Coefficients | Test points | Exact values | Distinct real roots | Discriminant |
| --- | --- | --- | ---: | ---: |
| `11,75,87,25` | `-3,-2,-1,0` | `-106,9,-2,11` | 3 | 1670868 |
| `25,87,75,11` | `-10,-5,-1/2,0` | `-4345,90,-9/8,25` | 3 | 1670868 |
| `11,100,174,100,11` | `-1,0` | `-4,11` | 2 | -17375440896 |

**Lines 149 to 196.** Write `g(u) = 11u² + 100u + 152`. Its values at `-2` and 0 are `-4` and 152. For the resulting interior root, `(2+u)(2-u) > 0` makes `1-(u/2)²` positive. The positive real square root supplies the imaginary part.

After `push_cast`, the first complex identity uses `Complex.I_sq` and subtracts the squared-root equation. The second adds `z² g(u)` to the product of `z²-uz+1` and `11z²+(100+11u)z+11`. This gives the stated quartic exactly. The diagonal multiplier sends the real-rooted fourth power of `1+z` to that quartic.

## Non-erasing steps and undo width

**Lines 7 to 119.** The public command records the rule and path. The copied term is an accounting index, absent from the inverse. The `I`, `B` and `C` rules carry no copy. Both `W` and `S` duplicate the last operand. Each fired primitive consumes one leaf. Thus final leaf count plus step count equals initial leaf count plus copied leaves.

Every data count increases by exactly its copied count. This formulation avoids truncated subtraction. The contextual cases recurse on a smaller command, and trace reversal undoes the tail before the head.

The verifier reads the five forward patterns and their inverses, compares the argument ports with an independent rule table and checks 1,484 instances at paths of length zero to two. A four-step trace checks both child positions and reversal order. The inverse only needs to work on reachable outputs with the command given.

**Lines 121 to 195.** Source, observation and result types live in `Type`. Recovery on a constant observation and injectivity of the source force injectivity of the tag. `Fintype.card_le_of_injective` and `Fintype.card_fin` give the bound `m ≤ 2^b`. No equality decision on arbitrary source types is needed.

The converse uses `Fintype.equivFin`, `Fin.ext` and `Function.leftInverse_invFun`. The nonempty assumption supplies the fallback for the latter. The explicit decoder for erasure also handles an empty source. Ordinary `decide` is confined to closed numerical goals after reduction.

All 363 maps from domains of size one to five into three observations were checked. Within each fibre the rank code recovers the source. Every assignment one bit below the common minimum collides whenever that minimum is positive.

The ternary examples require two bits for three choices and five for 27, since `2 < 3 ≤ 4` and `16 < 27 ≤ 32`. The Lean example with 27 choices uses a single discarded index. The verifier also ranks triples of ternary choices.

## Reproduction and limits

Copy the three sources and `verify_lean4_wave5_independent.py` into one directory. The script uses only the Python standard library and resolves the files beside itself. It reads neither the other checker nor the release manifest.

It compares all source bytes with embedded SHA-256 digests, so any edit requires renewed review. The restricted expression readers and nested comment scanner cover the syntax used here. They do not implement Lean elaboration.

```sh
python3 -I -B verify_lean4_wave5_independent.py
python3 -I -O -B verify_lean4_wave5_independent.py
python3 -I -B -W error verify_lean4_wave5_independent.py
```

In isolation without the reference tree, all three modes returned zero, produced identical 562-byte standard output, wrote 0 B to standard error and left `PYCACHE=0`.

The checker rejected 75 mutations. These include changes to the imports, proof text, sign, denominator, cubic interval, quartic coefficients, copy witness, inverse rule and bit capacity. Arithmetic and structural negative controls run separately from the digest comparisons.

**NO_FORCED_LINK.** The filtration argument assumes split data. The rational Li transform and the Jensen windows concern finite algebra and imply no global Riemann hypothesis. The recovery theorem measures logical information for a fixed observation. It gives no implementation, physical energy or heat bound. Static readiness leaves the scheduled build and fresh kernel replay outstanding.
