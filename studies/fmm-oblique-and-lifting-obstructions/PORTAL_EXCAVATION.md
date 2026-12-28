# Two catalogues of exact matrix products

Two of Haotian He's ten smaller records now have shorter formulas in Andrew Perminov's catalogue. Both use only powers of two in the denominators. The comparison below separates the number of products from the cost of preparing the inputs and combining the outputs.

## What was available on 27 December 2026

The branch lists came from the public repository index and agree with the remote heads in the two shallow checkouts. Neither project had an open pull request. The pinned trees are the bases for the comparisons and patches.

| Source | Only branch | Commit | Public repositories including forks |
|---|---|---|---|
| [He](https://github.com/heht24-cyber/fmm-oblique-records/tree/8822c8e8dcb56e1a53a3cdc243ba14bba4d840bd) | main | 8822c8e8dcb56e1a53a3cdc243ba14bba4d840bd | 25 |
| [Perminov](https://github.com/dronperminov/FastMatrixMultiplication/tree/acc86862eef69fc63df4fdbf93be3dc3d5bf0b0c) | master | acc86862eef69fc63df4fdbf93be3dc3d5bf0b0c | 157 |

He had no open issues. Perminov requests an issue with the scheme, seed, settings and comparison. Three reports cover [31 addition counts](https://github.com/dronperminov/FastMatrixMultiplication/issues/37), [four ternary ranks](https://github.com/dronperminov/FastMatrixMultiplication/issues/43) and [one more ternary rank](https://github.com/dronperminov/FastMatrixMultiplication/issues/44).

The five [ternary submissions](results/portal_claims.csv) from the latter two reports passed 9,593,232 coefficient checks. Their product counts improve the committed ternary column. Each uses only −1, 0 and 1. None lowers the unrestricted integer rank in the same table.

| Format | Committed ternary | Submitted ternary | Integer | Rational |
|---|---:|---:|---:|---:|
| 4×11×12 | 362 | 356 | 356 | 356 |
| 12×15×15 | 1,640 | 1,638 | 1,632 | 1,600 |
| 8×11×16 | 906 | 905 | 900 | 900 |
| 2×8×10 | 125 | 124 | 120 | 120 |
| 2×8×8 | 98 | 97 | 97 | 96 |

The addition report gives an archive digest and offers the schedules on request. No archive was available in the thread. The [two new schedules](peer_contributions/rectangles/) lower the committed counts at 2×6×8 from 307 to 301 and at 3×8×8 from 487 to 485. The author reports 295 and 482 for those same ranks.

None of those reports changes the nine small formats below. The [joined tables](results/portal_tables.csv) keep the committed numbers for all 680 sorted triples from 2 through 16, the 117 linked addition schedules and all 58 oblique entries. An empty cell means the source has no corresponding row.

## Matched costs in ordinary coordinates

A format a×b×c multiplies an a×b matrix by a b×c matrix. Rank here counts the products in a particular formula. Each number gives an upper bound within the stated comparisons. The product always takes one linear form in each input, in order. Formulas that mix the two inputs before multiplication use different rules.

| Format | ℤ | F₂ | ℤ[1/2] | ℚ | Integer sums | Left + right + output |
|---|---|---|---|---|---|---|
| 2×3×3 | 15 | 15 | 15 | 15 | 43 | 10 + 13 + 20 |
| 2×3×4 | 20 | 20 | 20 | 20 | 54 | 12 + 16 + 26 |
| 2×4×4 | 26 | 26 | 26 | 26 | 81 | 18 + 27 + 36 |
| 3×3×3 | 23 | 23 | 23 | 23 | 55 | 13 + 14 + 28 |
| 3×3×4 | 29 | 29 | 29 | 29 | 87 | 21 + 24 + 42 |
| 3×4×4 | 38 | 38 | 38 | 38 | 122 | 32 + 34 + 56 |
| 3×4×5 | 47 | 47 | 47 | 47 | 154 | 37 + 44 + 73 |
| 4×4×4 | 49 | 47 | 48 | 48 | 155 | 40 + 41 + 74 |
| 4×4×5 | 61 | 60 | 61 | 61 | 214 | 58 + 55 + 101 |

Perminov compares ternary, integer and rational schemes in [the rank table](https://github.com/dronperminov/FastMatrixMultiplication/blob/acc86862eef69fc63df4fdbf93be3dc3d5bf0b0c/docs/ranks.md). These integer rows have coefficients in {−1, 0, 1}. The sums come from [the addition table](https://github.com/dronperminov/FastMatrixMultiplication/blob/acc86862eef69fc63df4fdbf93be3dc3d5bf0b0c/docs/additions.md).

An integer identity also works modulo two and with halves. The other bounds need separate witnesses. For 4×4×4 the [48-product formula](https://arxiv.org/abs/2609.12027v2) uses 200 sums and four halvings in the starting schedule. The 47-product binary schedules start at 177, 169 and 166 exclusive or operations on different maps.

For 4×4×5 the [binary expression](https://github.com/jakobmoosbauer/flips/blob/e31a0a0f0d2577cee5da047ca7dcae0c61992e40/solutions/445-60-mod2.exp) uses 60 products and 817 sums before sharing. A separate check verified all 6,400 coefficients. Comparing that raw sum count to the reduced integer schedule would change both the rank and the ring.

Neither catalogue tabulates two independent structured inputs. [Khoruzhii, Gelß and Pokutta](https://arxiv.org/abs/2511.10786) give the following baselines. Each symmetric input has ten independent entries. Each skew input has six and a zero diagonal, including in characteristic two. All sixteen outputs matter.

| Two 4×4 inputs | ℤ | F₂ by reduction | ℤ[1/2] | ℚ |
|---|---|---|---|---|
| Symmetric | 32 | 32 | 30 | 30 |
| Skew symmetric | 22 | 22 | 20 | 20 |

The [structured factors](https://github.com/khoruzhii/flip-cpd/tree/9eeb17f487f14103d7128cf290ae61535d8983b1/data/schemes_paper) admit output divisors four and two respectively after clearing the rational inputs. The starting symmetric schedules use 152 integer sums, 121 binary sums or 186 sums and sixteen divisions by four at rank 30.

## Where the two catalogues overlap

He's [November table](https://github.com/heht24-cyber/fmm-oblique-records/blob/8822c8e8dcb56e1a53a3cdc243ba14bba4d840bd/results_summary.json) reports a total saving of 1,461 products against its historical comparison. Fourteen schemes are dyadic, meaning that all denominators are powers of two. The other 44 use additional primes.

| Format | He | Later rational table | Denominator of He's output factors |
|---|---|---|---|
| 9×11×11 | 702 | 702 | 256 |
| 9×11×15 | 949 | 948 | 64 |
| 11×11×16 | 1,224 | 1,224 | 8 |
| 12×13×13 | 1,270 | 1,265 | 59,904 |
| 13×14×15 | 1,644 | 1,644 | 108,800 |
| 14×14×15 | 1,709 | 1,709 | 54,400 |
| 14×15×15 | 1,836 | 1,836 | 54,400 |
| 14×16×16 | 2,110 | 2,110 | 29,030,400 |
| 15×15×16 | 2,105 | 2,105 | 50,400 |
| 15×16×16 | 2,173 | 2,173 | 50,400 |

The [two later files](https://github.com/dronperminov/FastMatrixMultiplication/tree/acc86862eef69fc63df4fdbf93be3dc3d5bf0b0c/schemes/known/avivorly) have output denominators 64 and 1,024. The second also removes all odd denominator primes. These gains predate this comparison. For the other 48 formats at least one dimension exceeds 16, outside Perminov's table.

[Exact checks](results/portal.csv) cover all 58 oblique records and both replacements. The verifier cleared the denominators and checked 2,359,732,232 coefficients in the archive and 6,318,009 in the replacements. The largest bound on any product or partial sum was 1,932,143,116,713,939,939. Each computation fit in a signed 64-bit integer.

For the shared 9×11×11 formula the [new factors](peer_contributions/oblique/) reduce the common denominator from 256 to 16. Perminov's [comparison rule](https://github.com/dronperminov/FastMatrixMultiplication/blob/acc86862eef69fc63df4fdbf93be3dc3d5bf0b0c/src/schemes/fractional_scheme.py#L74-L81) first compares the largest denominator.

The next comparisons use the number of fractions, the largest absolute integer, its frequency and the sum of absolute numerators times denominators. The tuple changes from (256, 9478, 176, 4, 655371) to (16, 9540, 16, 12, 138949).

## How to read and verify the files

He stores compressed JSON. The keys `format` and `n` give [a,b,c], while `rank` and `m` give the product count r. Each of `u_sparse`, `v_sparse` and `w_sparse` has r rows of [index,value] pairs. Indices start at zero and follow row order in A, B and AB. Their widths are ab, bc and ac. Values are integers or quoted fractions.

The fields `ring`, `denominator` and `invertible_primes` describe the coefficients. Source, gain, trial and certificate fields record earlier results. The [original verifier](https://github.com/heht24-cyber/fmm-oblique-records/blob/8822c8e8dcb56e1a53a3cdc243ba14bba4d840bd/verify_all.py) computes the identity from the factors.

It clears denominators by mode, with product D, and bounds each residual by D plus the sum over products of the three largest absolute entries multiplied together, one per factor row. It checks all equations modulo distinct primes whose product exceeds twice that bound. Splitting residues at 15 bits keeps the dot products exact under the rank guard. Two rational trials and a changed entry provide extra checks.

Oblique deletion removes one dimension by embedding the smaller coordinate space with E and projecting it back with P, where PE is the identity. For a row deletion, the left factors become EᵀU and the output factors become PW. Choosing a noncoordinate kernel can kill terms missed by dropping a row. A dependence among paired factors then allows one complementary factor to absorb another.

Perminov's full JSON uses `n` for [a,b,c], `m` for r and `z2` for arithmetic modulo two. The dense arrays `u`, `v`, `w` have r rows and widths ab, bc, ca. The last array lists (AB)ᵀ. Entry (i,j) of AB therefore uses column ja+i. The optional `multiplications` and `elements` strings display equations. Array entries can include rational strings.

In reduced JSON the three input lists for linear work have lengths ab, bc and r. Each `u_fresh`, `v_fresh` or `w_fresh` row appends one sum of earlier wires in its own list. Each term has `index` and `value` fields. The final `u`, `v`, `w` arrays have r, r and ca rows, with the outputs still transposed.

A row of t signed terms costs t−1 additions, counting temporary and final rows. The expanded support size less 2r+ac gives the direct count. Independent expansion matched both `complexity` counts, all three stage totals and the ternary factors' permitted range for 117 schedules. All 2,707,187 integer coefficients passed.

## Paths, lifts and two reader fixes

The [path collection](https://github.com/dronperminov/flip-graph-paths/tree/619e50b7bfea1060cb35f86734bce3c46d63d57e) uses `dimension`, `rank`, `mod` and a `path` array. Zero modulus denotes ordinary arithmetic. Each step names an `op`, a mode order `i,j,k` and two current term positions `index1,index2`. Positions start at zero and change when a term disappears.

If the first factors agree, a flip changes (b₁,c₂) to (b₁+b₂,c₂−c₁). For a₁=s a₂ the second component becomes c₂−s c₁, with s stored as `scale`. A reduction merges terms with two equal factors and deletes one position. The 47-product binary path labelled nearest uses 126 flips and 17 reductions. The path to the original published factors uses 130 and 17.

Perminov's [sign solver](https://github.com/dronperminov/FastMatrixMultiplication/blob/acc86862eef69fc63df4fdbf93be3dc3d5bf0b0c/src/lifting/ternary_solver.py) fixes each binary zero and varies signs at ones. A full lift modulo four also allows a two at every zero. A failed sign search alone cannot rule that out.

* [Sparse reader patch](peer_contributions/sparse_reader.patch). A scalar row `[[0,17],[0,1]]` silently becomes one because the second key overwrites the first. Negative indices also address valid array elements. The patch rejects malformed rows and keeps the bounds active with assertions disabled. A scalar residual equal to the product of all sixteen moduli tests the latter guard.

* [Rational parity patch](peer_contributions/rational_parity.patch). The [conversion routine](https://github.com/dronperminov/FastMatrixMultiplication/blob/acc86862eef69fc63df4fdbf93be3dc3d5bf0b0c/src/schemes/scheme.py#L444-L451) truncates 1/3 to zero at the default scale. For the scalar triple (1/3,3,1) every residue should be one. The patch takes numerator parity for odd denominators and rejects even ones.

The patches target the two pinned sources. Their tests reproduced eight and five failures respectively before the changes. Both applied cleanly and passed the tests on copies. The first patch also passed the original 702-product check. These input problems do not invalidate any of the checked catalogue rows.

## Further sources and replay

The [public inventory](results/portal_owners.tsv) covers both authors' projects, including two forks each. He's other projects include checks on floating point summation order and evaluation with integer arithmetic. None of the other descriptions identified a second matrix rank collection.

Perminov's related work includes [ternary flips](https://github.com/dronperminov/ternary_flip_graph), [numerical search](https://github.com/dronperminov/numerical-fast-matmul) and [62,029 distinct rank patterns](https://github.com/dronperminov/rank23_3x3_dataset) at 3×3. The last is a source of different starting factors when a fixed circuit resists further savings.

His [ternary reducer](https://github.com/dronperminov/ternary_addition_reducer) shares repeated sums. His [linear expression library](https://github.com/dronperminov/linear-expressions-optimization) also searches for combinations of intermediate vectors. Other entries include the earlier matrix collection, a parallel flip implementation, a vector reducer and forks of a rank digest and an addition reducer.

The optional [source audit](tests/portal.sh) takes the two pinned checkouts in table order. A third argument accepts the 60-product expression above. A fourth accepts a directory with the five dense files from the [four schemes](https://github.com/Mizar-107/FastMatrixMultiplication/releases/tag/v2026.12.26-zt) and the [single scheme](https://nullcline.taiwancapex.com/api/hutter/bundle?entry=34).

The audit regenerates the tables, checks a wrong sign and tests the patches in a temporary copy. It needs the peer reader's numerical array dependency. The main replay uses the bundled search inputs.
