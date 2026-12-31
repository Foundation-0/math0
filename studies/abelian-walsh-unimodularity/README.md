# Unimodular Walsh row sets and regular matroids on abelian 2-groups (`studies/abelian-walsh-unimodularity/`)

This study decides, for every `k`, which sets of rows of a Hadamard (Walsh) matrix allow rounding with no error at all. The answer is a short list of building rules, and equally a short list of forbidden patterns. The main theorem is proved in Lean for all `k` with no open hypotheses.

It is written for `Foundation-0/math0`. It extends track `I1-W` (`studies/walsh-placement-rounding/`, written for `Moissanite-Labs/pc-wsc`), which sorted the sets for small `k` and proved special families for all `k`.

## The question

Number the `N = 2^k` rows and columns of the Walsh matrix by `k`-bit vectors. The entry in row `s` and column `x` is `(-1)^(s.x)`. Choose a set `S` of rows.

Start from integer weights and add a rational edit that the rows in `S` cannot see. Round each weight down or up. `S` is called **safe** if some choice of roundings always leaves every row in `S` unchanged. For this matrix, safe is the same as **unimodular**: all nonzero maximal determinants of the chosen rows have the same absolute value.

## Main results

**Theorem 1.** For every `k`, a set is safe exactly when it can be built from the empty set by five rules. The rules are invertible affine maps, complements, placing a set in a hyperplane, copying a set along a direction, and the union of two complementary subspaces.

The same sets are described by what they must not contain. Merge pairs of rows `s` and `s + c`, take complements, and repeat. A set is safe exactly when this never reaches a forbidden set. The forbidden sets are one infinite family `O_k` and five single types in dimensions `4` and `5`.

**Theorem 2.** Let `G` be a finite abelian group whose order is a power of two. Every regular matroid on the elements of `G` that is unchanged by all translations is one of the matroids given by the matching building rules, with its labels. A regular matroid is one that comes from a matrix whose square subdeterminants are all `0`, `1` or `-1`.

**Theorem 3.** Two regular matroids with `42` and `72` elements have symmetry groups that move any element to any other, are 3-connected, and are neither graphic nor cographic. They glue the graph `K_7` or `K_9` to copies of `M*(K_{3,3})` along the lines of a Steiner triple system.

**Theorem 4.** In cyclic groups of order `2^j` the forbidden sets can be listed by a recursion on `j`. The first one is `{0, 1}` in the group of order four. Their number grows without bound: up to affine maps there are `1`, `10` and `119` for orders `4`, `8` and `16`.

`THEOREM_AND_PROOFS.md` has the full statements and paper proofs.

## What checks each claim

The engines do not cover the same claims.

| Claim | Lean `v4.36.0` kernel | Python with exact integers and fractions | Paper proof |
| --- | --- | --- | --- |
| Theorem 1: safe, the five rules, and no forbidden set are equivalent | All `k`, no hypotheses (`safe_iff_U`, `excluded_minor_iff_U`) | Unimodularity of every set for `k <= 5`, up to affine maps | Yes |
| Safe is the same as unimodular | No | No | Yes, Lemma 1.1 |
| `O_k` is unsafe, with determinant ratio `2^(k-1) : (2^(k-1) - 2)` | All `k >= 3` | `k = 3` to `6` | Yes |
| The number of safe sets | No | `k <= 5` | No |
| Theorem 2 | Single steps only, listed below | All `11` nontrivial groups of order at most `16` | Yes. It uses classical theorems of Seymour, Whitney, Brylawski and Lucas |
| Theorem 3 | No Lean part | Both matroids, all claims | Yes |
| Theorem 4 | Transversals, lifting rule, first forbidden set. Labelled counts for orders `4` and `8`: `12` and `44` sets in the family, `4` and `144` forbidden | Labelled counts, and the counts `1`, `10`, `119` of affine orbits, for orders up to `16` | Yes |

**The step of Theorem 2 that rests on classical results.** The proof splits a matroid with Seymour's decomposition and recognizes a complete bipartite graph with Whitney's theorem. This part is a paper proof. Lean does not check it, and no computer run covers it beyond order `16`.

### Proved in the Lean kernel

The package has `39` `.lean` files and `15,047` lines. The library imports only `Init`, and only the audit file imports `Lean`. All `2,717` constants rest on at most the axioms `propext` and `Quot.sound`. None uses `Classical.choice`, `sorry` or `native_decide`.

| Lean name | Statement in words | Scope |
| --- | --- | --- |
| `safe_iff_U` | A set is safe if and only if the five rules build it | all `k` |
| `excluded_minor_iff_U`, `safe_iff_noForbiddenMinor` | The same sets are those that never reach a forbidden set | all `k` |
| `lemmaA_projection_closure` | Merging rows along a nonzero direction and taking complements keep a set safe | all `k` |
| `not_safe_Ok_and_det_ratio`, `det_ratio_six` | `O_k` is unsafe, with two nonzero determinants in the exact ratio. At `k = 6` it is `16 : 15` | all `k >= 3` |
| `not_safe_sporadics` | The five single types are unsafe | `k = 4, 5` |
| `large_dim` | Take `S` and its complement. Suppose every merge of either one lies in the family, and so does every merge of the complement of such a merge. If neither of the two is a forbidden set, `S` is in the family | all `k >= 6` |
| `missing_point_U` | If two members of the family partition the nonzero vectors, one of them does not span | all `k >= 1` |
| `quad_det`, `quad_obstruction` | The diagonal points of a quadrangle have determinant `-2abc`, so they do not lie in a plane | commutative rings without zero divisors where `2` is not `0` |
| `FinAb.two_sep`, `FinAb.three_sep_two` | Uncrossing a smallest separation gives a subgroup | every finite abelian group, and every finite abelian 2-group |
| `normalize`, `marker_pair` | Lifts that fix a marked element form an action, and then a column repeats | fields, and `F_2^m` |
| `transversal_excluded`, `excluded_lift` | Every transversal is forbidden, and forbidden sets lift by the stated rule | cyclic groups of order `2^j` |

For `k <= 5` the kernel replays an orbit certificate. It grows sets one point at a time over `210` representatives at `k = 5` and checks `3,492` steps. This covers all `382` affine types without listing the `2^32` sets. For `k >= 6` the Lean proof is a general argument with no case search.

`CheckSignatures.lean` audits the compiled package. It holds a second copy of the `99` definitions behind the statements and of all `33` inductive types, and compares them with the library term by term. It also compares the `40` headline statements, the axioms of each, and the full list of modules, imports and constants.

Two parts of the audit cover things that leave no constant behind. It pins the priority of all `39` registered instances. It also reads the text of `Check.lean` and accepts only the pinned `#print axioms` commands in the pinned order.

Two further checkers accept the package. `leanchecker --fresh` replays it in Lean's own kernel, and `r4.sh` runs that. `nanoda`, a separate kernel written in Rust, checked an export of `5,023` declarations with `propext` and `Quot.sound` as the only allowed axioms. `r4.sh` does not rerun `nanoda`.

### Recomputed in Python

`src/verify_m1_abelian_walsh.py` only reads files. It recomputes every count, matrix, orbit and list in the three witness files and compares each stored field with its own value. This includes the certificate and connectivity fields of the hubs. The pairs of bases that show a set unsafe are a free choice, so the verifier checks what they prove. The two records of how the work was run and the Lean receipt are compared with pinned values.

| What | Result |
| --- | --- |
| Affine types for `k = 1` to `5` | `3`, `5`, `10`, `32`, `382`, of which `3`, `5`, `9`, `19`, `41` are safe |
| Safe sets for `k = 3`, `4`, `5` | `200`, `16,184`, `2,598,424` |
| Regular translation-invariant matroids on the `11` groups of order `2` to `16` | `1671`, all in the family |
| Marked matroids for `m = 2`, `3`, `4`, of rank up to half the size | `11`, `97`, `20861`, of which `4`, `36`, `696` are regular with an essential marker. No counterexample to the marker lemma |
| Hubs | `42` elements of rank `20`, and `72` of rank `32`. Each has one orbit |
| Forbidden types on all abelian 2-groups of order up to `16` | `187` |

For each safe type the verifier builds a matrix and checks it. Each unsafe type has two unequal determinants and a primitive integer vector in the row space of `H_S`, with minimal support and entries of two absolute values. This differs from the Lean proof, which uses vectors in the null space of `H_S`. For `k <= 4` every type is also tested straight from the definition.

The verifier rejects `241` of `241` planted faults, each with its expected error code out of `131`. The vendored MIT `counterfactual-harness` matches `13/13` pinned files and rejects `13/13` of its own faults. It grades `738` exact checks with `final_score = 1.000000000000`. That score says the listed checks all completed. It does not measure model quality.

The generator writes raw witnesses only. It contains no field that is graded, and the verifier refuses it if one appears. The verdict in `data/m1_verdict.json` is printed by the verifier from its own live results. Neither program uses random or pseudo-random numbers.

The harness also asks whether four symmetries leave the answers unchanged. Two things happen if a symmetry is replaced by the identity map:

- The live run stops with the error `EQUIV_NOOP_TRACE` and exit code `1`, because nothing moved.
- That arm scores `0`. Graded upstream, this one zero turns the whole score into `0.000000000000`, and the harness exits with code `1`.

Every normal run computes the second case for each of the four arms and reports it under `identity_substitution`. `r4.sh` repeats the four gradings through the command line of the harness.

## Ideas that failed

These seven statements came up during the work and are false. The counterexamples are kept so that nobody has to find them again.

1. **`O_k` is the only forbidden family.** It fails at `k = 4` and `k = 5`, at the five single types.
2. **`R_10` is the only regular matroid that is 3-connected, transitive on elements, and neither graphic nor cographic.** The two hubs of Theorem 3 are counterexamples.
3. **Gluing cographic matroids along a triangle stays cographic.** Take `K_5` on the vertices `0` to `4` without the edge `34`, and glue `M*(K_{3,3})` along the triangle `012`. This gives `R_12`, which is neither graphic nor cographic. The choice of triangle matters: gluing along `013` gives a matroid without an `M(K_5)` or `M(K_{3,3})` minor, so that one is cographic.
4. **The marker lemma holds for any marked element.** Adding a loop to the matroid of `K_{4,4}` breaks it. The marker must be neither a loop nor a coloop.
5. **One choice of outside elements shows all three points of a 3-separation.** With three outside elements this fails in `M(K_4)`. Each point needs its own choice.
6. **Each group order has a bounded number of forbidden types.** In cyclic groups of order `n` the transversals alone give at least `2^(n/2)` forbidden sets.
7. **The group `F_2^5` acts freely and transitively on the `32` edges of the four-dimensional cube.** The largest subgroup of this kind that acts freely has order `8`.

Items 3, 5 and 7 were checked in the research notes and are not replayed by this package.

## Prior work

We label known results `N0`, and results for which our literature search found no earlier source `N2`. The search covered full texts and citation lists. It cannot rule out a source we missed.

**The closest known result (`N0`).** D. I. Bernstein and S. Sullivant classified all unimodular simplicial complexes (*J. Combin. Theory Ser. B* 123:97-125, 2017, `arXiv:1502.06131`, Theorem 6.3). These are the sets `S` that contain every subset of each member. Theorem 1 drops that condition.

The six-point set `{1, 2, 4, 6, 8, 9}` is forbidden here and is not affinely a simplicial complex. Three of their forbidden complexes, `J_2`, `O_6` and its dual, are not minimal here, since some affine projections of them reach a smaller forbidden set. Projections along a coordinate do not, because they delete a vertex of the complex, and that leaves a unimodular one.

| Source | What it already gives |
| --- | --- |
| D. I. Bernstein and C. O'Neill, *J. Algebraic Statistics* 8(2):29-43, 2017, `doi:10.18409/jas.v8i2.66`, `arXiv:1704.09018`, Proposition 5.1 | Circuits for the simplicial case |
| P. D. Seymour, *J. Combin. Theory Ser. B* 28(3):305-359, 1980, Theorem 4.1 | Decomposition of regular matroids. Theorem 2 uses it |
| H. Whitney, 1933 | Graphs with the same cycle matroid. Theorem 2 uses it |
| T. H. Brylawski and D. Lucas, 1976 | Uniqueness of representations of binary matroids. Theorem 2 uses it |
| K. Truemper, *Matroid Decomposition*, 1992, and J. Oxley, *Matroid Theory*, 2011 | Textbook background |
| A. Delandtsheer and H. Li, *J. Algebraic Combin.* 3(3):285-290, 1994 | Matroids that are transitive on bases, a stronger condition than in Theorem 3 |
| G. Ding and H. Wu, `arXiv:1410.0954` | Unavoidable parts of large 3-connected regular matroids |
| N. Giansiracusa and J. Manaker, `arXiv:1810.08674` | Group actions on matroids over the Boolean semifield. The paper does not treat regular matroids |
| S. D. Berman, *Kibernetika* 3(1):31-39, 1967 | Group codes as ideals in group algebras |
| Track `I1-W`, `studies/walsh-placement-rounding/` | The definition of safe, and the counts of safe sets for `k <= 5` |

**New here (`N2`).** The all-`k` equivalence in Theorem 1 with its list of forbidden sets. The classification in Theorem 2 for every finite abelian 2-group. The two transitive hubs of Theorem 3. The recursion in Theorem 4.

## Scope and limits

- The paper proofs have not been reviewed by outside referees.
- Lean's definition of safe is the rounding definition. That it agrees with unimodularity is a paper proof.
- The Lean proof for `k >= 6` follows the plan of the paper proof with different case splits, so the two are separate arguments.
- Lean has no theory of matroids here. Its lemmas for Theorem 2 speak about vectors, functions and finite groups. Connecting them to matroids is a paper step.
- In Lean the cyclic family is defined by the parity recursion. Its agreement with the group rules is a paper proof.
- The orbit counts for the hubs need the swap of `x` and `y` columns at each line. The `168` and `432` point symmetries alone have orbits of `21` of `42` and `36` of `72` elements.
- A structural list of forbidden sets is open for groups that are neither cyclic nor of the form `F_2^k`. Theorem 1 covers `F_2^k`.
- One agent wrote both the data generator and the verifier. They share no code by import, but they are not independent authors.
- The study reports no accuracy or speed numbers for any model.

## Reproduce

You need `elan` with Lean `v4.36.0` and Python 3 (`3.14` was used here). Run:

```sh
./r4.sh
```

The script checks every file against `SHA256SUMS`, builds the Lean package from nothing, replays it with `leanchecker`, runs the verifier in three Python modes, recomputes the verdict, runs the planted faults, and checks all files again. It ends with `ALL_M1_R4_CHECKS_PASSED`. It took about `3` minutes on a laptop, most of it in `leanchecker`.

The verifier also runs on its own. It refuses the bundle if a file is missing, added or changed, or if `lean/.lake` exists.

| Command | What it does |
| --- | --- |
| `python3 -I -B src/verify_m1_abelian_walsh.py` | Checks the bundle and prints a report |
| `... --require-lean` | Also refuses a placeholder in place of the Lean receipt. It can be added to `--fault-test` |
| `... --fault-test` | Checks the file list, then runs the planted faults |
| `... --emit-verdict` | Recomputes the verdict and prints it. This mode reads neither the stored verdict nor `SHA256SUMS` |

| Exit code of the verifier | Meaning |
| --- | --- |
| `0` | Every check passed |
| `1` | A check refused the bundle: a wrong value, digest or format, an extra file, a link, or a file that is not regular |
| `2` | A required input file is missing, empty or only whitespace, or the command line is wrong |

With `1` or `2` from a check, one line on stderr names the reason and stdout stays empty. `r4.sh` exits with `0` only if everything passed.

| Path | Content |
| --- | --- |
| `lean/` | The Lean package `AbelianWalsh` |
| `src/generate_m1_witnesses.py` | Writes the three witness files, by searches in a fixed order |
| `src/verify_m1_abelian_walsh.py` | Recomputes them, prints the verdict and holds the planted faults |
| `data/` | Witnesses, the Lean receipt, the graded verdict and two records of how the work was run |
| `vendor/` | `counterfactual-harness`, under its MIT license |
| `r4.sh`, `SHA256SUMS` | The full check and the digests |
