# Integral, cone and filtration comparisons

## Verdicts

| Result | Exact outcome | Status |
|---|---|---|
| Inverse Lefschetz readings | From 84 readings, the two determinants $-512h^3,-8192h^3$ recover the complex coordinates and transverse Gram form. The squared Glennie invariant follows for every compact real Albert triple, including $h=0$. | N1_prov |
| Averaged degree two test | At $(7,30,75)$ the integral orbit counts $(177705,921510,116235)$ pass primitive positivity and all harmonic degrees with up to two anchors. | Exact feasibility; priority unresolved against de Laat et al. |
| Smaller cone | For $6\det$ on integer coordinates and $12\operatorname{tr}$ there are exactly 51 eligible primitive positive rank one vectors. Their hull spans dimension 27. All 196608 facets allow numerical type I updates. | Numerical result under the specified fibre gate; geometric interpretation conditional |
| Local modifications | The full sequence of truncated indices determines the type at fixed rank. The explicit integral Frobenius extension has a complete trace of coefficient obstruction modulo changes of splitting. | N0 for Smith theory and extension theory, N1_prov for the comparison |
| Simultaneous integral obstruction | On the tensor comparison the stabilization depths add. At $m=4$ and order 8 the 2-primary length stabilizes at 75 at depth 5. | N1_prov for the joint calculation |
| Elliptic realization | Scalar correspondences on sums of $h^1(E)$ give the multiplicity model. The curve has 8 points at 5. Both special identities vanish by free word expansion. | N0 |
| Marked covers | A pair of power maps separates outside ramification from marked weight. Distinct targets of branching can have the same weight. | N0 |

N0 denotes a standard or previously supplied fact. N1_prov denotes a candidate contribution in this comparison. Theorem 5 addresses the inverse-Lefschetz question on the compact real Albert algebra. [Foundation-0/math0#531](https://github.com/Foundation-0/math0/pull/531) formulates this question as a follow-up to issue [Foundation-0/math0#523](https://github.com/Foundation-0/math0/issues/523). We retain N1_prov for the global argument and the closed determinant formulas. This tag makes no priority claim. The comparison with published 4-point bounds at (7,30,75) has not been completed. The cone gate is imported conditionally from open [#531 at 6d038d0](https://github.com/Foundation-0/math0/blob/6d038d0132b28152251d9baa09f551f4222a49b8/studies/hodge-motives-corpus-bridge/MANUSCRIPT.md), Theorem 4 Step 5 and research question 1, which invoke semiampleness. The three trace-one rays require r=2; no fibration is constructed. The numerical type I arithmetic holds for any integral wall form and adds no geometric evidence.

### Values checked against the calculations

* The reconstruction uses $Q_8=2h\operatorname{Im}\det Z$. If $h=0$, return zero. Otherwise solve both systems. The four entries $033,036,066,333$ suffice on the collision family. Identical tables can have $Q_8=+4$ and $Q_8=-4$.
* The moments give $t=683/13505$ and $v=-147/13505$, with 32055 negative triples. The primitive eigenvalues are $1620/18033911,433350/45395707,208360944/226978535$. The tail margins for two, one and zero anchors are $7717/18125,641/1152,194323/308357$.
* The count $51=3+48$ uses the integer coordinate lattice with 16 units per octonion slot. The Coxeter maximal order has 240 units per slot, so the same trace gate gives $3+720=723$ rays there. On the coordinate lattice the sum of the 34 tight rays on each facet has cube 57600.
* The combined length 75 at order 8 and degree 4 becomes 150 on the rank two elliptic realization.

## Falsification ledger

* Total index loses the partition. Equal individual leg types permit both strict fusion and equality. Equal Gram and determinant permit different residue kernels. A single residue flag loses deeper information. Even the entire lattice chain misses the closing cocycle.
* The bare axioms give no exterior power operation. Local modifications with a Witt Frobenius do not construct an absolute global shtuka. The height model uses finite places.
* The usual reverse norm overestimates loss already in degree three at 2. The split rational idempotent at order two does not glue integrally. Integral self-adjoint composition with division by two fails in size two. The motive comparison is on multiplicity lattices.
* The relative bound is $1440/19$. Its floor is 75. The raw four point determinant has zero diagonal, so primitive projection matters. The averaged law is compatible with a spectrum refuted by a subset inequality with margin 630. Actual size 75 is excluded by [math0 #527](https://github.com/Foundation-0/math0/pull/527). Arbitrary higher moment constraints remain outside the result.
* The ordinary 20 readings miss even the square. The extended table separates the familiar pair in 12 places, yet loses sign on a different pair. A differential rank computation alone would leave global determination unresolved.
* The fibre test applies to primitive classes. A primitive positive class of trace 5 excludes the full cone. Divisorial facets fail the Hessian test. The surviving local flop formulas do not certify contractions, a global chamber decomposition or a Calabi-Yau threefold.
* Numerical branch weights fail to distinguish covers with different branch loci. No implication for a fundamental group reconstruction theorem follows.

## Four tests of the explanation

Start with the required output. To reconstruct a quantity, identify the smallest missing measurement for the stated family. To refute recovery, exhibit two inputs in one fibre. The four columns test dependence on samples, coordinate choices, passage to a quotient or inverse, and the final proof.

| Problem | T1. Beyond samples | T2. Normalization | T3. Quotient or inverse | T4. Deciding evidence |
|---|---|---|---|---|
| Legs | Any discrete valuation ring | Primitive bases and fixed rank | Framing changes the orbit relation | Minors and a nonzero extension class |
| Integral realization | All prime powers and degrees | Orbit sums versus monomials | Invert over the rationals, then clear denominators | Block elimination and digit borrows |
| Motive | Free words for all associative targets | Product pairing on multiplicities | Forgetting the lattice loses index | Integral half-product failure |
| Positivity | Harmonic tail covers all degrees | Positive volume and primitive projection | Switching and permutation averaging forget a selected subset | Positive blocks and the subset gap |
| Reconstruction | Hyperplane multiplicities replace interpolation on generic samples | Fixed slot order and real form | Inverse multiplication retains two linear systems | Determinant factors and singular vanishing |
| Cone | All integer rays at the allowed traces | Primitive in the full chosen lattice | Dual wall prices change under a flop | Cofactors and Hessian ranks |
| Covers | All degrees at least two | Target points fixed | Reduced support loses branch positions | Distinct branch loci |

## Reproduction and assurance

The scripts use only the standard library and target language version 3.11 or later. From the directory containing the eight files and the manifest, run

```
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2
```

The write option regenerates the machine receipt and manifest after successful tests. The human receipt is external to the manifest.

There are 141 arithmetic fields and two document checks. The sections four, albert, cone, local, integral and motives contain 33, 23, 12, 23, 35 and 15 fields. Each field can contain a matrix or a complete grid. Both implementations reconstruct from readings alone on rationally split examples with rational normal coordinates. They compare the direct invariant before and after rotations, including singular cases. They evaluate every signed facet on every ray, sample ranks in all three families and test constructive membership on interior, boundary and exterior points. The written arguments cover the general statements under their listed hypotheses; finite checks are not formal proofs.

The verifier runs in three interpreter modes. It compares selected numerical claims and selected logical clauses in both documents with live calculations before checking whole document digests. The mutation suite uses cached results for 181 comparison and input faults. Another 31 faults run in temporary copies under the write option. These cover 16 edits to the primary calculation and its inputs, seven edits to the second implementation and eight resealed prose changes. Only the intended diagnostic counts as a kill. The checks do not establish the meaning of unparsed prose, external results, geometric realizability or priority.
