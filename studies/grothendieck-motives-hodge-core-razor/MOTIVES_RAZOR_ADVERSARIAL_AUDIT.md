# Adversarial audit of elementary expansion and finite positivity

## Reading the challenge

I checked all 476 lines of `refs/ComparatorChallenges/GrothendieckElementaryExpansion.lean`. The goal at lines 465-472 concerns globular models. Its parameters carry no realization of cycles or Frobenius. The last proof term is `sorry`. The following checks are mathematical. No kernel verification is claimed.

* Lines 61-70, 115-145 and 158-188 distinguish a table's last globe from its height. Attachments identify the target seam on the left with the source seam on the right. At the level of geometric cells their two legs cover the result by pointwise pushout. A model sends the specified sums to pullbacks (317-324). There is no general assumption that a pushout of models is computed pointwise.
* Lines 343-352 use the **source** face. With conventional right-to-left composition let $s$ be the disk map induced by the chosen unit (384-401). Then $sJ=1$. The pushout applied to $(1_X,as)$ supplies $r$ with $ri=1_X$ and $rb=as$. This makes both quotient maps split injections, using base-cell naturality (420-454). It gives no right inverse to $i$.
* Lines 408-418 use quotient **types**. The index $k$ in the second quotient denotes loops of dimension $k+1$. One must either work with zigzags or prove that joining is an equivalence. The unit, a reversed boundary on a globe, and the two-edge table glued at the common endpoint prove reflexivity, symmetry and transitivity by 261-279 and 304-306. Each arity has height at most the dimension of its filler. Any joining chain of based loops stays over the same boundary by globularity.

### Independent check through dimension $n$

Write $e=ir$. First restrict the labels of each shape in $Y$ to those fixed by $e$ on all geometric cells of dimension less than $n$. This restriction respects base maps and glues on tables. The arrows of $C$ whose evaluations preserve the restriction form a wide subtheory. In fact a glued arrow preserves the restriction exactly when both restrictions to the two legs do. This verifies the sum condition in 223-231.

The stage inclusions lift to this subtheory. Initiality starts the lift. At a generator of output dimension $d<n$, its arity has height at most $d$ and hence a restricted input is fixed in its entirety. Naturality fixes the output. For $d\ge n$ all tested cells on the output globe lie in its two boundary faces, already lifted. Freeness lifts the next stage and uniqueness after projection gives its original inclusion. The colimit gives a section over the identity (281-302). Thus every operation preserves the restriction. This uses the theory presentation, independently of the model presentation at 366-380.

The restriction now defines a submodel containing $i$ and $b$. All faces of $b$ below $n$ factor through its source by the face composition rule. Pushout uniqueness forces the submodel to be all of $Y$. In particular the retraction is injective on cells below $n$.

Repeat with the added requirement that each geometric $n$-cell be joined to its $e$-image. Only generators of dimension $n$ need a new argument. Their input tables have height at most $n$. Change one top-dimensional label at a time along a joining cell. Such changes preserve every seam. Replace the corresponding globe in the table by a globe of dimension $n+1$. On free models the enlarged table is an expansion of the old one along its selected globe. Indeed by Yoneda a map out of it amounts to the old labels and an $(n+1)$-cell with the specified source. The target inclusion of the old table also exists since all seams of that entry are below $n$. Both inclusions split the same collapse by the unit. They agree on all cells below $n$ by the preceding paragraph applied to this expansion. Consequently the two substitutions into the generator are parallel, and the enlarged table has height at most $n+1$. A filler joins the output labels. Concatenating these joins proves the requirement by naturality. For $n=0$ there are no dimension-zero generators and the new target is joined to its old source by $b$ in reverse. This proves surjectivity on components and on based loop classes through dimension $n$, including the empty range of positive dimensions when $n=0$.

### Stress test of the stronger comparison argument

I checked the report's extra dimension separately.

1. The comparison groupoid uses classes of $(n+1)$-cells. To change one representative in a composite, enlarge one entry to dimension $n+2$. The outer faces agree and the height permits an $(n+2)$-filler. The groupoid laws follow on strings of height at most $n+1$. One cannot apply the same uniqueness test on an arbitrary taller arity.
2. The auxiliary theory needs only one fixed model and the free shapes, indexed by a point and the small shape type. For each pair of these fixed models the natural transformations are small in the hom universe. Naturality is a property. Gluing the lifted functors uses the pullback on comparison arrows as well as objects. The colimit section requires uniqueness after projection at **each** stage.
3. In generator dimension $n$ the lifted boundary functors force parallelism of the two substitutions in the free enlarged shape. The doubled strings for comparing composites retain all lower seams. Class independence uses height $n+2$ only when comparing $(n+1)$-operations. Preservation of identities follows from invertibility and idempotence.
4. In dimension $n+1$, runs are maximal strings joined along $n$. The comparison to a constant run uses prefix paths from its first vertex. Conjugating by these paths leaves a constant comparison by the successive square equations. All other seams have dimension below $n$, so representatives for distinct runs can be chosen independently. This covers a run of length zero, shorter entries, and $n=0$, when a table of height at most one is a single run. Naturality from the two free shapes and closure of the square under composition give the required square. Above this dimension both faces cover all comparison tests.
5. On the attached globe the comparison from $b$ to $eb$ uses the identity at the source and the inverse class of $b$ at the target. The diagonal on $iX$ supplies the prescribed identity comparisons on both ends of a based $(n+1)$-loop. Its class therefore equals that of its $e$-image.

**Limit.** For dimension $j\ge n+2$, comparisons record no equation between the two $j$-cells modulo joining. Surjectivity would require $[z]=[ez]$ there as well. The argument proves a range and split injectivity in all degrees. The remaining surjectivity is unresolved here. This gap is neither a counterexample nor a consequence of a finite signature calculation. **NO_FORCED_LINK**.

## Independent finite checks

`verify_motives_hodge_razor_independent.py` was written from the equations, example data and source texts before the other implementation was available. It reads no verifier, generated certificates or output logs. Matrices are tuples of columns. Elimination tracks the original vectors in each dependence. Congruence reduction handles symmetric forms even when every diagonal entry is zero by testing sums of two basis vectors. All divisions in the computations use rational operands or exact integer quotients.

The first dependence of $1,T,T^2,\ldots$ gives the monic minimal polynomial of degree $d$. The Gram matrix $(\operatorname{tr} T^{i+j})_{0\le i,j<d}$ has rank equal to the number of distinct eigenvalues. Indeed over a splitting field it factors as a tall Vandermonde matrix, a diagonal matrix of nonzero multiplicities and the transpose of the first matrix. The first factor is injective and the last is surjective. Full rank therefore detects semisimplicity in characteristic zero even for nonsplit polynomials. The independent two-dimensional cross-check uses the discriminant and the scalar exception.

| Test | Observed distinction |
|---|---|
| Comparison order | All 7,998 square strings of length zero through two in the one-object groupoid of permutations on three letters reduce to the first comparison. Reversing the conjugation order fails. This checks the order of composition only. |
| Lefschetz powers | Codimension $r$ uses $n-2r$ for the isomorphism, $n-2r+1$ for the primitive kernel and $(-1)^r$ for the sign. The degree-zero boundary and vanishing primitive spaces are included. In $\mathbb Q[x,y]/(x^3,y^3)$ three choices of $h$ with two nonzero positive coefficients work. Taking $h=x$ drops the ranks to $(0,1,3)$. |
| Decomposition | The full string basis is reconstructed from the multiplication table. Primitive signatures before the sign correction alternate on the examples. For a length $m+1$ string the weight $j!m!/(m-j)!$ makes $L^\dagger=\Lambda$. Uniform weights give the immediate predecessor instead. The checks cover the bracket, interpolation, the weighted reflection $S$, and the adjoint conversion. Only the unweighted signed reflection is required to square to one. |
| Rank four | The ample subalgebra pairs perfectly and misses exactly $e$ in grade one. The parity action excludes $e$ and admits its square. The two eigenspace projectors have ranks three and one. Removing the restriction recovers every eligible class. |
| Rank six | The radical on the restricted image is exactly $\mathbb Q he$. The missing test $e$ pairs with $he$ to $-1$, and lowering sends $he$ to $e$. Ordered auxiliary weights admit product and inverse pairing and exclude lowering. These weights use an inequality, whereas the rank-four parity test uses equality modulo two. Adding $e$ repairs the radical. Removing $he$ also repairs testing while losing more eligible classes. |
| Rank five | The signed primitive Gram matrix is $\operatorname{diag}(1,2)$. The good and scalar Frobenius maps preserve multiplication and have adjoint product $3^{2r}I$ in each grade. The Jordan variant preserves graded covariance but fails both multiplication and normality. Its minimal polynomial on the plane is $(t-3)^2$ against $t-3$ for the scalar. |
| Indefinite controls | In an isotropic basis the altered primitive Gram matrix has off-diagonals one and diagonal zero. The self-adjoint $E_{12}$ is nonzero and square-zero. An isotropic cycle line can now spoil surface testing. An alternating similitude can also retain the Jordan block. The rational anisotropic case is different from positivity, as the tests with $\operatorname{diag}(1,-2)$ illustrate. |
| Correspondences | Weighted adjoint sends $E_{12}$ to $E_{21}/2$. The full trace metric has weights $(1,1/2,2,1)$, whereas ordinary product trace on $I,E_{12}$ has rank one. Adjoining the lost adjoint generates four independent matrix units in their span. On all 625 integer matrices with entries from $-2$ through $2$, normality in the positive metric implies the spectral test passes. Rectangular maps of ranks zero through two satisfy the two splitting identities. |

**Hypotheses that matter.** Grading, the ample class in the image and primitive positivity make symmetric dimensions sufficient for perfect testing. The powers of $h$ force one line in every grade. For a missing class the first possible extra line occurs in the middle of a surface, giving rank four. An imbalance needs two extra ambient dimensions in distinct complementary grades, so $n\ge3$ and rank at least six. A primitive Jordan block requires two independent starters in the same positive grade, giving total rank at least five under the stipulated covariance. These bounds concern the connected even model. The radical test concerns a faithful image algebra and ordinary trace. A kernel discarded by realization is invisible to that test. Membership of $F$ in an algebra, centrality there, and semisimplicity of that algebra are distinct hypotheses. Tensor structure, admissible duals and splitting of projectors must be supplied when using the categorical conclusion.

## Raw-source audit

The verifier pins the five complete input files by SHA-256 and compares every quoted block to its one-based inclusive line range, preserving indentation and line endings. The five Lean excerpts are at 465-472, 343-352, 304-306, 456-459 and 281-288. The twelve manuscript excerpts in the report come from `refs/curve389/<part>/paper.tex`. I also read the surrounding text.

| Part | Quoted lines | Context and transfer boundary |
|---|---|---|
| V | 133-138, 168, 193-195, 206 | Lines 147-165 assume geometric input and degree one for arithmetic Frobenius. The semisimplicity statement assumes semisimple input. Lines 200-206 distinguish the period action and allow nonzero monodromy. Both tensor examples satisfy covariance and have identical power traces, yet only one is semisimple. **NO_FORCED_LINK** from covariance to the arithmetic theorem. |
| XII | 210-214, 222-223 | Lines 194-231 require semisimple geometric input of weight $-1$ for the stated central formula. The local determinant uses geometric Frobenius on inertia invariants in the actual monodromy kernel. Trivial inertia in the tensor pair gives the same denominator $(1-t/3)^2$ after inversion, even though the restricted minimal polynomials differ. A separate test uses nontrivial inertia. **NO_FORCED_LINK** to a global order. |
| XIII | 200-201, 204-208, 255-256 | Lines 180-215 use specific extensions and shared coordinates at two primes. Each row has rank one. Stacking gives kernel and cokernel dimensions $(1,1)$ or $(0,0)$, and restriction to the second coordinate has ranks zero or one. Lines 237-258 include the Tate dual and the outside-$S$ condition. **NO_FORCED_LINK** from the matrix index to general Selmer groups. |
| XXIX | 3091-3092, 9653-9660, 9666 | Lines 3072-3104 concern the stated category of systems under the manuscript's assumptions. Lines 9653-9667 use a common rational span of actions and splitting. Kernels of rational intertwining equations commute with field extension. The commutant ranks four and two illustrate only this linear test. **NO_FORCED_LINK** from fullness for systems to surjectivity of a geometric cycle map. |

These are checks of attribution and hypotheses. They do not validate the global arguments in the manuscripts. The abstract cycle images are choices of linear data. **NO_FORCED_LINK** to a proof or disproof of Hodge, Tate, the Standard Conjectures or Bloch-Kato.

### Fault injection

In temporary copies under optimization, I changed one item at a time. The verifier rejected a Frobenius coefficient change, an incorrect Lefschetz exponent, a missing sign, a shifted lowering coefficient, a dropped transpose, an altered monodromy block and reversed path order. It also rejected a changed word in V, displaced line numbers in XII, an overlong range in XIII, an extra space in XXIX and changed indentation in the Lean goal. The original files were untouched.

## T1-T4 review

I checked all five sections of `RECURSIVE_WHY_PEEL_MOTIVES_RAZOR.md` against their claims in the report. In each row the final test has an explicit **NO_FORCED_LINK** boundary.

| Section | T1 prototype and control | T2 representation change | T3 failed inference | T4 stopping criterion |
|---|---|---|---|---|
| 1 | Collapse, compared with a split map missing a component | Paths on labels and prefix transport | Strict equality exceeds a join, and squares have limited dimension | Identity on the remaining quotient classes is still required |
| 2 | $he$ without and with $e$ | Pair via $S(he)=-e$ | An injection on one side misses the opposite kernel | Check all complementary dimensions under the standing assumptions |
| 3 | Parity restriction and its removal | Vectors as maps from the trivial line | The sign projector does not provide an invariant generator | Check inclusion before comparing dimensions |
| 4 | Scalar against Jordan, positive against split | Similarity with simultaneous metric congruence | A semisimple algebra may contain a nonzero nilpotent | Test the cyclic algebra for the individual operator |
| 5 | Same determinant, different joint ranks | Invert on the kernel and stack the equations | The index misses the change on a coordinate line | Compare the specified kernels over a common domain |

## Replay and integrity

I reviewed both scripts for imports, division and test failure paths. They use the standard library, with integer and rational numerical operands. Syntax checks found no bare assertions, floating literals or conversions to floating point. Neither script imports or executes the other. The primary implementation reduces rows and uses polynomial division. The independent implementation tracks column relations and uses the trace-rank criterion. The two outputs agree on the mathematical data, including signed primitive norms $(6,2,3)$ for the product ring and a census of 85 normal and 56 defective operators among 625 matrices.

Each script was run with `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`. All six processes returned zero. Direct comparisons gave byte-identical stdout across modes for each script, **0 B stderr** on every run and **PYCACHE=0** before and after. The two scripts have different summaries.

| Script | Stdout bytes per mode | SHA-256 of stdout |
|---|---:|---|
| `verify_motives_hodge_razor.py` | 326 | `9cfcabdadae1404fa2d2dc2922e354545f303a1b081c9d8cfe4a29dfd72f37b7` |
| `verify_motives_hodge_razor_independent.py` | 542 | `27925d414affbd913998f59fbf83cbbb692338a14bb89dcb3e0a0df3cea74da5` |

The final integrity test is `sha256sum -c SHA256SUMS.txt` on the frozen files, including this audit. The manifest cannot include its own digest. Acceptance covers the bounded paper result, finite witnesses, quoted text and reproducibility only.
