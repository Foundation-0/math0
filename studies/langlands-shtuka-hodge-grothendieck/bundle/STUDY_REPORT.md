# Which measurements determine the object?

The strongest positive results require a specified observation map. A calibrated extension measures a whole Smith profile. A regular Albert triple admits a minimal continuous description of its cubic table. A second calibration by slopes gives an exact recovery threshold for symmetric filtration data.

## Results and limits

**Integral extensions.** For a square injection $T$ write $I_T(r)=\sum\min(r,e_i)$ for the truncated Smith length. The upper triangular lift with diagonal $T,p^r I$ and strict block $tI$ loses $I_T(r)-I_T(\min(r,v(t)))$ at depth $r$ relative to the direct sum. The connecting map followed by the finite linking pairing gives the corresponding central commutator. A unit reads the complete profile over all depths at fixed rank. Marking and the scalar lift matter. At three the two-step minimal types ((1, 1), (0, 2)) have identical triangular trace observations. In three steps the ratios (1/9, 2/9) have the same sector and give different coupled types ((0, 3, 3), (0, 2, 4)). These are local obstructions to recovery, with no global height formula.

The leg matrices in Section 2 and their two composites have types ((0, 1, 2), (0, 1, 2), (2, 2, 2), (0, 2, 4)) and the composite unit profiles are ((3, 6, 6, 6), (2, 4, 5, 6)). The binary divided-power map of degree three tensored with evaluation at order three has type (0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2) and profile (8, 10, 10, 10). These are different inputs to one theorem.

**Exceptional cubic.** For the compact real normal chart with $h=(a_1-a_2)(a_2-a_3)(a_1-a_3)stv\ne0$, the determinants $-512h^3,-8192h^3$ give (-4096, -65536) at $h=2$. Exactly 29 continuous scalar readings recover the complete 84 entries, or 19 with the normalized pair fixed. Every transverse determinant in the norm pencil has a real coefficient because its multiplier is Hermitian. This is the sufficiency step beyond recovery of a squared invariant. The dimension lower bound uses an open family with independent real determinant. The claim excludes the singular chart. Split torus weights cannot be transferred by a real isometry to the compact metric.

The 15 fixed compact tensor queries separate 240 forms, a different task. With a known frame the unit counts (16, 240) give (51, 723) rays. The coordinate hull has 196608 facets. Three binary half-unit probes detect enlargement. Four suffice and are necessary to identify the order. Among the 35 tests, 0 three-subsets and 140 four-subsets separate all eight orders. The real table on common triples and the mixed Cartan gcd 345600 cannot select the order. A real invariant of a single block misses coordinate membership even within an enlarged order.

**Periods.** A low short quaternion lattice can be unique and trace self-dual with trace determinant -1 per block. For nondegenerate compatible periods, positivity up to overall sign is equivalent to agreement of the quaternion block signs. The minimal failure with both turns has real dimension 8 and inertias ((8, 0), (4, 4)) for the positive and mixed examples. This finite model leaves adelic existence open. At (7, 30, 75) the averaged orbit counts (177705, 921510, 116235) give positive primitive eigenvalues (1620/18033911, 433350/45395707, 208360944/226978535). The raw repeated-vector determinant has zero diagonal. The margin 630 instead refutes realization of the specified spectrum by a global subset test on at least 45 vertices. It is not a negative primitive eigenvalue.

**Two flags.** For symmetric bidegree tables of square width $d$ with known margins, weights and position, include integer slopes $s\ge2$ in a finite set $S$. Even after tensoring the leg for each slope with a known nonempty Smith list, the full unit loss profiles have exactly the ambiguity ideal generated within symmetric polynomials by
$$
(1-x)(1-y)(1-xy)(y-x)^2\prod_{s\in S}(1-x^s y)(1-xy^s).
$$
The first ambiguous width is $4+\sum_{s\in S}(s+1)$, with a unique primitive difference up to sign. The minimum common rank there is half its coefficient one-norm. Starting from margins and position, adding weights, imposing symmetry and then adding slope two gives widths (2, 3, 4, 7) and ranks (3, 4, 8, 12). Pure fixed weight is a special case in which position determines the table.

## Testing the underlying assumption

Work backwards from the required answer. The hidden assumption is that a quantity determined in a simultaneous basis descends to the multiset left after that basis is discarded. The four tests distinguish a label, a representation choice, a conditional inference and a deciding proof or remaining boundary.

| Target | T1 label | T2 representation | T3 condition | T4 decision |
|---|---|---|---|---|
| Extension | Height | Integral splitting and apartment | Supply a scalar identification | Boundary reads lengths, unit ratio escapes the tip |
| Cone | Exceptional symmetry | Signed compact basis | Supply a lattice membership oracle | Four probes are optimal in this family |
| Positivity | Duality | Trace order and turns | All block signs agree | Mixed signs first occur on two blocks |
| Filtration | Relative position | Difference projection | Fix weight or stay below the width threshold | Polynomial kernel and explicit positive and negative parts |

## Novelty and prior art

The References in MANUSCRIPT.md give the sources for discrete tomography [1], integral octonions [2, 3], the Albert algebra [4, 5], equiangular lines and determinant methods [6-8], jets and local shtukas [9, 10]. Sections 2 to 5 state the examples and give the arguments used here. N0 includes elementary Smith and extension theory, the determinant calculation, the signed facet count, the averaging test and invariance of domain. N1_prov covers the calibrated extension comparison and corner example, the regular table minimum, the framed order probes and the simultaneous lattice and period example. These are proposals without a claim of worldwide priority.

**Theorem D, N0.** L. Hajdu and R. Tijdeman, *Algebraic aspects of discrete tomography*, J. reine angew. Math. 534 (2001), 119-128, Theorem 1 and Remark 1, establish the unrestricted rectangular-grid line-sum kernel and sharp width mechanism. The integer kernel consists of sums of shifts of $\prod_d(1-x^{a_d}y^{b_d})$ after clearing negative powers. It is nonzero exactly when the two grid sizes exceed $\sum_d |a_d|$ and $\sum_d |b_d|$, respectively. The directions are $(1,0),(0,1),(1,1),(1,-1),(s,1),(1,s)$ for the margins, position, weight, slopes and their transposes.

**Theorem D, N1_prov.** We propose only the symmetry argument forcing the extra $y-x$ and the exact increase of one in width, the minimum symmetric threshold rank $\|B_S\|_1/2$, and the equivalence between tensor-calibrated loss profiles and the indicated projections of relative-position and jet-filtration data.

## Verification and integrity

**Certificate fields.** Of 66 fields, 55 are independently computed mathematical results and 11 are specification inputs or proof-backed structural constants. The classification metadata is separate. The latter group consists of extension.evaluation, extension.link, chart.h, chart.keep, chart.linear, chart.quad, frames.asks, orders.tests, orders.facets, period.signs and average.parameters. Agreement on these fields checks consistency of the chosen examples and conventions. It supplies no independent proof of their selection or of the general formulas. The certificate and receipt name these fields and give both counts.

**Independent computations.** One implementation uses local pivoting, a polarised tensor, signed quarter turns, projector traces and polynomial products. The other uses determinantal divisors, quaternion doubling and adjoints, permutations with sign choices, orthogonal plane bases and elimination of projection equations. Both check the reading matrices, 512 basis identities, the opposite determinant example, seven order codes and four threshold tables. The two symmetric examples first differ after tensor calibration at depths (0, 2, 2, 0, 0, 5) for slopes one through three in succession, with zero indicating equality.

At the calibration pair the two implementations reconstruct 84 entries from 29 readings on one sample with complex part $\operatorname{diag}(1,0,0)$ and transverse matrix the identity. The first ten readings identify the known pair by the pencil argument. The sample decoder uses unit Gram and real phase. The separate Jacobian test in Section 3 uses a nonreal transverse determinant. Exact cubic interpolation on 29 coordinate directions and differentiation by the product rule on all 37 directions give rank 29 over $\mathbb Q$, rank 28 for every single deletion and rank 19 with the pair fixed. General continuous minimality uses invariance of domain.

For each of the three wall families, both implementations check a supporting inequality on all 51 coordinate rays. The pairs of incident linear rank and affine dimension in the trace-one section are ((26, 25), (26, 25), (26, 25)). The ambient dimensions are 27 and 26. Independent sign changes give the full count of 196608 by the proof in Section 4. Only representatives undergo incidence checks. The minimum separating subset size follows from the live three-subset and four-subset counts since a smaller separating set would extend to a separating triple.

**Mutation evidence.** The 108 mutants comprise 66 json_value_mutants, 26 prose_mutants and 16 math_code_mutants. The 42 fresh_write_refusal_probes are the prose and code cases combined, counted once. The first category tests certificate byte comparison. The second tests text integrity. Only the third changes mathematical code. The receipt records survivors, misattributed rejections and exception-only failures from observed outcomes. Any such outcome prevents publication.

**Integrity boundary.** The primary rendering inserts computed values into both texts. The second implementation checks the minimum and both subset counts in a separate sentence template. Embedded text digests catch uncoordinated prose edits only. A coordinated change to a manuscript, its template and its pinned digest can re-seal a changed claim. Tamper evidence against coordinated re-sealing relies on publishing the digest of SHA256SUMS.txt externally, for example in a pull request or release manifest outside this bundle. The proofs supply the general conclusions.

For reproduction use the release runner in isolated mode with bytecode disabled, the check option and two jobs. Check mode needs a writable system temporary directory and supports a read-only bundle. Write mode regenerates the certificate, receipt and manifest only after successful comparison and mutation tests. Both paths exercise ordinary, optimised and warning-strict execution.
