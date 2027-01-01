# Independent audit of the finite square

## What is actually shared

The common object is a framed square with its first-edge lattice map, calibrated lists of elementary divisors and an endomorphism pairing. The strongest check uses a single square over \(\mathbf F_5[t]\). For \(A=t^2,B=1,C=t^2+1\) the alternating derivative is \(W=2t\). At \(t\) the first edge has position \((-1,1)\).

Its comparison image has one layer, the radical deficit is one, the first slice of the three-slot tensor has rank two, and the two skew branches each contribute one unit of squared norm on the jump matrix. The endpoint is invertible over the local ring. The simple factors of \(C\) contribute only zero labels.

This checks a **common realization**. The axioms permit squares with no wave and no input polynomial triple. For example, taking the same singular first edge on both paths followed by identities satisfies both transport clauses and retains an endpoint pole.

Also, replacing \(A=t^2\) by \(t^2+1\) preserves the Wronskian and the entire square on a common enlarged set of places, while the radical deficit changes from one to zero. The multiplicity data come from the marked fibers. Recovering those data from the transport alone is **NO_FORCED_LINK**.

## Independent reconstruction

The standalone verifier uses its own arithmetic and reads no other files. The following checks distinguish universal polynomial identities from finite examples.

* **Transport.** The edge is applied to columns by computing the lower component first. For the H1 residual the degrees in \(x,r,a,b,z\) are at most one each and those in \(y,w\) at most two. Equality on the 288-point product grid therefore proves the polynomial identity over the rationals. Its coefficients are integral, so reduction is legitimate.

  For the dressing, clearing \(W^2(1+W)^4\) in the two gauge products gives degree at most seven in \(W\) and four in \(k\). Eight by five nodes on four edges test the intertwiner as well as both waves. At \(k=2\) the coefficient of \(1/W\) in the intermediate lower component is \(-1\), and the endpoint at \(W=0\) reduces from \((6,3)\) to \((1,3)\).

  This is a rational wave on a face. No global wave classification is inferred.

* **Filtration.** Interpolation in the nonzero parameter \(W\) recovers the Laurent coefficients of all edges and composites. After clearing poles, a Smith exponent \(h\) contributes \(\max(0,k-h)\) to the image dimension modulo \(t^k\). Successive differences recover both exponents.

  Independently, the span of the actual first-edge columns in \(t^{-b}P/t^bP\) gives the comparison image and each cropped length. At the larger cutoff the difference of the two intersection dimensions for \(Q,tQ\) verifies A1. Higher degree places are counted with their degrees. The local dimension tests use a monomial model with the same valuation.

  A unit entry and determinant \(W^2\) in the cleared first edge justify that substitution.

* **Integral tensor.** Both slices are constructed explicitly. Elimination on the first slice and on the three-slot flattening matches the number of nonzero simple summands. At \(W=3t^2\) the rank is two and \((H_2,H_4)=(8,32)\). All rank-size minors in the congruence tests are expanded as signed sums.

  At precision one over 2 the factor is four and both sides of the bound are 64. Merely reducing modulo 2 does not warrant precision two. Additional controls use a rank-one approximation modulo 25 and simultaneous reductions at 2 and 3. For the optional limit argument the same tensor power must work at all tested places.

  Each nonzero determinant term has at least \(m-s_v\) error columns. At infinity the squared norm of the rescaled mixed columns is at most \(5U^2\), so the expansion cost after division by \(km\) is at most \(\log(2\sqrt5)/k\). The stated two-site bound follows on the simultaneous subsequence.

* **Trace.** On the 16 unknown entries of a bilinear form on two-by-two matrices, the left and right adjoint systems separately have rank 12. Together they have rank 15, rising to 16 with the normalization. Signed row and column forms test each missing rule. The polynomial spectral masks, moment matrices and conjugate skew projections use exact rational arithmetic.

  Signed crossings cancel, whereas squared norms add. The skew generator has negative ordinary square trace. Complementary oblique projectors give squared contributions 1 and 2 on a unit vector. Neither operation replaces the orthogonal trace identity.

* **Conductor.** Polynomials are encoded by base-\(p\) integers. Products of smaller monics produce the factor table. The coefficient of \(t^{i+j-1}\) in the Wronskian receives \((i-j)A_iB_j\). Independent repeated division measures its local order. For \(m>0\) the order equals \(m-1\) exactly when \(p\nmid m\).

  The crop is essential at a wild or unmarked critical point. The two nonnegative remainders sum to \(\deg\operatorname{rad}(ABC)-1-\max\deg\). For integers the substitution \(abc/\operatorname{rad}(abc)\) encodes the divisibility, and the proposed absolute-value estimate is equivalent to the desired inequality. It supplies no independent proof.

  For \(1+8=9\) every nonzero substitute is divisible by 12 and cannot have absolute value at most 8.

The sweep takes all ordered nonzero input pairs of degrees at most 5, 3 and 2 over the fields of sizes 2, 3 and 5 respectively. Among 25,745 pairs, 6,837 have zero sum or a common factor, 14 are admissible constants and 78 are nonconstant with zero Wronskian. The other 18,816 give 1,146 sharp and 17,670 strict inequalities. These counts check the implementation.

The local divisibility proof and the degree drop prove the general inequality.

| Inputs over the field of size five | Moving positions by place degree | Rank | Squared height \(H_2\) | Finite, infinite slack |
|---|---|---:|---:|---|
| \(t^2,1\) | \((-1,1)\) | 2 | 2 | 0, 0 |
| \(t^3,1\) | \((-2,2)\) | 2 | 8 | 0, 0 |
| \((t^2+2)^2,1\) | three copies of \((-1,1)\) | 6 | 6 | 0, 0 |
| \(t^5,t+1\) | \((-5,5)\) | 2 | 50 | 1, 0 |
| \(t^2+1,1\) | \((-1,1)\) | 2 | 2 | 1, 0 |
| \(t^5+t,1\) | none | 0 | 0 | 0, 4 |

The verifier suppresses stationary pairs in its displayed matrices and prints one zero pair for the last row. The weighted calculation includes the stationary places. With \(t^5,1\) the reciprocal chart is undefined. With \(t^2,t\) a common factor destroys the inequality even though the Wronskian is nonzero.

In characteristic two the second H1 determinant vanishes for the chosen parameters. Completing the unchanged first leg by its inverse gives a flat square.

### Independent test of the marked quotient

For the actual first edge, the second component of \((-v,u-v/W)\) is integral precisely when \(W\mid v\), and then it ranges over all of \(R\). The first coordinate therefore identifies the comparison image with \(R/(W)\). Write \(G=ABC\), \(\rho=\operatorname{rad}G\) and \(H=G/\rho\). Local divisibility implies \(H\mid W\).

The map \(x\mapsto\rho x\bmod G\) descends through \(R/(W)\) and hits every nilpotent class, since a class is nilpotent precisely when all prime factors of \(G\) divide a representative. Its kernel consists of the multiples of \(H\) modulo \(W\), a copy of \(R/(W/H)\) by cancellation. This is an exact sequence of modules.

The marked algebra selects the quotient without prescribing the local lengths.

The test uses the matrix of multiplication by \(t\) on coefficient columns to compute the maps in the sequence. The test checks descent modulo \(W\), the two zero composites, injectivity on the left and equality of dimensions at both images. For the last test the columns \(t^{jp^k}\bmod G\) compute the kernel dimension of iterated Frobenius directly from \(G\).

The choice \(p^k\ge\deg G\) kills the nilradical. One iteration can miss layers. For \(A=-t^6,B=1\) over \(\mathbf F_5\), the first kernel has dimension four and the second has dimension five. The factor \(t^6\) requires divisibility by \(t^2\) for a fifth power to vanish, but only by \(t\) for a twenty-fifth power.

This example shares \(W=-t^5\) with the wild row, whose defect is four. The verifier also tests a missing layer or more in characteristics two and three.

As a separate check, all 120 ordered pairs of nonzero polynomials through degree two over \(\mathbf F_5\) with \(W=2t\) give the same square on the union of their seven places. The pairs with \((\delta_{\rm fin},\delta_\infty)=(0,0),(0,2),(1,0),(1,2)\) number \(24,36,36,24\) respectively. The nilradical has dimension one in 60 cases and zero in 60.

Neither slack term is determined by the unmarked square.

## Independence

Each row uses one degree-one place and rank one. Paths are listed in traversal order. The three truth values refer to A1, A2, A3 respectively. Write \(B_0\) for the ordinary matrix-unit pairing.

| Drop | Paths | Label and form | Truth values | Witness |
|---|---|---|---|---|
| A1 | \((1,1),(1,1)\) | \(1/2,B_0\) | false, true, true | The rank is one and the energy is \(1/4\). |
| A2 | \((\pi,1),(1,1)\) | \(1,B_0\) | true, false, true | The actual degree is one and the paths disagree. |
| A3 | \((1,1),(1,1)\) | \(0,-B_0\) | true, true, false | The unit test has energy \(-1\). |

The first drop specifically tests integrality. Integer thresholds alone cannot distinguish the proposed half from zero. For a moving balanced pair, regrading \((-1,1)\) by halves gives energy \(1/2\), and negating the pairing with the true labels gives \(-2\). A flat path \((\pi,\pi^{-1})\) against the identity violates edgewise balance.

Setting the last H1 potential to zero breaks flatness with all determinants intact. Multiplying the first row by a uniformizer changes the pole pair to \((-1,2)\) at depth one. Thus independence holds for this signature. No minimal number of axioms across all equivalent presentations has been proved.

## Source audit

The earlier citation audit counted 40 raw TeX files in an external family. It resolved each source-table row, selected the stated one-based line and tested the quoted text as a contiguous substring with no whitespace or macro normalization. **56 of 56** matched across **20 files**.

The additional prose reference to `XII/paper.tex:348-352` correctly credits the two maps with joint ranks one and two. The audit also checked the interpretations in context, including the guide bibliography and the longer localization and trace passages in Part XXIX. The external files are optional context and are not included here. Neither standalone verifier reads them.

This is a citation audit. It gives no independent proof of the manuscripts' global claims.

| Text checked | What survives in the finite square | Boundary |
|---|---|---|
| Guide, I, II, VII.A | A residue-line step, two-site rank, primitive height normalization and a squared-norm expression | Constructing coordinates by double commutants, taking stack quotients, positivity of an atomic measure and antiunitary symmetry need extra inputs. The guide leaves a local comparison open. |
| XII, XIV, XXIX | A finite band length and the homotopy fiber of a map of degree-zero modules | The comparison is imported from separate preprints. Two equal rank-one readings need not have joint rank two. Local ranks cannot supply the continuous global cochains, completions or protected degree-three trace. |
| XV, XVIII | Orthogonal projections and imaginary conjugate slopes | A volume ratio, a canonical height and strict positivity on every arithmetic branch require additional constructions. |
| VI, IX, XXI through XXVIII including XXVI.A | No categorical or automorphic conclusion | Multiplicities, extension groups, local parameters, Hecke actions and global transfer remain outside the predicates. Part XXIV explicitly leaves its two assertions unsettled. |

The external jet definition uses characteristic zero, with position equal to target weight minus source weight. Mixed differences on the split flags give \((1,1),(-1,1),(-2,0)\) for the three successive cuts. For \(1<t<2\), the ratio between consecutive cuts exceeds \(t\), so \([\mu/t,\mu)\) contains at most one cut.

The left-constant convention includes precisely \(a<\mu\le ta\) in the changed region. This proves the interval condition for all such dilations. The middle leg matches the Smith type. The other legs need not be balanced.

The audit also checked the simultaneous basis criterion, the separate `ShtukaOf` definition, the comparison notes and the transcript's definition of Gestalten. The Frobenius bounds, generic scale equivalence, uniqueness and Stefanich-ring data are **NO_FORCED_LINK**.

## T1-T4 and reproduction

The earlier audit checked the sixteen rows against the four headings in its review notes. T1 is an assertion to challenge. T2 specifies the representation. T3 must supply the actual hypotheses. T4 retains the proved fact and the open boundary.

The decisive checks are explicit integrality in A1, separation of flatness from balance, actual congruence precision, orthogonality, rank-two reflection and the nonzero Wronskian. The same-edge counterexamples above also test the reverse dependencies.

The two standalone scripts share no project imports, helpers or generated inputs. The primary uses rational functions over a finite field and quotients by powers of actual irreducibles. The independent checks use monic product tables, integer polynomial interpolation, truncated column spans and fraction-free rank.

The marked quotient tests use companion matrices independently of the primary polynomial division routine. A separate cross-check of the primary enumeration gives the same counts. Among 625 integer matrices the ranks 0, 1, 2 occur 1, 128, 496 times. The separable coprime monic ordered pairs through degree two number 24, 120, 780 for the three fields.

Each script ran once with each of `-I -B`, `-I -O -B` and `-I -B -W error`. Every process exited zero. Byte comparison was within each script across the three invocations. The shared numerical rows agree across scripts. Static inspection found no bare assertions, floating-point literals or nonstandard imports. The workspace check returned `PYCACHE=0`.

| Script | Stdout bytes per mode | Stderr bytes per mode | SHA-256 of stdout |
|---|---:|---:|---|
| `verify_integral_spectral_gestalten.py` | 537 | 0 | `041593fd9c3b1b6691d24e724720ca2501dcd30b4203ecf6af7e351916bcf4f1` |
| `verify_integral_spectral_gestalten_independent.py` | 605 | 0 | `3136f392a895b4771fec70930f06bcbf948806491cee231c77286bd12876c615` |

The release check is `sha256sum -c SHA256SUMS.txt` on the two verifiers, synthesis, sieve, audit, receipt and README. The manifest excludes itself and external references. The audit verdict concerns only the stated finite results and the explicitly qualified source comparisons.
