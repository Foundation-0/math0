# Why the finite conclusions stop where they do

The companion `CURVE389_FRONTIER_THEOREMS.md` gives the source excerpts and proofs. The section references below point there. This note records the decisions that prevent a finite calculation from silently acquiring a stronger interpretation.

## 1 · Read each question on its own terms

* Part I asks whether a **single** factorization realizes many equations. Its height theorem allows different approximants at different places and requires the **same** powers and a uniform saving.
* Part XVIII asks how much of a **given point** lies on each moving branch. A signed count of crossings discards both the mark and its normalization.
* Part XX counts **positive integer tuples of fixed height**. Over a field the equation has a free parametrization. The positivity test that selects the intended tuples is absent there.

## 2 · Stage A -> B

| Input | Operation | Observable | What is discarded |
|---|---|---|---|
| Shared slices | Compose through the same middle map | Rank after any matrix substitution | Relative positions of kernels when only ranks are retained |
| Integral matrix | Local diagonal reduction and real Gram decomposition | Depth counts and residual energy | Direction of each factor if only determinant or trace is retained |
| Positive form and skew generator | Project a marked vector onto velocity spaces | Branch energies and moments | Marked components if only the characteristic polynomial is retained |
| Polynomial graph | Evaluate the right side at each free tuple | Unique output over each ring | The selected orthant and height filtration in the abstract point count |

The common construction in Section 4 is the image of polynomial evaluation on a mark. Trace gives a scalar only after choosing an endomorphism. Neither a choice of mark nor an integral or metric normalization can be inferred from rank alone.

## 3 · Work backwards from a successful recovery

If rank tests solved the simultaneous problem, passing every matrix substitution would give a shared block factorization. Recover its last block $W$ and count the dimensions needed for all its distinct eigenspaces. This test fails before any question about arithmetic bundles arises.

If the zero trajectories recovered the point, fixing the determinant pencil and the point norm would fix the branch weights. Rotate the stationary axis in a fixed edge metric. Even when the weights are supplied, a rational commuting isometry may still move the point. This identifies the coefficient field as a separate variable.

If finite counts certified the divisor, identical observations would force identical pole orders. Hold the equations fixed modulo every selected prime and all positive points fixed up to an arbitrary height. Allow one additional family of solutions only later. The resulting zeta difference has residue one at $3/4$.

## 4 · T1-T4 false-bedrock sieve

T1 tests accidental numerical or sample restrictions. T2 changes representation and checks the measurement. T3 gives a proved bound or a matched counterexample. Stop the mathematical inference there. T4 names the further input a stronger conclusion would require. An entry in T4 need not be an open conjecture in the literature.

### A · Why can all the substitution tests pass?

**T1 · Parameters.** At $d=m=2$ and labels $1,-1$, every pair of two-by-two coefficient matrices was checked over the fields of two and three elements. The gap disappears in characteristic two. The labels have merged.

**T2 · Representation.** Replace separate slice factorizations by a common last block $W$. Replace the small coefficient grid by arbitrary rectangular coefficient matrices. Factoring their zero sum as $PQ=0$ gives a bound independent of matrix size.

**T3 · Structural stop.** Each distinct label needs an eigenspace of dimension at least $d-x$. These spaces add directly. Balanced diagonal labels attain $x=d-\lfloor d/t\rfloor$ while all matrix tests require only $\lceil d/2\rceil$. The one-slice ceiling and the coincident-label case are positive controls. See Section 1.2 and `verify_slices`.

**T4 · NO_FORCED_LINK.** A fixed cut supplies no extension of a Euclidean tensor price across placements and subquotients. The full arithmetic and the local comparison would require additional constructions.

### B · Why does the modulus alone overstate the price saving?

**T1 · Parameters.** At modulus $16$ a single rank drop appears to exceed height. The naive tensor power retains only four binary digits. A different truncation achieves $4k$ digits but loses only one rank out of $2^k$.

**T2 · Representation.** Track the whole residue norm, distinguish absolute from primitive relative depth and sort the pivot exponents and Gram products by words. Compare the two local approximants on the same power. Rank still depends on the selected cut.

**T3 · Structural stop.** The open interval at each place in (3) follows from the exponential tails and the near-uniform frequency vectors. At $k=10$ the positive control saves rank simultaneously at two and infinity. The $25$-square witness in Section 1.4 violates the dyadic estimate when shortness is removed, and the row-mask count rules out smaller dimensions. See `verify_height` and `verify_slices`.

**T4 · NO_FORCED_LINK.** These are sharp matrix statements. General tensor prices do not provide the required cut-rank savings from their spectral value alone.

### C · Why is zero signed flow compatible with positive height?

**T1 · Parameters.** The same grounded path and charge give total $49/36$ for two axes. The moving weights change from $13/72$ to $5/9$ per line. The slopes are unchanged.

**T2 · Representation.** Replace the unmarked determinant by the marked resolvent. In its residues the two conjugate contributions add. Signed slopes cancel. Independently vary skewness and definiteness, keeping the input vector fixed.

**T3 · Structural stop.** The two-dimensional failures give $5/8$ and zero against original value one. Known squared speeds need exactly the stated number of moments in the worst case. Rational Cayley symmetries obstruct line recovery, while the cubic construction achieves it in dimension three. See Sections 2.2-2.4 and `verify_flow`.

**T4 · NO_FORCED_LINK.** A graph metric gives no calibrated Kummer comparison or variation of infinitely many Euler factors. The manuscript itself flags the growth of its moving completion.

### D · Why do the quartic tests carry different traces?

**T1 · Parameters.** All nine primes, all $2\,393$ fiber parameters and all $127$ double-cover parameters are included. The singular parameters remain as controls. At $p=3$ one marked fiber first acquires points in extension degree four.

**T2 · Representation.** Separate the full graph, its root fibers and the auxiliary smooth completion. Check roots by direct enumeration and polynomial gcd. Check the double cover by extension arithmetic and cubic incidence. For integer heights compare a shell count with a difference of boxes.

**T3 · Structural stop.** Every graph has the counts in (6). The root involution gives the parity in (7). At the singular parameters the second cover trace is one and the smooth extrapolation gives $1-2p$. For any finite cutoff the delayed quartic graphs in Section 3.6 agree on all observed data yet differ by a pole at $3/4$. See `verify_graph`, `verify_fibers`, `verify_covers` and `verify_delayed_graph`.

**T4 · NO_FORCED_LINK.** Finite-Frobenius traces are different observations from the Hecke moments in the source. The special signed sums, uniform spectral estimates, meromorphic identity, infinite ordinate mean and prime limit in Section 3.2 remain separate requirements.

### E · Why does the common construction stop at linear algebra?

**T1 · Parameters.** Both path matrices have rank two and the same maximal-minor gcd. Their Gram determinants differ. An identity of size two loses its trace modulo two without losing rank.

**T2 · Representation.** Compare exterior powers, Gram entries and permutation traces on the same finite module. Distinguish lattice saturation from the ambient target and self-adjoint powers from orthogonal transport.

**T3 · Structural stop.** The increment of local loss gives the exact absolute congruence rank after subtraction from generic rank. Real positivity preserves Gram rank, but in the two path examples reduction at $13$ or $5$ respectively destroys it. The affine moment counterexamples in Section 3.5 show why independent rows and the third moment matter. See `verify_spine` and `verify_moments`.

**T4 · NO_FORCED_LINK.** A shared calculation does not specify a functor between the three arithmetic constructions. No finite observation here proves or refutes the manuscripts' global claims.
