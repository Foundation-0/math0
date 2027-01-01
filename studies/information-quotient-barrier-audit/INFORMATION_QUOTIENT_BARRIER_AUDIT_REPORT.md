# When a restricted search looks like a mathematical limit

*Research audit · 29 December 2026 · frozen local evidence and independent finite tests*

## Decision

**The recurring assumption is that the information retained by a method suffices to decide the target.** Sometimes the information is a pair distribution, sometimes a symmetry class, a projected detector or a resource count. The decisive question is whether a theorem actually transfers the answer back. In particular, two different mistakes recur. Searching a larger class can help construct an object. Proving a stronger upper bound often requires a *smaller* relaxation. A rule to discard structure indiscriminately would prescribe the wrong direction in the second case.

Five results of the present replay are immediately actionable.

* **The same ten nonnegative measures improve the unrestricted Landau bracket to $34.48812211044\le W_*<34.488145977$.** The parallel positivity study reaches the same endpoint. The improvement is in how their intervals are assigned. One of the ten lines is redundant. Increasing the lower endpoint by another $10^{-11}$ fails for this envelope at an explicit rational argument.
* **Adding both poles fails at strength 51** if every remaining squared height has multiplicity at least 16 and $N<1326$. This covers singular configurations. A pole-pair construction below that threshold must have a smaller nonpolar multiplicity. At strength five the icosahedron does escape the corresponding equal-height restriction.
* **The supplied 42-vertex coloring is unextendible by one vertex with the old edges frozen.** For the supplied 304-edge graph on 56 vertices, even one new edge forces the loss of at least six old edges. A 305-edge neighbor therefore needs at least seven additions, or at least 13 changed edges in total.
* **The simultaneous capacity and distance targets are achievable.** In the separate-axis cyclic product family with check weight at most six, at least 672 data qubits are necessary. The parallel syndrome study supplies a matching construction.
* **A flag changes the exact one-cycle distance from one to two in a four-data-qubit control.** Its extra checks consume resources. No full-scale hardware dominance follows.

These are statements about the archived inputs or the specified mathematical classes. I make no priority claim. The useful experiments are the ones where both the old exclusion and the new witness can be put on the same page and tested on the same target.

## Evidence map

The [catalogue](catalogue.csv) pairs each source with its intervention or test, mathematical classes and the starting line of its reviewed notes. The [line concordance](locations.csv) preserves source and section starts and the full set of retrieval labels. The [reviewed crosswalk](crosswalk.csv) gives a decision for each explicit label line. The seven appendices are part of this report.

| Appendix | Entries | Principal coverage |
|---|---:|---|
| [Foundations](origins.md) | 15 | Fixed denominators, dilation, rigidity, extensions, comparison logic |
| [Bridges](bridges.md) | 13 | Framing, polarization, geometry, tensor prices, signed computation |
| [Representations and computation](early.md) | 17 | Observer, transport, bilinear products, codes, implementation checks |
| [Integrality and limits](middle.md) | 15 | Residues, generic comparison, charged interiors, packing, training |
| [Extremal problems](late.md) | 17 | Fourteen families of discrete and analytic tests plus later follow-ups |
| [Supplementary reports](additions.md) | 2 | A retained summary and residue duals |
| [Parallel syntheses](concurrent.md) | 8 | Updated proofs, additional comparisons and independent checks |

The snapshot contains **87 entries, 27,311 physical lines**. It includes the 48 available numbered local studies from the convergence study through the later weighing study, counting the computation blueprint and the proof-maintenance receipt. There is a gap in the numbering. It also includes 28 predecessor reports identified by the convergence inventory, three nonempty research or summary returns and eight concurrent synthesis snapshots. The inventory also records **34 empty returns** and one scope response without a mathematical result. The requested open-conjecture and complexity returns were empty. The requested scaled-counting return contains no calculation. The separate function-field report and its counting supplement give the Boolean argument. No result is inferred from an empty file, a brief, an ongoing job or a publication receipt.

The independent indexing pass tests every physical line. There are 219 occurrences of the substring “obstruction” and seven of “falsified”, counted case-insensitively. The pass returned **198 lines containing “obstruction”, seven containing “falsified”, 1,509 ceiling candidates, 1,152 limit candidates and 2,036 change candidates**, 3,713 distinct lines in total. Tags overlap. A heading, a reference, a runtime wall and a theorem have different evidential force. The literal labels are exhaustively located, including repeated mentions. The wider lexical screen deliberately overincludes. The appendices resolve scope, group repeated rows under the proof they share and include unlabelled ceilings. They are a reviewed synthesis, without a claim that a finite vocabulary recovers every implicit human assumption. Each comparison is local to its stated field, parameters, benchmark, date and verification status. A successful construction elsewhere is an analogy unless the target and the old class match.

The private locator lists relative paths and source hashes. The private extract preserves verbatim candidate lines for review. Neither is public copy. The public concordance joins to each appendix by study title. The exact replay is self-contained. The index rebuilds from the compressed private snapshot, including the states of any reports still being edited at collection. The primary series closes with the paired weighing study. Later work in progress is outside the census.

## From an observed failure to a testable assumption

Write $X$ for actual objects, $P$ for success, $A\subseteq X$ for an ansatz, $q:X\to Y$ for a measurement, and $R\supseteq q(X)$ for a relaxation. Fix cost, field, scale and probability law before comparing statements.

**Stage A.** Record the full sentence, with its quantifiers. A checked failure on a list $L$ means $L\cap P=\varnothing$. A proof on $A$ is stronger only when coverage of $A$ is justified. An infeasible relaxation at a forbidden size excludes actual objects there, provided the mapping into it is proved. A feasible point of $R$ obstructs that proof method. It need not lift. A failed transfer is witnessed by true premises and a false conclusion. A finite performance miss is a statement about specified trials.

**Stage B.** Change one premise. For a construction require $A\ne\varnothing$, $A\subseteq B$, $A\cap P=\varnothing$, and exhibit $b\in B\cap P$. For an exclusion require $q(X)\subseteq R'\subsetneq R$ with an explicit discarded point and a proof of validity for all true objects. On a quotient, a deterministic decoder exists on the image precisely when the desired value is constant on every fiber. Necessity follows by substitution. For sufficiency assign the common value on each fiber. Two colliding inputs with different answers disprove decoder existence. A strict class inclusion alone need not change an optimum.

| Class used in the index | Exact assumption to expose | Minimal experiment and stop condition |
|---|---|---|
| Symmetry | $P(X)\ne\varnothing$ implies success in the fixed locus of a group, or on free orbits only | Release one stabilizer or one equality. Check the full equations. Averaging proves the implication only with appropriate invariant convex feasibility and objective. |
| Arithmetic | Real or fractional feasibility lifts to the integral image | Impose one residue or consecutive-integer inequality. An integral excluded true object invalidates the cut. |
| Quotient | $T=f\circ q$ for the named observable | Find equal images and unequal targets. Restore one separating coordinate and retest all collisions. |
| Order | A word evaluation factors through its abelianization, or a lift is determined by its quotient | Swap adjacent generators on reachable states. A single unequal terminal state defeats the factorization. |
| Locality | Truncating depth, degree, neighborhood or moment order is complete | Add a single incidence, triple, degree or coupled constraint. A surviving witness limits only the enlarged method. |
| Quantifiers | A pointwise choice is uniform, or an ultrafilter statement gives an eventual bound on every index | Exchange the quantifiers explicitly. Put a defect on the discarded half of a partition. A uniform transfer needs an additional estimate. |
| Objective | Improving $f$ implies improving $g$ on the same feasible class | Seek $f(x)<f(y)$ and $g(x)\ge g(y)$, including equalities. For a vector objective require coordinatewise comparison. |
| Uniformity | Counting a missing object computes it within the stated time, or an oracle argument survives the stated model change | Supply the selector with bit complexity and state each oracle or density hypothesis. A count alone fails this test. |
| Transfer | A formally or empirically verified implication has all the premises of its proposed application | Match types, field, error law, boundary data, initialization and horizon. Stop at the first missing premise. |

These classes can overlap. Some ceilings are genuine consequences of the target itself. For simple undirected diameter-two Moore equality the trace equation forces $(4d-3)(a-b)^2=d^2(d-2)^2$. At $d=12$ it asks for a square equal to 320. For $d\ge2$ the surviving degrees are 2, 3, 7 and 57. Changing the group cannot repair the trace. Existence at 57 does not follow. The cyclotomic determinant obstruction below is another such case.

### Paired evidence and negative controls

| Fixed premise | What happened after the change | Strength of the inference |
|---|---|---|
| A real spectrum captures section counts | At integer $B$, $(B-b)(B-b-1)\ge0$. At $b+1/2$ it equals $-1/4$. Codimension-two moments plus incidence bounds bring the three dimension-ten ceilings from 558,731, 17,110,259, 246,503,728 down to 558,370, 17,108,359, 246,497,039. | Exact cut. The final numbers use further inequalities. Scalar witnesses remain at the new ceilings. |
| Simultaneous seven-cycle and slot symmetry costs nothing | The invariant summand minima for the Fano cross product are 21 rational and 29 ternary. Different multisets achieve 20 and 21 respectively. | Same tensor and matched fields. See [the two tensor studies](bridges.md). |
| Every generator must be even | All eight even words of length 23 fail at odd weights at least 169. Requiring cancellation of their skew products admits 171, 173, 175, 179. | Same order and Gram objective. The first four earlier gains at 95, 127, 143, 159 were themselves symmetric. |
| Projected faults capture actual readouts | Keeping noisy readout bits raises both minima of the weight-five schedule from 10 to 12. | Same circuit. Replacing the entire weight-six code changes dimension, length and checks as well. |
| Dense factors are forced at fixed length | Eighteen inverse-transpose shears save 9,207 nonzeros at length 702. A 259-nonzero scheme needs 116 additions where a denser alternative needs 107. | A representation gain and a counterexample to the cost proxy. |
| One projected lower-bound test is complete | Single Koszul ceilings 6 and 16 are crossed by joint conditions giving border ranks at least 7 and 17. | Stronger obstruction with the same target. Ordinary and border rank remain different. |
| Bounded curvature settles the continuation | In the running-clock charged branch no finite-time inner horizon forms. Its surface gravity is undefined. Optical singularity and the rotating trace test survive. | Branch-specific. Linear axial continuation is much weaker than a nonlinear nonspherical solution. |
| Global cosine supplies late arrivals with enough exposure | Remaining time $H$ gives cubic exposure near the cosine tail. A newborn reset gives $2\eta_*H/\pi$. Realized exposure rose 4.13-fold, gap closure was 1.70%, and both four-head schedules were perfect at length 32. | Exposure changed. The performance gate failed. Inherited rates also changed. |
| A scheduled deletion or group action exhausts all graphs | Independent inversion matchings give a 14,204-vertex girth-seven graph. Distances from two vertices have different distributions. | A successful unrestricted construction. The two-cross and regular-cover exclusions keep their old domains. |

All seven explicit falsification lines have a disposition. The log-determinant study rejects the literal normalization, rank-two diagonal claim and metric separation. The digit example ranges from zero to full energy. A framed three-step apex loses its unit in the fixed-set invariant. Generic sparse triples tie the predicted special geometry. Signed tensor support can cancel, and separate factor summaries forget the pairing. Finally a calibrated dense receiver ties the observer. The two tensor statements occupy separate lines. The source notes specify the controls, including where a replacement observable still has collisions.

## Ten assumption inversions

Each entry gives the contested restriction, the single change, the executed finite result and a first decision gate. The thresholds are research targets. They are not declarations of current world records.

### 1. Bilayer quantum memory

**Assumption and change.** One syndrome bit per supplied check must suffice to distinguish a dangerous propagated hook. Retain the checks and add a flag that records propagation across an interior interval. Changing weight, length and code simultaneously would obscure this experiment.

**Baseline.** In the common clean-start, noisy single-cycle experiment with ideal closure, Gross has $(n,k,d_{\rm data},d_{\rm circ},D,V,E)=(144,12,12,10,7,288,864)$. Here $D$ counts entangling layers, $V$ counts data and ancillas and $E$ counts entangling gates. Thickness is two. The 144-data alternative at depth six encodes 18 with distance eight. The 132-data weight-five alternative at depth five encodes two with distance twelve. The three exclusions concern **one scheduling obstruction** at 113 and **two boundary-hook obstructions** at 144 and 132. The latter leave best distances in $[8,9]$ and $[12,13]$ at their minimum depths. They assume one ancilla per specified check and one gate per incidence. The 113 result excludes six ticks by resolution. The two other proofs use 560 and 1,144 supports per sector respectively.

**Executed test.** Take $XXXX$ and $ZZZZ$ on four data qubits. Extract X then Z in site order, using an X-check control and a Z-check target. For each check put the two interactions with its private flag just after data sites one and three. For X the flag is a zero-state target, for Z a plus-state control. Measure each ancilla in its preparation basis. The two interactions cancel ideally. The verifier checks all 256 input Pauli actions, then every nonidentity Pauli after every gate or idle, including the two boundary ticks. At preparation and measurement it keeps the full Pauli list, including harmless equivalents. It requires quiet readouts, even final X and Z parity and a nontrivial data class modulo the two all-ones stabilizers.

Without flags, four of 252 elementary events fail. With flags, none of 444 fails and a two-location logical exists. This is an exact $1\to2$ separation. The serial implementation grows from eight to twelve gates. A private pair on a weight-five ancilla already costs seven incident slots, so this exact gadget cannot keep a six-slot ceiling there.

**A sharp family minimum.** The parallel syndrome study, lines 179–222, supplies an important correction. The capacity and distance thresholds alone are attainable. For independent binary cyclic axes of lengths $m,n$, let $A,B$ be the square circulant checks and $r,s$ their kernel dimensions. The data count is $2mn$, the encoded dimension is $2rs$ and the smaller classical distance is the direct circuit distance for a valid order. This last identity needs the separated axes.

To see why, set $P=A^T\otimes I$, $Q=I\otimes B^T$. Closed X errors satisfy $Ql+Pr=0$ where here $l,r$ denote the two halves of the error. Contract the first half along the first factor by each vector of $\ker A$ and the second half along the second by $\ker B$. These contractions kill $(Pa,Qa)$ and return words of the opposite transpose kernels. If all vanish, $l=Pa$ and $r\in\mathrm{im}\,Q$. Subtract $(Pa,Qa)$. The remaining half lies in $\ker P\cap\mathrm{im}\,Q=Q(\ker P)$ and is removable. A single propagating hook stays within one column in the first half and one row in the second. Thus each contracted word changes in at most one coordinate per location. The transposed argument gives Z. Transposition of a circulant is reversal up to relabelling. A minimum factor word placed on a coordinate seen by a nonzero contracting vector attains the distance by final data faults. The two check redundancies are both $rs$ by intersection of the tensor kernels.

Now impose $k\ge12$, distance at least 12 and **total row weight at most six**. Sort $1\le r\le s$. A binary linear dimension-$j$ code of distance at least 12 has length at least $G_j=\sum_{i=0}^{j-1}\lceil12/2^i\rceil$. For a short proof, puncture off a minimum word's support of size $d$. The kernel has dimension one by minimality. Compare a representative and its sum with that word. Their total weight is $d$ plus twice the surviving weight and is at least $2d$ for any nonzero image. Induct on the surviving code. If $r\ge2$, then $s\ge3$, so $2mn\ge2G_2G_3=756$. If $r=1$, then $s\ge6$, $m\ge12$, $n\ge25$. A nontrivial factor cannot have row weight zero or one. The second therefore has weight at most four.

For $2mn<672$ it remains to exclude $n=25,26,27$. Translate one occupied position to zero, which only permutes rows. Enumerate every remaining support of weights two, three or four. Binary elimination computes nullity. One nonzero kernel vector of weight below 12 suffices for rejection. Otherwise enumerate the kernel basis combinations. These counts include equivalent translations.

| Length | Supports by weight 2, 3, 4 | Nullity at least six | Also distance at least twelve |
|---|---|---|---:|
| 25 | 24, 276, 2,024 | 0, 0, 0 | 0 |
| 26 | 25, 300, 2,300 | 1, 0, 12 | 0 |
| 27 | 26, 325, 2,600 | 2, 10, 48 | 0 |

This rules out all 7,900 supports below the threshold. At lengths 12 and 28 use supports $(0,1)$ and $(0,1,2,11)$. The replay gives classical dimensions 1 and 6 and distances 12 and 12. For check weight $w$ put the two first-axis interactions at ticks $1,w$ and the others at $2,\ldots,w-1$. Reverse each paired term's time in the opposite check. The times at every site are disjoint and each overlap has identical order on both shared sites because $a<w+1-b$ iff $b<w+1-a$. Partition each plane into one first-axis matching and two second-axis matchings. The latter form even cycles and the former connects each to a distinct copy as a planar prism. The edge count excludes one plane. This proves **672 is exact in this class**. The corresponding 1,344 total wires and 4,032 gates fail the space and gate comparison. The second check at lengths 13 and 63 with $(0,1),(0,1,8)$ gives dimensions 1 and 8 and distances 13 and 26. It supports the 1,638-data weight-five example. These arguments use the source product mechanism, without an independent replay of the large physical event files.

**First gate.** For $k\ge12$ and circuit distance at least 12 first reject any candidate with a data logical of weight below 12, since final data faults realize it. Reject a proposed strict depth improvement if the maximum incident degree exceeds six. Then require two explicit planar rotations, valid check transfer, and no zero-detector nontrivial logical through eleven faults in either sector. Compare $n,V,E$, row weight, depth and both matched failure rates separately. Equal $k=12$ or equal thickness is a tie. Literal strict improvement on *every* axis including thickness would require one layer and thus $E\le2V-4$ for a simple bipartite graph with $V\ge3$. Every tabulated graph fails that test. A resource Pareto claim must state which coordinates may tie. No one-cycle certificate is a repeated-cycle reliability estimate.

### 2. Sub-triangular equal-weight designs on the two-sphere

**Assumption and change.** Full-rank invariant equations on $g$ free orbits need $2g\ge e+c$ for $e$ independent rows and $c$ forced rotation directions. The reported screen covers strengths 49–180 and specified families. The parallel positivity study extends the regular free-orbit result to every $t\ge30$ in its group families. Singular zeros evade dimension counting alone. The large axial groups encounter an independent height obstruction. Change one feature and allow the two poles to form an exceptional orbit.

**Executed escape.** At strength five a full orbit under order-five rotation and inversion costs ten and has one squared height $u$. It cannot simultaneously have $u=1/3$ and $u^2=1/5$. Two such orbits exceed 14. A pole pair and a ten-point orbit work, with masses $1/6,5/6$ at $u=1,1/5$. Independently the verifier takes the cyclic shifts of $(0,\pm1,\pm\phi)$ with $\phi^2=\phi+1$, squared radius $2+\phi$. It checks all 56 monomials through degree five in that field. Odd moments vanish and even moments are $\prod_i(e_i-1)!!/(1+\sum_i e_i)!!$ after normalization. Orienting a vertex as pole gives the indicated orbit pattern. This is a known small design, outside the screened high-strength range.

**Executed stronger obstruction.** At $t=51$ write $u=z^2$, $\mu(u^j)=1/(2j+1)$ through $j=25$. Any equal-weight design has $N\ge676$. Indeed restrictions to the sphere of degree at most 25 have dimension $\sum_{i=0}^{25}(2i+1)=676$ by harmonic decomposition. Evaluation is injective since the square of a nonzero restriction has positive integral and degree at most 50. After removing both poles, the residual positive rule has functional
$$
L_N(p)=\mu(p)-2p(1)/N.
$$
For each of the 26 intervals $[l,h]=[676+25i,700+25i]$, $0\le i<26$, the replay produces a rational $a\in(0,1)$ and two polynomials of degree at most 12 satisfying
$$
L_l((u-a)g^2)>0,\qquad f(a+v)\text{ has strictly positive coefficients},\qquad
16f(a)^2>hL_h(f^2).
$$
The first expression is nondecreasing with $N$, so some remaining height is above $a$. At that height $f^2>f(a)^2$. Its multiplicity cannot be 16 or more because $NL_N(f^2)\le hL_h(f^2)$. All degrees are within budget. This proves the exclusion even without freeness, group invariance or a Jacobian hypothesis. In particular both poles plus only full $2m$-point axial orbits with $m\ge8$ cannot beat 1,326.

For reproducibility put $Q_j(u)=P_{2j}(\sqrt u)$ for the Legendre polynomials and $K_b=\sum_{j=0}^{12}(4j+1)Q_j(b)Q_j(u)$. Set $p=Q_{13}+2K_1/(l-650)$ and $g=(p(u)-p(a))/(u-a)$. Take
$$
f=K_a+\max\{2K_a(1)/(h-650),-Q_{12}(a)+10^{-5}\}K_1 .
$$
The receipt lists $10^5(1-a)$ for every interval. The search for $a$ is expendable. Only the three displayed inequalities enter the proof. The original equal-weight kernel gives 95 equal samples at strength 51. Subtracting the poles changes that measure, which is why reuse of the old equal-weight test alone would be invalid.

**First gate.** For a pole-pair design in this range require a nonpolar height of multiplicity at most 15 above the certified $a$. For other exceptional patterns subtract their actual masses and rerun the same degree test. Reject any negative moment square, forbidden orbit count or collision. A survivor must satisfy the nonzonal rows too. Certify a singular zero by exact elimination or a justified reduction of dependent equations.

### 3. Ordinary multiplication rank

**Assumption and change.** A search restricted to invertible basis changes of a fixed list can optimize its support while preserving its number of nonzero simple tensors. Permit signed recombination followed by actual deletion. Keep the bilinear inputs independent and the order of their product fixed.

**Executed test.** In a coordinate-by-coordinate scheme each nonzero simple term covers one coefficient. The $2\times2$ product has eight required triples $(ij,jk,ik)$. At least eight singleton terms are necessary and the direct formula attains eight. Seven signed terms pass all $4^3=64$ ordered coefficient tests. The verifier also rejects deletion of each term and every unit increment to every factor entry. The unrestricted witness uses mixed supports. This defeats the coordinate restriction at order two. At fixed length 702, simultaneous shears on contracted matrix axes and inverse transposes on their partners preserve the tensor and the number of products.

**First gate.** For $n=3,4,5$ demand respectively at most 22, 46, 92 nonzero products. For each column of the proposed decomposition, clear its denominators, retain the resulting scale and check all $n^6$ ordered coefficients over the stated field. Kill a fixed support if its equations have a certified inconsistency. A modular failure excludes rational lifts only with a justified integral normalization at that prime. In the frozen comparison, the order-four 47 belongs to characteristic two, the rational upper endpoint is 48. A rational 47 would be progress against that baseline and still miss the requested strict target. Support, straight-line additions, border degenerations and commuting-input formulas have separate scorecards.

### 4. Landau and Vinogradov–Korobov objectives

**Assumption and change.** The interval assigned to a dual witness during discovery is treated as its only useful domain. Drop that assignment. Each smoothed measure gives a global affine inequality. Use their pointwise maximum at the same degree caps and with the same data.

Write $a=a_0>0$, $r=a_1/a$, $s=\sum_{k\ge1}a_k/a$ and $D(r)=1+r-2\sqrt r$. Coefficients and polynomial are nonnegative, $1<r\le2$, $W=s/D(r)$. For a fixed degree $d$ the separate sharp ratio bound is $r\le2\cos(\pi/(d+2))$. To see it, take angles $(2j+1)\pi/(d+2)$, $0\le j<d+2$, with weights $(1-\cos\theta_j/\cos(\pi/(d+2)))/(d+2)$. Geometric sums give moment one equal to $-1/(2\cos(\pi/(d+2)))$ and zero from two through $d$. The sine-vector square attains equality. This fixes the optimum for $a_1/(aD)$, whose all-degree infimum is $6+4\sqrt2$. It does not fix $s$.

**Executed improvement.** If a positive measure has cosine moments $M_k\le1$ for $k\ge2$, integration gives $s\ge(1-M_1)r-M_0$. For each archived atom list $(x_i,w_i)$ use weights $w_i/c$ with the stored cap $c$, at cosines $x_i/2^{50}$. Reflect symmetrically and convolve with the nonnegative density
$$
\left|\sum_{j=0}^d q_j e^{ij\theta}\right|^2/h_0,
\quad q_j=((j+1)(d+1-j))^2,\qquad h_k=\sum_{j=0}^{d-k}q_jq_{j+k}
$$
relative to normalized circle measure. It multiplies moments by $h_k/h_0$, **including the first**, and kills all frequencies above $d$. The replay verifies every cap up to each support degree, at most 540. For the integer Chebyshev recurrence at scale $2^{160}$ each floor contributes less than one unit. Its propagation after $j$ steps is bounded by $|U_j(x)|\le j+1$ by the geometric sum of unit complex powers. The total error through $k$ is below $k^2$ units. The first moment is exact.

Numbering lines from zero in stored order, including the zero measure, the active sequence is $0,1,2,4,5,6,7,8,9$. Between adjacent lines $s_i r-b_i$ and $s_j r-b_j$ switch at $(b_j-b_i)/(s_j-s_i)$. The replay verifies ascending crossings, dominance over **all** lines at both endpoints, and the old ten intervals independently. On any such piece, affine minus $L D(r)$ is concave. Endpoint signs suffice. For a value $N$ compare $N\ge L D(r)$ by checking $H=L(1+r)-N\le0$ or $H^2\le4L^2r$. No root rounding is used.

The limiting crossing is between lines six and seven, at
$$
r_0=\frac{57365117111196962411535504420551171898022002863909109760}
{33012140122416190683520760455728880072567656104829629871}.
$$
Every line fails at $r_0$ for $L=34.48812211045$. For $L=34.48812211044$ all active pieces pass. The degree-156 pair of modulus squares gives nonnegative coefficients by integer autocorrelation and $34.488145976\le W<34.488145977$. The distance from the lower endpoint to the strict upper endpoint is **0.00002386656**. This bounds the infimum over all degrees. The failing digit limits only this particular envelope.

**Independent asymptotic test.** The separate degree-60 squares give the positive root of $\sin^3 x-r(\sin x-x\cos x)=0$ in $(1132686566782373,1132686566782374)10^{-15}$. The derivative has sign determined by $3\sin(2x)/(2x)-r$ on the open first quadrant. It changes sign once, giving uniqueness. The replay bounds sine and cosine by consecutive alternating sums and cubes the comparison for $R^3=(267/80)^2s^2(1+s)/\cos^6x$. It yields $48.158307610<R<48.158307611$. This is coefficient substitution in the [asymptotic argument, Sections 7–8](https://arxiv.org/pdf/2212.06867#page=19). No effective onset or all-height improvement is certified.

**First gate.** To raise the displayed lower endpoint by one more last-place unit, require a new globally valid line meeting $L D(r_0)$, then recheck the whole envelope. For the upper side require an admissible square witness below 34.488145976. For the asymptotic objective demand $R<48.158307610$ under the same analytic hypotheses, or explicitly rederive the analytic estimates for a different kernel. A smaller $W$ alone cannot pass that gate.

### 5. Scaled Kannan, nondeterministic exponential time and circuits

**Assumption and change.** Replace counting labelled descriptions by counting functions of minimum circuits up to internal relabelling. Separately distinguish a dense hard set from its lexicographically first element. Only the latter defines a canonical bit language. The problem here is Boolean circuit complexity.

For $a=\lceil\log_2 n\rceil$, $s=2^{a^2}$, the original construction uses $2a^2$ input bits to index a table. A minimum circuit has distinct gate functions, since duplicates can be eliminated. Fix the output label. The other $k-1$ gate labels act freely. With $v=m+k-1$ possible input wires per gate, the number of local descriptions is at most $v+2\binom v2=v^2$, even permitting cycles for an upper bound. Including projections gives $m+\sum_{k=1}^s(m+s-1)^{2k}/(k-1)!$. The local counting supplement bounds its base-two logarithm by $s(\log_2s+3/2)$ for $s\ge2049$, $1\le m\le s/128$. Consequently $m=a^2+\lceil\log_2(a^2+2)\rceil$ suffices on the relevant slices. At $n=41$ it costs 42 bits. The fit at 42 continues through 256 in the finite replay. This improvement does not supply an efficient selector.

**Executed test.** Start with truth tables 0011 and 0101, unary complement and binary AND and OR, free fanout and no free constants. Keep the set of functions simultaneously on the wires. The numbers reachable through budgets zero to four are $2,6,14,14,16$. Exactly 0110 and 1001 are missing at three. Prefix extension selects 0110. At four it is $(x\lor y)\land\neg(x\land y)$. The property of being the selected table has density $2^{-2^m}$ whenever defined. This avoids a largeness hypothesis at the price of the selection problem. The example does not make selection efficient.

**Three different barriers.** [Relativization](https://epubs.siam.org/doi/10.1137/0204037) concerns arguments uniform in an oracle. Opposite oracle answers for the stated question defeat such a proof. [Natural proofs](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/natural.pdf) require an appropriate combination of truth-table constructivity, largeness and usefulness. Their general obstruction is conditional. [Algebrization](https://www.scottaaronson.com/papers/alg.pdf) gives one side low-degree extension access. Its oracle quantifiers depend on the inclusion or separation under consideration. Mere use of polynomials is insufficient to diagnose it. None of these theorems forbids all diagonalization or all circuit lower bounds.

**First gate.** Account separately for deciding Hard on an explicit table, deciding whether a prefix has any Hard completion, and computing one bit. Under $P=NP$ the first coNP test and the resulting NP extension test collapse. Without that hypothesis the displayed extension test has an existential completion and a universal circuit quantifier. Reject an unconditional argument that silently uses either collapse, a different witness for every queried bit or an uncharged table oracle. For an NEXP separation require one consistent language in nondeterministic $2^{n^{O(1)}}$ time and failure of every polynomial-size family. A distinct language per polynomial exponent does not suffice.

### 6. Orthogonality, Hadamard matrices and Legendre pairs

**Assumption and change.** Replace eight separate evenness constraints by the single aggregate skew condition required by the Kharaghani block Gram. Keep the cyclic group, alphabet, length and weight target fixed. This is the direct matched comparison. A general impossibility for Williamson arrays is unnecessary.

**Executed test.** For eight even length-23 words at odd $w\ge169$, there are $d=184-w\le15$ holes. Modulo two the autocorrelation at nonzero shift $h$ of an even support reduces by pairing to its single fixed site at $-h/2$. Thus each noncentral hole radius costs at least four holes across the eight words. Signs do not affect the autocorrelation sum modulo four, since nonfixed summands occur in equal pairs. At $h\ne0$ the sum is $184-2d+Z(h)$ modulo four, where $Z$ counts hole overlaps. Hence every nonzero difference must occur. Enlarging the union to zero and three opposite pairs gives 165 possible sets with at most 21 differences, including zero. This proves the restricted exclusion.

For circulants $A_i$ the required residual is $\sum_{j=1}^4(A_{2j-1}A_{2j}^T-A_{2j}A_{2j-1}^T)=0$. Use $(U,S,V,S,C,D,E,F)$ with even $U+V,S,C,D,E,F$. Opposite holes keep $U,V$ individually asymmetric. The first two commutators with transpose cancel, and the others vanish. Commutation alone fails already with the identity and a three-cycle plus six zero blocks. The independent check expands every row and tests the full Gram at weights **171, 173, 175, 179**.

**Separate unconditional stop.** A $BH(15,5)$ determinant $\alpha$ would have $\alpha\bar\alpha=15^{15}$. In the basis $1,x,x^2,x^3$ modulo $\Phi_5$ the replay tests all $3^4$ residues. Only zero has zero conjugate product. If the norm is divisible by three then every coordinate is divisible by three, so division of $\alpha$ by three removes exactly two powers from the norm exponent. Descent contradicts the odd valuation 15. Symmetry changes cannot help. Changing phase order would pose another problem.

**Corrections and first gate.** Order 668 is covered by an [independent verification of the announced matrices](https://arxiv.org/abs/2610.27175). That is external evidence. The replay locally checks both rows and every nonzero periodic lag for [length 147](https://arxiv.org/abs/2101.03116) and [length 195](https://doi.org/10.5281/zenodo.24803808). Their sums are one and their aggregate autocorrelation is $-2$ off zero. The later inventory leaves **115, 145, 159, 161, 169, 175, 177, 185, 187** unresolved. At 115 remove order-eleven invariance on either row. At 145 do the same for order seven. For $\ell=bd$ compress signs by residue modulo $d$ and require aggregate periodic autocorrelation $(2\ell+2)\delta_0-2b$ and feasible parity and magnitude in every fiber. Kill a failed projection. For survivors insist on a binary lift and all $\ell-1$ lags. A heuristic miss decides no length.

### 7. Kissing numbers and Euclidean packing

**Assumption and change.** Pair positivity is assumed sufficient for geometric realization. Add one three-point consistency requirement. The local all-degree two-point floors in dimensions $5,6,7,9,10$ are $46,82,140,380,595$, whereas the corresponding comparison intervals are $[40,43],[72,76],[126,132],[306,360],[510,547]$. The integer floors are limitations of that relaxation. A higher degree alone cannot beat them.

**Executed spherical test.** For four supposed points take one unordered antipodal pair and five pairs at inner product $1/2$. The normalized pair measure is $\delta_1+\tfrac12\delta_{-1}+\tfrac52\delta_{1/2}$. For the degree-$k$ normalized zonal polynomial $P_k^{(d)}$, its moment is $1+(-1)^k/2+(5/2)P_k^{(d)}(1/2)$. The replay checks degrees zero through five by recurrence. For all $k\ge6$ use the spherical average of $(x+i\sqrt{1-x^2}Y)^k$, with $Y$ the first coordinate on $S^{d-2}$. This average is the normalized zonal polynomial since each power of an isotropic linear form is harmonic and the average is rotationally invariant about the axis with value one there. The even moments of $Y$ have successive ratios $(2j+1)/(d-1+2j)$ by slicing the sphere. Thus
$$
|P_k^{(d)}(1/2)|\le E[(1/4+3Y^2/4)^3]<1/5
$$
in each dimension tested. All degree constraints pass. Yet any third point with the antipodes forces a Gram determinant of $-1$. This also violates the elementary identity $\langle v,x\rangle+\langle-v,x\rangle=0$. A feasible control is $\{e_1,-e_1,e_2,e_3\}$. The example separates tests, without changing a numerical kissing bound.

**Executed translation-invariant analogue.** In the eight-bit cube allow only differences of weight six. Give zero mass one and each of the 28 allowed differences mass $2/28$. Total mass is three, and the 256 Fourier sums scaled by 28 range from 0 to 84. Translate any putative triple to contain zero. Two weight-six words have difference of weight at most four. A pair exists, so the true maximum is two. This illustrates a Fourier relaxation gap on a finite group. In Euclidean dimension 36 a rational packing bound very close to a numerical linear-program estimate still lies around 29 times the comparison density. That numerical comparison alone does not prove a strict gap at the unrestricted optimum.

**First gate.** Require exact rooted positive semidefinite blocks, compatible marginals and a dual bounding the five kissing targets strictly below 43, 76, 132, 360 or 547 respectively for a strict integer improvement on the quoted upper bounds. Stop if only the pair floor improves relative to a truncated computation. For Euclidean packing check the Fourier sign, physical-space tail and normalization over the whole domain. Require a strictly better certified density bound at a common normalization. Certification near a numerical optimum and exclusion of geometric realizability are separate tests.

### 8. Ramsey extensions and finite forbidden subgraphs

**Assumption and change.** A near-extremizer can be improved by holding its old edges fixed. Release old edges only after certifying what a frozen extension or small repair can do.

**Executed coloring test.** The supplied two-color matrix has order 42. Independent clique recursion finds zero monochromatic five-cliques and 1,141 and 1,172 four-cliques in the two colors. A new vertex assigns one Boolean color per old vertex. For each old monochromatic four-clique forbid assigning all four incident edges its color. The verifier branches on the least unassigned vertex, propagates the remaining edge whenever three have the forbidden color, and rejects a full forbidden set. Propagation only fixes logically forced variables. Both colors are explored at every unforced branch. The search ends with no extension in 1,251 recursive calls. This is a certificate for one fixed seed up to relabelling. It does not classify all 42-vertex colorings. See the [published upper-bound argument](https://onlinelibrary.wiley.com/doi/10.1002/jgt.70029) for the different global question.

**Executed graph test.** The supplied simple symmetric adjacency matrix has 304 edges, 56 vertices and every codegree at most two. For a nonedge $ij$ and either orientation, take each neighbor $k$ of $j$ with old codegree two with $i$. Adding $ij$ creates a forbidden copy with centers $i,k$ and leaves $j$ and the two old common neighbors. Its five old edges form a mandatory deletion set in the sense that at least one member must go. Count the copies $C$ and the maximum number $m$ containing any single old edge.

| $(C,m)$ | $(16,3)$ | $(18,3)$ | $(19,3)$ | $(20,3)$ | $(22,3)$ | $(22,4)$ |
|---|---:|---:|---:|---:|---:|---:|
| Missing edges | 20 | 128 | 192 | 192 | 512 | 192 |

Each column satisfies $C>5m$. Deleting five old edges hits at most $5m$ copies, independently of other additions. This proves the six-deletion lower bound on all 1,236 nonedges. The sourced global interval $304\le\mathrm{ex}(56,K_{2,3})\le305$ uses an additional written upper proof. A symmetric biplane completion alone cannot give 305, since trace six violates the necessary trace congruence $2\bmod6$.

**First gate.** For the coloring permit one old edge flip, recompute old cliques and solve the extension constraints again. An exhausted set of flips kills only that radius. For 305 start with at least six deletions and seven insertions, enforce every mandatory hitting constraint and check codegrees after all changes. For a rectangular Zarankiewicz target the two sides are distinct. Forbidding two rows and three columns requires each pair of rows to share at most two columns. Do not impose square symmetry or a zero diagonal without an additional reduction.

### 9. Legs, generic lattices and signed intersection data

**Assumption and change.** Jump types are treated as sufficient to recover a generic lattice comparison. Keep the integral image and the jointly marked flags, then ask for a map respecting reduction. There are three distinct interfaces. The [representation statement](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L28643) uses boxes on the spanned order. The signed intersection theory requires its own test functions and equivariance. The [leg condition](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/Shtukas/Defs.lean#L221) uses a compactly supported left-constant family of filtrations, a dense subgroup of dilations, ordered jump scales and nonzero relative positions. Outside $(a_i,ta_i]$ it requires agreement for all sufficiently small allowed $t>1$, and inside it specifies the relative positions. This supplies no choice of Galois representation, place system or scale family.

**Executed test.** On diagonal coordinates send $(a,b)$ to $(t,q)=(a+b,b-a)$. Its integral image satisfies $t\equiv q\pmod2$. At modulus $2^n$ independent ambient reduction identifies $(0,0)$ with $(2^{n-1},2^{n-1})$. Use the intrinsic basis $(t,(q-t)/2)=(a+b,-a)$ instead. Its determinant is one. For $n=1,2,3,4$ the image sizes are $2,8,32,128$ ambient and $4,16,64,256$ intrinsic. Reduction in this basis commutes with every downward map. Restoring the lost coordinate repairs precisely this collision.

At resolution eight the two readings $H$ and $H-L\pmod8$ on a uniform digit pair have identical marginals. All 64 joint cells occur once. Their mean squared numerical discrepancy is $21/2$, versus zero for identical readings. This statistic is a finite diagnostic, distinct from a generic flag metric. For the quantifier issue take two sequences differing at all even indices alone. Any nonprincipal ultrafilter containing the odds ignores this change, though no ordinary eventual cutoff removes it. Interchange parities if needed. The higher-rank report supplies the corresponding digit-twist calculation and identifies where shortness can fail.

**First gate.** On a specified integral order produce a framed map for all truncations and verify the reduction squares, transported product, trace and the action on marked generators. Reject any map identifying the exhibited intrinsic classes or using only identical marginal laws. Before asserting a bridge to `ShtukaOf`, supply low lattice, scale comparison, fiber lattice, Frobenius boundedness, shortness, uniqueness and algebra with the original quantifiers. Before asserting a bridge to signed intersections supply the signed functional and the specified group action too. A finite example provides none of those global existence implications by itself.

### 10. Dense autoregressive inference

**Assumption and change.** A dense state update must be evaluated afresh even on a known finite reachable state set. Keep the exact output contract and replace the update on that set by an indexed transition. Preserve order. A histogram or an additive scalar translation would force commutation.

**Executed test.** Start in state zero. Let $x=(0\ 1)$ and $y=(1\ 2)$ act on three states. The words $xy$ and $yx$ have the same counts and end at 2 and 1. For permutation matrix $P_a$, the dense rational layer $(I+J)P_a$ on a one-hot input emits one 2 and two 1s. Subtracting the all-ones vector gives the next one-hot input. A six-entry transition table supplies exactly the same logits by placing the 2 at the new state. All 2,048 steps over the 256 length-eight strings agree. The replacement uses a state read and fixed output construction. It establishes no measured speed ratio. An optimized dense implementation may itself exploit the one-hot structure.

**Deeper stop.** If the next query may request any bit of an arbitrary eight-bit history, the answer vectors have 256 distinct values. Seven bits of state are impossible. Generally any two different $m$-bit strings differ at a queryable index. Thus exact deterministic random access requires at least $m$ bits unless storage is charged elsewhere. Exact typed graph exits similarly need a validated parser, a current graph and a checkable path or closed cut. A calibrated dense estimator can match the proposed observer. A reconstruction gain against an uncalibrated receiver cannot establish a general inference ceiling.

**First gate.** Freeze the request grammar, update precision, cache policy, baseline, batch, output tolerance and fallback. Require zero mismatches on the finite contract including order reversals, collisions, wrong bindings and stale epochs. Charge parsing, verification, lookup, fallback and retained history. For a speed claim demand lower end-to-end latency at matched quality and batch on repeated workload trials. Stop if the fallback erases the saving or exact history queries violate state capacity. No hardware measurements were taken here.

## What to do first

1. For the analytic problem, price a new positive measure at the binding rational ratio. It has a necessary improvement threshold independent of a search engine.
2. For designs, screen residual measures before choosing coordinates. The two poles alone leave a multiplicity obstruction. Small exceptional orbits have a concrete role to play.
3. For the graph, use the six-deletion constraints to prune before branching on additions. The frozen coloring cannot be extended and should be edited before retesting.
4. For memory, screen degree and data logicals before optimizing fault schedules. For inference, test state sufficiency against the actual downstream queries before claiming savings.

The negative controls matter as much as the improvements. A failed local family can coexist with a global witness, as at length 195. A genuine arithmetic obstruction can survive every symmetry change. A better auxiliary objective may leave the intended one untouched. The defensible common lesson is to require a transfer theorem or a separating example before investing in a larger search.

## Proof boundary and reproduction

[Formal source](ObstructionInversionTax.lean) and [build receipt](proof-receipt.txt) cover 30 theorem declarations. The file imports only `Init`. Version 4.37.1 accepted it with one worker, a 1,500 MiB compiler setting and warnings fatal under the requested resource guard. The compiler setting is distinct from measured usage. The observed peak child RSS was 919,576 KiB. All local computations used a single allowed CPU at a time and no accelerator. The proofs use no added axioms, proof placeholders, native decision procedure or unsafe declarations.

| Formal results | What is established |
|---|---|
| `strict`, `lost`, `reveal` | Nonempty restriction, inclusion, explicit failure and escape, or an equal-image obstruction with an attainable full readout |
| `hook`, `surviving_fault` | Exact one- versus two-cost separation for a reduced signature model. Physical event enumeration is external. |
| `pole`, `integral_cut`, `midpoint`, `parity_escape` | Two scaled height moments, validity on all integer counts, failure between them and a finite parity separation |
| `singleton_budget`, `multiplication` | List support bound and full ordered two-by-two coefficient tests at lengths eight and seven. The volume budget is explicit in the restricted predicate. |
| `harmonic`, `dual_choice` | Degree-one obstruction and degree-two nonnegative escape by completing a square, plus a two-site dual choice |
| `budget3`, `budget4`, `earlier`, `hard_selection`, `canonical` | Finite circuit enumeration, the four-gate construction and thinning on the two candidates |
| `paired`, `gram` | Nonzero opposite skew parts cancel and a pairwise-allowed triple fails the scaled determinant |
| `cycle_safe`, `cannot_attach`, `colour_symmetry`, `defect_sum`, `six_possible` | Five-cycle control, its extension obstruction and the arithmetic deletion implication given incidence counts. Six is feasible for the arithmetic inequality alone. |
| `collision`, `discarded`, `recover_lattice` | Intrinsic and ambient parity collision and two sequences agreeing on just one parity |
| `chronology`, `recover_order` | Two noncommuting updates separate histories that agree after counting |

The formal file proves these finite or conditional statements. The archive replay and the written proofs carry the larger graph calculations, cyclic minimum, kernels, continuous identities, noise assumptions and source interpretation. The generic comparison and the complexity barriers receive finite controls only. A pass here does not certify all external theorems quoted in the appendices.

The standard-library verifier uses integers and exact fractions. No discovery or upstream verification code is imported. The [numerical archive](seeds.json) contains the two graphs, both Legendre pairs, four generating arrays, two lists of polynomial squares and the ten measures. The paired graph inputs come from the extremal graph study, the length-147 pair from the first determinant study, the length-195 pair and four arrays from the follow-up, and the polynomial data from the cosine study. The local workspace includes an optional comparison of these eleven input files with the archive.

Run [the parity runner](run_r4.py) in an isolated standard interpreter with bytecode disabled. It invokes the adjacent exact verifier sequentially in normal, optimized and warnings-fatal modes. It requires zero status, empty diagnostic streams, matching output bytes and agreement with [the archived receipt](R4.txt). Exact output digest
`dcaa9af12dc9fdc0368dfd868e26b37042f8b8c59ac9e6505e556927a7ad570c`.

The final verifier run used 24,724 KiB peak child RSS. Every run rejected **229,568 one-bit archive changes** by the pinned digest and **824 additional controls**. The latter include changes that bypass the digest, such as every individual sign flip in both pairs, sum-preserving swaps, altered product coefficients, dropped terms, incorrect moment caps, invalid angle and multiplicity tests, as well as format and truncation controls. The exhaustive bit test covers this particular input archive. It is distinct from robustness to arbitrary edits of a program or simultaneous replacement of data and its trusted digest. The verifier also inspects both replay sources for bare assertions, floating literals and ordinary division.

For an integrity check use the SHA-256 manifest in the relevant directory. The private source index, original paths and archived input text are excluded from the shareable edition. Only the local edition needs them to regenerate the line concordance. The changing session log and each manifest itself are outside their own checksum sets.
