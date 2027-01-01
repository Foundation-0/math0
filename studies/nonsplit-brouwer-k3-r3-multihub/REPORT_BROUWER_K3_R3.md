# Brouwer rank three, round 3: simultaneous multi-hub peeling

## Verdict and dependencies

Conditional on the earlier results listed below, for finite simple non-split graphs the argument gives **gap_3 >= 1/200**. The simultaneous estimate alone gives **gap_3 >= 1/6 when maximum degree is at least 39**. The stronger coverage in degree comes from a separate induction with a finite certificate. Neither argument establishes the sharp infimum 2 - sqrt(2).

These are conditional deductions with exact computational cases, without Lean verification or a self-contained proof of the prerequisites. They must not be treated as established unconditional bounds.

Write S_j for the top j eigenvalue sum in descending order, c(j)=j(j+1)/2, and
Phi_j(R,z)=e(R)+c(j)-S_j(L(R)-diag z), with gap_j=Phi_j(R,0). Empty sums vanish. Marks z are nonnegative integers. A covering clique leaves an independent complement. Call a marked pair obstructed if every covering clique meets the positive support, vacuously true for non-split R. Lowering marks decreases Phi weakly.

Required assumptions from the earlier rank-three Brouwer note (not shipped here) are the universal SOS floor gap_3 >= -21/4, the rank-one facts in Sections 3 and 7, the projection argument in Section 10.1 and HMT's gap_2 >= 0. For split graphs with covering clique size p, Grone-Merris gives S_j <= sum min(j,d_v) <= jp + e - binom(p,2) <= e+c(j), counting outside degrees exactly before truncation.

The related [Math0 #308](https://github.com/Foundation-0/math0/pull/308) reports the different floor -3 sqrt(3) and does not supply the exact dependency chain cited above. Until the original note or equivalent proofs are included, the implications in this report remain conditional. Finite rational checks do not establish the missing hypotheses.

Thus split remainders have nonnegative gap independently of the induction. The marked rank-two proof below avoids relying on the longer Section 10 case analysis.

## Automatic separation

If d_4 >= 39, reserve four centres and greedily assign nine different leaves per centre. Even the last has 39-3-27 choices. Their star forest F has 36 edges and S_3=30. Ky Fan subadditivity gives gap_3(G) >= 36-30-21/4 = 3/4 > 3/5 > 2-sqrt(2), using (7/5)^2 < 2. Thus below the sharp target the set A of vertices of degree above 38 has size a <= 3.

For H contained in A of size t >= 1 let B_H=L(G)[V-H]. Deleting the other a-t coordinates yields B_A. Each remaining row has absolute sum d_G(v)+d_(G-A)(v) <= 76. Consequently

    lambda_(4-t)(L(G-H)) <= lambda_(4-t)(B_H)
        <= lambda_(4-a)(B_A) <= 76.

The first comparison removes a nonnegative diagonal, the second is principal interlacing. Edge deletion subtracts positive semidefinite edge forms. Simply interlacing induced Laplacians as principal blocks would lose the retained diagonal. If H uses a higher cutoff, vertices of degree 39 or more can remain until A-H is removed. For t=1 this proves nu_3 <= 76.

With the Section 12 notation a_u=D+1+kappa/[D(D+1)], separation is at least D-75, strictly positive for D >= 76. The number 39 alone does not imply strict separation by this estimate.

For a single star vector the loss bound is kappa/[D(D+1)] + Q/[D(D+1)(a_u-nu_3)], where kappa counts residual edges crossing the neighbourhood and Q sums squared crossing degrees. A second hub can give kappa of order D and Q of order D squared. Even linear separation then leaves order 1/D.

Conversely the old adjacent twins with D-2 shared neighbours, one private leaf each and a disjoint K_(D+1) have kappa=1, Q=2, nu_3=D+1, second term 2 and actual loss (sqrt(D^2+4)-D)/2. This is the Section 12d obstruction outside the large-D near-target regime, not an R3 rerun.

## Simultaneous Rayleigh-Ritz bound

Take all t exceptional vertices U=A, r=3-t, R=G-U, h=e(U), d_u the external degrees (at least 37), z_v the number of missed hubs, M=L(R)-diag z. The residual block is M+tI. Put b=binom(t,2)-h, F=Phi_r(R,z)+b. For a maximizing rank-three projection P write q_u=1-P_uu, s=sum q_u. Then P_R is a positive contraction of trace r+s. The exact variational problem maximizes tr(PL) over these projections.

Bounding internal edge contributions by 2 and using sum_(v != u) P_uv^2=q_u(1-q_u) gives the simultaneous upper bound

    S_3-e-6 <= h-e(R)-6 + t(r+s) + tr(P_R M)
                 + sum [2 sqrt(d_u q_u(1-q_u)) - d_u q_u].

No orthogonality of neighbourhood indicators is assumed. For any upper bound C on t+lambda_(r+1)(M), fractional Ky Fan gives gap_3 >= F - sum x(d_u,C), where for C >= 1 the exact scalar maximum minus one is the nonnegative root

    x(d+2-C+x)=C-1.

Indeed the maximum before subtracting one is the top eigenvalue of [[0,sqrt(d)],[sqrt(d),C-d]]. This optimizes the relaxed terms, without claiming equality in the projection bound. A degree-only C=76 can be useless at d=37.

If U is complete, any covering clique of R avoiding z would extend by U. Thus F >= 127/250 for t=1 by the rank-two proof below, F >= 2-sqrt(2) for t=2 by Section 7, and F=e(R)+b >= 1 for t=3. Incomplete U contributes b >= 1 and the residual gap is nonnegative.

* For s <= 1, interpolate tr(P_R M) between S_r and S_(r+1) with weights 1-s,s. The resulting gap bound is (1-s)F + s(Phi_(r+1)+b) + t + sum[d_u q_u - 2 sqrt(d_u q_u(1-q_u)) - 4q_u]. Here t+r+1=4. Replace F by 1/2. For t=2,3 use Phi_(r+1) >= 0, hence C=9/2. At x=1/9, x^2+(37+2-9/2)x > 7/2, so the gap exceeds 1/2-3/9=1/6. For t=1 use Phi_3 >= -21/4, giving C=39/4.

  At x=1/3 the left side is 355/36 > 35/4, again enough.
* For s >= 1 put W=sum d_u q_u >= 37s. The coupling is at most 2 sqrt(tW) <= 3W/5 since 9*37/25 >= 12. Also tr(P_R M) <= S_3(L(R)) <= e(R)+45/4, padding by zeros if needed. Thus gap_3 >= 6-h-tr + (2*37/5-t)s -45/4, where tr here means t times r. Since h+tr <= 3, even 1+2*37/5-3-45/4 > 1/6 suffices.

This proves the high-degree assertion by contradiction below 1/6. Shared neighbours disappear from the coupling estimate. It gives a uniform floor, not a quadratic error rate for arbitrary twins.

## Closing the smaller degrees by induction

Let beta=127/250 and epsilon=1/200. Prove first Phi_2 >= beta for every obstructed pair, then gap_3 >= epsilon for every non-split graph. Within each rank induct on order. Isolates can be stripped for unmarked graphs. For marked pairs an isolated vertex with mark zero could replace a negative mode, so check this explicitly.

With at least two edges, two eigenvalues of L are at least 1 by the two-edge subgraph, hence binary marks leave two nonnegative modes. Binary marks suffice by monotonicity. With at most two edges at rank two the trace bound gives gap >= 1. With edges present isolated vertices belong to no covering clique except possibly as an impossible singleton covering no edge.

For disconnected graphs with multiple edge components, allocating positive ranks to two components earns at least one via c(i+j)-c(i)-c(j)=ij, using only lower-rank nonnegativity. If one gets all ranks, another supplies an edge and the active component has nonnegative gap by induction or splitness. At rank three m <= 5 gives gap >= 1 by trace.

For n <= k+1 the only remaining possibilities at m >= c(k) are complete graphs. At rank two the three minimal triangle masks 3,5,6 pass separately.

For the induction step delete a maximum-degree vertex u of degree D and mark a missed neighbour by adding one to its existing mark on R. Write z' for these new residual marks, w=z_u, and B=Phi_(k-1)(R,z')+w. If w=0 the residual pair is obstructed by clique extension. For w>0 at rank two B >= 1. At rank three B >= beta by the first induction.

In either rank Phi_k(R,z') >= 0 by monotonicity and the smaller-order or split bound. Consequently

    lambda_k(L(R)-diag z') = k + Phi_(k-1)(R,z') - Phi_k(R,z')
                            <= k+B-w.

The same projection calculation for one vertex charges w(1-q) in the gap. Thus Phi_k >= B-x(D,1+k+B). For target g and B >= B0 > g it suffices that

    (D-k-g)(B0-g) > k+g,

by substitution of x=B-g in the quadratic. The verifier checks (k,D,g,B0)=(3,9,epsilon,beta), (2,13,beta,1), (2,13,beta,4/5). Larger D only helps.

To justify the last base at rank two with w=0, Section 7 leaves only stars and double stars plus isolates when gap_1 < 1. For a star with s >= 2 leaves the centre must be marked, so B >= 2-sqrt(2) by the polynomial X^2-sX-1. Its second marked eigenvalue is at most 1, giving C=2 and x(D,2) <= 1/D. The checked inequalities (2-beta-1/13)^2 > 2 and beta+1/13 < 2 suffice.

A single edge needs both ends marked and gives B >= 1.

For a double star with a >= b >= 1 leaves at its centres at least one centre is marked. At X=a+b+2-4/5 eliminate leaves. The centre diagonals before marking are A=b+1/5-a/(a+b+1/5), E=a+1/5-b/(a+b+1/5), with E >= A. The smaller possible determinant after marking is A(E+1)-1. For b >= 2 both diagonals exceed 6/5. For b=1 put y=a+6/5 >= 11/5. Then A=1/5+(6/5)/y and E+1=y-1/y.

Their product is at least (6/5)(1-25/121)+(1/5)(11/5-5/11)>1. Positive definiteness proves B >= 4/5.

## Exact finite certificate and adversaries

For the remaining connected cases put c=c(k), cap=12 or 8 respectively, h=c-g. A strict violation forces the unmarked sum S > m+h. Search m from c to 2k cap-c inclusive using integrality and g<1, n from k+2 to m+1, and require k min(n,2 cap)>m+h. Cauchy on the top k and remaining n-k-1 modes after removing a zero gives

    sum d_i^2 > (m+h)^2/k + (m-h)^2/(n-k-1) - 2m.

The verifier checks (m+h)(n-1) >= 2mk for monotonicity. For r remaining positive degrees of sum s bounded by d>1, write s-r=a(d-1)+b with 0<=b<d-1. Convexity gives maximum square sum a d^2+r-a+b(b+2). The prefix test relaxes Erdos-Gallai by bounding tail contributions by both tail sum and j times tail length. Equal histories and remaining demands permit permutations.

For each sequence the product of row binomial multiplicities summed over realizations equals an independent labelled deletion count. Outputs may repeat isomorphism classes. All covering cliques are enumerated and minimal hitting sets suffice.

Integer Faddeev-LeVerrier checks exact division and Cayley-Hamilton. Translated Descartes variations count roots strictly above a grid point by real-rootedness. Each upper endpoint rounds up by less than 1/256, so the printed gap lower bound lies within k/256 of the true value.

| rank | prefixes | outputs | non-split | marked tests | max order | minimum lower bound |
|---|---:|---:|---:|---:|---:|---:|
| 2 | 1643 | 10139 | 8755 | 3935 | 24 | 19/32 |
| 3 | 1911 | 13069 | 8261 | 0 | 19 | 11/16 |

These minima apply to tested survivors only. Rank three skips split graphs. The following 33 graph tests and separate regressions check the limits of the argument.

* For m in {5,7,13}, join three hubs carrying h=0,1,2,3 edges (empty, edge, path, triangle) to m vertices carrying e=0 or 1 edge. In all 24 cases gap_3=3-h+e and splitness holds exactly for h=3. Indeed the join supplies m+3 and two modes m plus the two remaining hub eigenvalues, summing to 3m+3+2h. Residual modes reach at most 5.

  Even with the extra edge a triangle extends by one endpoint to a covering clique. At m=4,h=0,e=1 the top modes are 7,5,4 and the gap is 3 instead of 4.

* K_(2,m) with a pendant at either side remains non-split and the certified gap exceeds 1/2 in all six cases. Coning C_4 with m leaves at one vertex preserves non-splitness and gap_3(cone)=gap_2(base) in three cases. The verifier compares rounded bounds with an isolate padding the base. The exact identity follows from the cone spectrum.

* For each t=1,2,3 take t disjoint eight-leaf stars and 4-t copies of K_(3,3). After deleting j=1 or t centres exactly t-j eigenvalues exceed 6 and at least 4-j exceed 5. The spectrum gives lambda_(4-j)=6. The program tests the induced matrix. Restoring diagonal ones on orphan leaves preserves this value.

  Replacing 3 by 38 and taking stars of degree above 76 attains 76 by the same argument. This shows degree-only sharpness without claiming near-extremality.

## Five recursive questions and false-bedrock sieve

1. Why can a large star fail to decouple? Its Rayleigh residual is divided by spectral separation.

2. Why can we control that denominator here? Four large degrees force four disjoint stars, and the fourth star costs more than the SOS deficit.

3. Why does this still leave a loss? A second hub can carry many crossing edges at one vertex. Squaring before grouping retains that concentration.

4. Why does grouping help? A single projection has one residual trace budget r+s. The cost W controls large s and interpolation controls small s.

5. Why does a positive margin survive deletion? Either a missing hub edge costs one, or every residual covering clique hits a mark. The same marked residual gap controls the next eigenvalue through the consecutive-sum identity. This is where rank two enters.

| test | separation | simultaneous peel | finite closure |
|---|---|---|---|
| T1, proved or measured | row sums and interlacing prove 76 | scalar optimization is exact after relaxation | labelled mass and root brackets are computed |
| T2, change encoding | retained diagonal survives deletion | trace replaces separate star vectors | hitting sets replace arbitrary marks |
| T3, extremal test | balanced bipartite blocks attain twice the cap | small join crosses modes, cone retains rank-two loss | marked P_3 reaches the rank-one floor |
| T4, prediction | D>=76 ensures positive separation | degree 39 suffices for 1/6 | below 1/200 a minimal example must survive the cap-8 filter, which none does |

## Law 5

* **EXACT_ISOMORPHISM** applies only to the shared Boolean representation. In erdos23 the indicator of a sampled pair being an edge is the hub incidence bit on a designated cross pair. In posdiff the output support bit for an ordered coordinate comparison is 1[x_i>y_i]. On binary inputs (b,0) this is b, with inverse b mapped to (b,0).

  These two-state identifications preserve bit equality and complement only. No full certificate is isomorphic.

* **STRUCTURAL_ANALOGUE_WITH_OBSTRUCTION** for the odd-girth study (see [`erdos23-odd-girth-9-and-stability`](../erdos23-odd-girth-9-and-stability/REPORT_GIRTH9_AND_STABILITY.md)). Its odd-girth-at-least-seven lift records edge, common neighbour or far. Both proofs retain information lost by restriction.

  A missed hub edge gives the same mark whether its endpoints are distance two or far, and triangles are allowed here. The cut rows cannot be transported.

* **STRUCTURAL_ANALOGUE_WITH_OBSTRUCTION** for the positive-part difference study (see [`posdiff-small-n-exact-r2`](../posdiff-small-n-exact-r2/REPORT_POSDIFF_R2.md), Result 6). Both decision trees remove redundant choices. Posdiff uses order types and extreme vectors to cover coordinate comparisons.

  Here equal adjacency histories and demands justify permutations by actual bijections, and mass checks count labelled graphs. Order alone cannot determine spectral multiplicities.

* **REJECTED_VOCAB_SMUGGLING** for both global transfers. A three-colour lift has no rank-three projection constraint. An extreme vector of an order cone supplies no Laplacian eigenvalue bracket. Neither shared number nor shared terminology implies the desired inequality.

## Open tests beyond the certificate

1. Does every non-split graph have gap_3 >= 2-sqrt(2)? Try 11-vertex one-edge edits of cones over pendant C_4 graphs. A certified upper gap below the target refutes it.

2. Is Phi_2 >= 2-sqrt(2) for every obstructed pair? Search non-split 11-vertex graphs with zero marks first, using lower root endpoints for an upper gap bound.

3. Can the degree-39 floor be raised to 1/2? Attach 39 leaves distributed between two hubs on a six-vertex core, retain maximum degree at least 39 and non-splitness, and test the twin-class quotient for gap below 1/2.

4. Under gap_3 < 1 and D >= 39, is nu_3 <= 38 for a maximum-degree deletion? Start with three hubs sharing 39 neighbours and perturb up to two cross edges plus one residual edge. A pair of strict certified inequalities gap_3 < 1 and nu_3 > 38 refutes it.

## R4 receipt

Unchanged verify_brouwer_k3_r3_multihub.py passed python3 -I -B, python3 -I -O -B and python3 -I -B -W error. Both byte comparisons passed. Each stdout was 327 bytes with SHA-256 94448c9dfe1edb70a503db61db9ce699a735db9168f800ec5449496c782ab5ef. No float literals, float calls or bare asserts. Both true divisions have Fraction numerators because h=c-target is rational.

RuntimeError guards survive optimization.
