# A surplus bound for degree 4, 5 and 6 cores without edges from 5 to 6

## Theorem and scope

Write \(V_j=\{v:d_G(v)=j\}\), \(n_j=|V_j|\). Let \(G\) be a finite simple graph with all degrees in \(\{4,5,6\}\), no \(K_6\) component and no edge from \(V_5\) to \(V_6\). Put
\[
 S=\sum_v(d_G(v)-4)=2|E|-4|V|=n_5+2n_6.
\]
For \(S>0\) we prove
\[
 \log\frac{D_4(G)}{i(G)}
 \le B_5 n_5 + 2 B_6 n_6
 < \frac{17319194}{10^8} S < \frac{\log 2}{4} S,
\]
where
\[
 B_5=\frac{18188142033604575241549055188355525011}
 {105017256459448019039152800000000000000},\qquad
 B_6=\frac{55001}{320000}.
\]
Thus \(D_4^4<2^S i^4\). For \(S=0\), \(D_4=i\). A connected graph of degrees 4 and 5 with at least one 5 is covered except for \(K_6\), where \(22^4>2^6\,7^4\). All edges from 4 to 5 or 6 are allowed, including shared neighbors. The last section treats the limit of this result.

The argument consists of the graph reduction below and finite rational inequalities in `verify_mixed_456_exact.py`. The numerical input is `cert_mixed_45.json` plus the 16 degree-six ceilings in the verifier. No optimizer or sibling file is needed. The reduction is a mathematical proof, with the finite inequalities checked in Python. It has not been formalized in Lean.

## 1. Interpolation and deletion

The complement \(A\) of a 4-dominating set satisfies \(d_A(v)\le c_v=d_G(v)-4\) at every selected \(v\in A\). Write \(e(A)=|E(G[A])|\). With the sum over these feasible \(A\), let
\[
 Z(\mu)=\sum_A\mu^{e(A)},\qquad
 F_v(\mu)=\frac{\mathbb E_\mu[{\bf1}_{v\in A}d_A(v)]}{2\mu}.
\]
Then \(Z(0)=i(G),\, Z(1)=D_4(G)\) and \((\log Z)'=\sum_v F_v\). Work on \(0<\mu\le1\). Every division by \(\mu\) below removes a factor of a term counting at least one selected edge. The resulting polynomials extend to zero. Low vertices (degree 4) contribute zero. Call vertices of degree 5 *high* and refer to degree 6 explicitly.

Deletion always fixes a vertex vacant and retains the original capacities. Deleting a selected vertex cannot decrease weight. Hence even after conditioning other vertices vacant, a vertex is vacant with probability at least \(1/2\), and deleting it costs a partition function factor at most 2. To force a vertex of remaining degree \(r\) into a sample, erase its selected neighbors and insert it isolated. Each output has at most \(2^r\) preimages among samples omitting it. Its occupation odds are at least \(2^{-r}\), so vacancy is at most \(2^r/(1+2^r)\). These arguments also apply with extra hard-core vertices of activity \(4/5\) as long as the vertex inserted has unit activity. For an inserted artificial vertex multiply the odds bound by \(4/5\).

We use unnormalized conditional sums. For a resampled region \(R\), fix a feasible exterior, sum all its local extensions, then multiply by the exterior weight and sum over exteriors. This recovers the original global sum. In particular a constant added **once** per exterior corresponds to forcing \(R\) empty. It does not carry the local partition function.

## 2. Blocks of high vertices and the local rows

All clique and triangle references in the block decomposition concern \(G[V_5]\). Two distinct intersecting 5-cliques share four vertices, since a common vertex has at most five neighbors. Their union is \(K_6-e\) or the excluded component \(K_6\). In a \(K_6-e\) the four central vertices are saturated. Each tip has just one outside neighbor. A further 5-clique meeting this union must use the four central vertices and one tip, by their degrees. Thus the following partition is well defined.

* Take the six vertices of each such diamond together (`Ud`). The suffix counts its high exits, with multiplicity.
* In each remaining 5-clique \(C\), each vertex has one external edge, called a port. Let \(h\) count high ports and \(K=5-h\) low ports. An outside high vertex meets at most three members, since four would give a diamond. If \(h=3\), the three high ports meet one \(x\), and its other two neighbors are low, take \(C\cup\{x\}\) as a single block (`Ux`). Such an \(x\) cannot lie in another clique or serve two such blocks.
* Use the other 5-cliques as blocks (`Uc` with suffix \(h\)). All remaining high vertices are ordinary roots. For each, its \(n\le5\) high neighbors induce a graph \(H\) with no \(K_4\). The category `Uo` records \(n,|E(H)|\). When \(H=K_3\) use the `Uq` refinement in Section 5.

For a high vertex the state is 0 or 1 if selected, according to its selected degree. A vacant vertex has state 2 if it has no selected neighbor, 3 if it can be inserted to match an isolated selected high neighbor, and 4 otherwise. After conditioning on the exterior, a local high vertex has exterior type 0, 1 or 2 according as it sees no selected neighbor, one matchable high singleton, or a prohibiting obstruction. Partition type-1 vertices by the singleton seen. At most one vertex in any part can use it. This is sufficient to update both feasibility and states, since the only newly exhausted exterior capacity can be that of a shared singleton. Fully surrounded high vertices have type 0. `exterior` and `samples` implement this rule, allowing extra configurations when some assignments cannot occur.

In a row with root set \(R_0\), the main terms are
\[
 2|R_0|U Z_{\rm loc}-\sum_{\rm extensions}
       \mu^{e_{\rm loc}-1}\#\{v\in R_0:\text{state }1\},
\]
where \(e_{\rm loc}\) counts all selected edges with at least one resampled endpoint. In `normal` resample the root and its high neighbors, with its low neighbors fixed. In `diamonds` resample the block and the distinct high exit endpoints, allowing the same endpoint at both tips or an edge between two endpoints. In `fans` resample the six vertices with all low blockers fixed. Only the block vertices count as roots.

**Cancellation on edges.** On high edges between blocks (including single roots), add an oriented term `E`. Its index records the number of common high neighbors and the number of edges among them. For state pairs \((0,4),(1,4),(2,3)\) use independent multipliers, reversed with opposite sign and zero for other pairs. Divide the middle term by \(\mu\). Edges with four common high neighbors get zero. These terms cancel exactly on summing orientations. Diamond exits have index 00. At a clique port with \(t+1\) ports to the same high vertex, the index is 00, 10 or 21 for \(t=0,1,2\).

When \(h=3\) and all three high ports meet \(x\) outside an `Ux` block, \(x\) has at least four high neighbors. The three form an isolated triangle in its high neighborhood. They see exactly the same two other clique vertices outside that neighborhood. Their types agree, with one shared part for type 1. These are exactly the conditions needed for the optional marked row in `normal`. The only edges of index 21 there are the three triangle spokes. Add a second oriented term `EM` on those edges and a scalar \(+6M\) at \(x\), \(-2M\) at each of the three clique ends, all with extension weights. These cancel too. No root needs two marks.

## 3. Clique rows and high ports

In the exterior of \(C\), let \(l\) count low ports with vacant endpoint, \(f\) high ports with vacant endpoint, and \(b\) high ports to matchable singletons. Count ports with multiplicity throughout. Write \(a=l+f\), \(c=\binom a2\). The clique partition function is
\[
 Z_C=1+a+\mu(c+b).
\]
Only a free pair or a singleton using a matching port contributes to the derivative. The clique row has main terms \(10U_c Z_C-(2c+b)\). For each high port subtract an auxiliary scalar `R` indexed by \(h,l,f,b\) and its status free, matchable or unusable. These scalars occur once per exterior, without a factor of \(Z_C\).

For each oriented high port \(v x\) from \(C\), resample \(C\) and \(x\) to evaluate `E` and the marked terms. In the same row add back that port's `R` once for each allowed choice at \(x\) while \(C\) is empty, with that choice's weight. This exactly cancels the clique subtraction after summing exteriors. With \(x\) absent, \(t+1\) of the ports are free via \(x\). Let \(f,b\) now count the other high ports. If \(x\) can be inserted, let \(e=0,1\) be its exterior selected degree. With \(e=1\), \(j\) other matching ports may lead to the singleton consumed by \(x\). Upon insertion \(f\) stays fixed among the other ports, and the total number of matching ports becomes \(b-j+(1-e)(t+1)\), with \(j=0\) for \(e=0\). For prohibited \(x\) use \(e=2\) and only the absent choice. No other sharing affects feasibility because the clique cannot use two matching ports at once. `port_values` checks every subset of the clique for both possible choices. `port_oracle` independently realizes all 443 parameter cases by adjacency masks.

**Nonpositive insertion terms.** The following laws multiply nonnegative `P` coefficients. The count comparisons use exterior weights, with the relevant resampled region empty.

* For an ordinary root let \(q\) count its high neighbors of exterior type 0. For each \(j=0,\ldots,n\), weight the exterior by \(2^{\min(j,q)}\). The unblocked mass (all low neighbors absent) times \(5-n\) is at most eight times the blocked mass. Insert each low neighbor into the unblocked exterior by erasing at most three neighbors. The images for distinct choices are disjoint and \(q\) cannot decrease. This gives `PUo` and its relabeled versions.
* For a low port, in \(G-C\), insert its endpoint the same way. Weight by \(\binom fj\), which cannot decrease. Summing over ports yields the nonpositive weighted sum of \(9l-8K\) (`Pl`).
* For the high port above, in \(G-C\), insertion of \(x\) isolated erases at most \(4-t\) neighbors. Weight by \(\binom li\binom fm\) on the ports other than those to \(x\). The weighted absent mass minus \(2^{4-t}\) times the weighted present mass is nonpositive (`Pa`). The present mass includes its correct \(\mu^e\).

The remaining terms are the low-port inequality `W` and the strengthened `PUq` bound. Their possible positive contributions are accounted for below.

## 4. The bound for a low port

All expectations in this section use the exterior \(G-C\) with \(C\) empty. Let \(V_i\) indicate vacancy of the endpoint of port \(i\), so \(a=\sum V_i\). Use thousandths as units. For a low port \(i\) at \(w\), set
\[
 L_i=654 V_i+\sum_{j\ne i}(1000 V_i-852)V_j.
\]
The sum over low ports is \(654l+1000l(a-1)-852(Ka-l)\), exactly the `loss` term before scaling and doubling. On a bin with right endpoint \(u\), let \(p=16,18,20\) according as \(u\le1/2,\ 1/2<u\le3/4,\ u>3/4\), and \(d=5/2\).

Call a high vertex in any high 5-clique a clique vertex. For a low vertex \(w\), let \(k(w)\) count its clique neighbors. Call a nonclique high vertex with three high neighbors forming a triangle a Q vertex. This includes the nonclique vertex of `Ux`. For the present port define

* \(s\) as the number of ports of \(C\) to \(w\), \(g\) as the number of its other clique neighbors, \(k=s+g\), and \(b'\) as the number of its nonclique high or degree-six neighbors.
* \(L\) as the list of its \(4-k-b'\) low neighbors \(y\), each recorded by \((t,e,m)\). Here \(t\) counts neighbors of \(y\) in \(C\), \(e\) counts its nonclique high neighbors other than Q vertices, and \(m\) counts its degree-six neighbors. Thus \(t+e+m\le3\).

Assign this port the fixed quantity
\[
 x=\frac{b'[p-(3-k)d]+\sum_{(t,e,m)\in L}(ed+6m)}{k}.
\]
We prove \(\mathbb E[L_i-x(1+a)]\le D_h\) for the rational \(D_h\) computed by `low_worst` followed by upward rounding to tenths. These quantities depend on the bin. We first bound the vacancy of \(w\), both unconditionally and given \(V_j=1\) at a different endpoint.

### 4.1 Deleting the neighbors of \(w\)

With \(w\) absent, delete its surviving neighbors. The product of partition function ratios before versus after these deletions equals the vacancy odds of \(w\), since \(w\) is low. An upper bound \(R\) on this product gives vacancy at most \(R/(1+R)\). Delete the low neighbors first, then the \(b'\) neighbors at cost at most \(2^{b'}\), then the other clique neighbors. A neighbor already fixed vacant costs 1.

For a low neighbor \(y\), the deletion factor is one plus the probability all its remaining neighbors are vacant when \(y\) is absent. Expose these vacancies successively. The bounds from Section 1 are \(32/33\) for a degree-six neighbor, \(16/17\) for a high neighbor and \(8/9\) for a low neighbor. For a clique or Q neighbor \(z\) one can use \(8/9\) as well. Indeed when \(y\) is absent, \(z\) has at most four remaining neighbors forming a clique, or a triangle and at most one additional low neighbor. In the latter case force that low neighbor absent at cost at most 2. Given the exterior of the remaining clique of size \(r\le4\), with \(f\) free vertices, the mass with \(z\) absent is at most
\[
 1+f+\mu\left(\binom f2+r-f\right).
\]
With \(z\) present it is at least \(1+\mu f\). Their ratio is at most 8, including the possible extra factor 2 when \(r\le3\). `auxiliary_checks` checks the affine inequalities at both endpoints with maximal \(r=4,3\). This works after further vacancy conditioning.

If the surviving low neighbors of \(w\) are independent, \(y\) has at least \(A=\max(0,3-t-\epsilon)\) remaining neighbors, where \(\epsilon=1\) for the additional vacancy condition and 0 otherwise. Use the largest \(A\) vacancy bounds available, first up to \(m\) of \(32/33\), then up to \(e\) of \(16/17\), then \(8/9\). If there is an adjacent pair, delete a possible third low neighbor first and bound the pair by 3 since at most one can be selected. `low_product` takes the maximum over these alternatives. If the conditioned endpoint is itself in the list, remove it first.

### 4.2 Restoring other clique neighbors

Group the \(g\) vertices by their 5-cliques. A diamond tip on a low edge uses the clique consisting of itself and the four central vertices. The two tips can be restored separately since the central four are never deleted in this procedure. In a group of size \(r\), let \(p'\) count other members already removed by the extra condition and put \(m'=5-r-p'\). At most one such deletion is needed in total, only when the extra endpoint is high. Indeed, such an endpoint in a diamond can only be a tip. Distinct ordinary 5-cliques are disjoint. No target clique vertex lies in the restoring groups.

Average over the exterior of this group and its \(m'\) remaining clique members. Let \(T\) count free members among those \(m'\). Each has at most one external neighbor, so \(\mathbb ET\ge m'/2\) and \(\mathbb E\binom T2\ge(m'-1)\mathbb ET/4\), by conditioning on one vacancy. This includes repeated endpoints. The added mass is \(r+\mu(\binom r2+r\mathbb ET)\) since every restored member has its outside neighbor \(w\) vacant. The old mass is at least \(1+\mathbb ET+\mu\mathbb E\binom T2\). Using the pair bound, the quotient of added to old mass decreases in \(\mathbb ET\) for \(m'\ge1\), since \(\mu\le1\). The case \(m'=0\) is immediate. Consequently the factor is at most
\[
 1+\frac{r+\mu(\binom r2+rm'/2)}
          {1+m'/2+\mu\binom{m'}2/4}.
\]
This increases weakly with \(\mu\) by cross multiplication. `clique_ratio` uses \(u\) and maximizes the product recursively over all group sizes and allocations of the deletion. In `vacancy`, kind 0 is unconditional, kind 1 fixes another low endpoint, and kind 2 fixes a high endpoint. This bounds all three kinds throughout the bin.

### 4.3 From vacancy bounds to the row

Let \(R_0\) now denote the unconditional vacancy **probability bound**. The constant and same-endpoint part of \(\mathbb E[L_i-x(1+a)]\) is bounded by
\[
 (654+148(s-1)-sx)R_0-x.
\]
The verifier checks \(0\le sx\le654\). For each other port let \(R_j\) bound vacancy of \(w\) given \(V_j=1\). Add \(\max(z,z/2)\) with \(z=1000R_j-852-x\), because the conditioning event has probability in \([1/2,1]\). There are \(t\) copies for each \(y\) in the list, \(5-s-h-\sum t\) other low ports and \(h\) high ports. `low_worst` exhausts \(s,g,b',L,h\) subject to these counts, including impossible tuples as a relaxation. The computed integer `ds[h]` is \(10D_h\).

The clique row adds \(2W_h(\sum_i L_i-KD_h)/1000\) over low ports. To normalize by the full partition function, note \(\mathbb E a\ge5/2\) and \(\mathbb E\binom a2\ge\mathbb E a\) by the same conditional vacancy bound. Thus
\[
 \mathbb E Z_C\ \ge\ (1+5\mu/7)\mathbb E(1+a).
\]
After division by \(2Z\), the possible positive cost per port is at most \(W_h x/[1000(1+5\mu/7)]\).

### 4.4 Paying once per incident edge

At most \(k(w)\) charged ports use \(w\), cancelling the divisor in \(x\). For a nonclique high edge to low \(y\), set \(k=k(y)\). Direct charges are at most \(p-(3-k)d\) if \(k>0\), zero if \(k=0\). There are at most \(3-k\) low neighbors of \(y\) that can charge this edge indirectly. For an ordinary non-Q vertex the total is at most \(p\). At a Q vertex there are no indirect charges, so `Uq` uses only the direct amount for each of its two low exits, indexed by their sorted counts \(k,l\). The `Ux` block can pay its Q vertex's costs with \(2p\) per root, a conservative overestimate. Other high clique vertices incur no such fee. These are `charges`.

For a degree-six edge to \(y\) the indirect cost is 6 per occurrence. The total is at most \(p+3(6-d)\). All these allocations are fixed by the graph and the bin. This fact will allow a maximum of integrated multipliers in Section 6.

## 5. The two low neighbors of a Q root

For an ordinary Q root \(v\), let its high triangle be \(T\) and its low neighbors \(w,w'\). In the exterior of \(v,T\) give each sample the extra weight \((9/5)^q\), where \(q\) counts members of \(T\) seeing no selected exterior vertex. This is exactly the marginal obtained by adding three mutually nonadjacent hard-core vertices of activity \(4/5\), one for each member of \(T\), retaining only its edges to the exterior. Each artificial vertex has at most two neighbors. In this modified graph let \(A\) be the mass with both lows vacant and \(B\) the mass with at least one occupied.

If the lows are adjacent, inserting each separately into the both-vacant class requires erasing at most two other neighbors, so \(B\ge A/2\). Otherwise let \(k=k(w)\), \(l=k(w')\), each at most 3. We first bound the mass with only \(w\) occupied relative to \(A\). Delete its three other neighbors with \(w,w'\) fixed vacant. The reciprocal product of deletion factors is exactly this ratio. Process nonclique neighbors first, then clique neighbors.

For the \(j\)-th nonclique deletion, starting at \(j=0\), use
\[
 M_j=\max\{9/5,\ 1+u+(1-u)(16/17)^{3-j},\
                    1+(16/17)^{2-j}\}.
\]
An artificial neighbor costs at most \(9/5\). A high neighbor has at least \(3-j\) remaining neighbors, since only \(w,w'\) and \(j\) earlier deletions may have removed incident edges. The root is adjacent only to \(T,w,w'\) and the triangle's exterior edges were retained. Insertion costs weight at most \(u\) if any neighbor is occupied. For a low neighbor there are at least \(2-j\) remaining and insertion requires all vacant. Each vacancy costs at most \(16/17\) in the absence of degree-six neighbors, including artificial vertices by their degree and activity. Section 5.1 covers degree six.

The \(k\) clique neighbors cost at most `clique_ratio(u,k,0)`. To check possible overlap with \(T\), if a member of \(T\) is in a high 5-clique, its four neighbors other than \(v\) must constitute the rest of that clique. Thus all three members of \(T\) belong to it and none can meet \(w\). At most one of the two other members can meet \(w\), since otherwise \(v\) and the clique would have formed an `Ux` block. In this exceptional restoration the three artificial vertices remain. When the restored member is present they are absent and the added mass is at most \(1+\mu\) in units of the exterior weight, allowing for the one other member. When both real members are absent the mass is \((9/5)^3\). The factor \(1+(1+\mu)/(9/5)^3\) is at most the single-member factor in Section 4.2. After clearing denominators the difference has a concave numerator, so the two endpoint checks suffice. In other cliques the vacancy argument of Section 4.2 still applies.

Write \(b_k\) for the reciprocal of `clique_ratio(u,k,0)` times the reciprocal of \(\prod_{j=0}^{2-k}M_j\), using an empty product for \(k=3\). Thus the single-occupation ratios are at least \(b_k,b_l\) in the absence of degree-six effects. From either single-occupation class one can insert the second low vertex erasing at most three neighbors while keeping the first low vertex. Consequently the double-occupation mass is at least one eighth of the larger single mass. With
\[
 H_{kl}=\min\{1/2,\ b_k+b_l+\max(b_k,b_l)/8\},
\]
`PUq` multiplies the expression \(H_{kl} A-B\), which is nonpositive in the degree 4 and 5 case. This weighted comparison and Section 4 use information beyond the first neighborhood of the low vertices.

### 5.1 Loss caused by degree six

A nonclique neighbor removed at step \(j\) that itself has degree six has at least \(4-j\) remaining neighbors. Its factor is at most \(M'=1+u+(1-u)(32/33)^{4-j}\). For a removed low neighbor with \(a\) degree-six neighbors among the \(2-j\) used to bound it, the replacement is \(M'=1+(16/17)^{2-j-a}(32/33)^a\). A high neighbor has no degree-six neighbor under the theorem's hypothesis.

For each replacement retain the worse of \(M_j,M'\). The decrease in the product of reciprocals is bounded by the sum of \(b_k\max(0,1-M_j/M')\), by \(1-\prod(1-z_i)\le\sum z_i\) for \(0\le z_i\le1\). `boost_loss` maximizes this quantity over \(k,j\) for a direct occurrence and divides by \(a\) before maximizing for an indirect occurrence. Call these bounds \(D,J\). All estimates use the same right endpoint \(u\), so they bound the loss against the fixed \(b_k\) throughout the interval.

A fixed low–six edge can occur directly at at most three Q roots through its low endpoint. It can occur indirectly through at most three further low neighbors and at most three Q roots at each, counting paths. Taking the maximum in \(H_{kl}\) adds at most a factor \(9/8\) to the sum of the two errors. For each root \(A/Z\le (9/5)^3/5\), since each unblocked exterior has local mass at least \(2+q\) (empty, root alone, or a free singleton). Thus after division by \(2Z\) the extra cost per low–six edge is bounded using \((3D+9J)(9/8)(9/5)^3/10\) times the relevant `PUq` multipliers, allocated by these fixed paths.

## 6. Exact check of the degree-five integral

Within each of 16 bins let \(\mu=(i+t)/16,\ 0\le t\le1\). The certificate supplies left and right integer values divided by \(10^{11}\), interpolated linearly in \(t\). The `target` multiplier is 1. All `P` and `W` endpoints must be nonnegative. Terms that cancel have unrestricted signs. There are 5,606 ordinary, 20 diamond, 5 fan, 126 clique and 443 high-port distinct raw rows. Sorting and deduplication retain the category names. Expanding the triangle refinement and applying the low-port constants gives 6,380 rows per bin.

Each row before interpolation has degree at most 5 in \(\mu\), checked when recording its terms. In the degree-5 Bernstein basis, the coefficient of \(\mu^d\) at index \(m\) is
\[
 16^{-d}\sum_{r=0}^{\min(m,d)}
 \binom dr i^{d-r}\binom mr/\binom5r .
\]
Multiplication by \(1-t\) sends coefficient \(m\) to position \(m\) with factor \((6-m)/6\). Multiplication by \(t\) sends it to position \(m+1\) with factor \((m+1)/6\). The verifier clears positive denominators and checks all \(6380\cdot16\cdot7=714560\) resulting integers, with minimum 1240521768960. The Bernstein basis is nonnegative and sums to one, so these checks cover every point of each bin.

Sum the nonnegative rows with their exterior weights, then divide by \(2Z\). The main terms give \(\sum_{v\in V_5}(U_{\mathrm{cat}(v)}-F_v)\), the oriented, marked and auxiliary terms cancel, and the insertion terms are nonpositive apart from the costs proved above. For each bin write \(\overline W\) for the largest endpoint **average** among the \(W_h\), and \(\overline P\) for the analogous maximum among the special `PUq` multipliers. The graph, assignments of charges and categories are fixed throughout the bin. One can integrate each nonnegative charge against its own multiplier first, then bound its average by the largest average. The denominator \(1+5\mu/7\) is bounded below at the left endpoint \(v_i=i/16\).

Consequently each category's integrated bound is the sum over bins of
\[
 \frac1{16}\left(\frac{U_L+U_R}2+
   \frac{\mathrm{charges}\,\overline W}{1000(1+5v_i/7)}\right).
\]
The largest of all 42 bounds is \(B_5\), at `Uq11`. A low–six edge incurs at most
\[
 \sum_i\frac1{16}\left(
  \frac{[p+3(6-d)]\,\overline W}{1000(1+5v_i/7)}
  +\frac{(3D+9J)(9/8)(9/5)^3}{10}\overline P\right)
 \le \frac{10183}{10^6}<\frac{11}{1000}.
\]

**Coverage of the requested neighborhoods.** At a high clique vertex with low neighbor \(w\), the other four neighbors induce \(K_4\). If \(s\) members of the clique meet \(w\), then \(n_e=|E(G[N(v)])|=6+s-1\), with \(1\le s\le4\). All `Uc` blocks with \(0\le h\le5-s\) are included, as are `Ux` for \(s\le2\) and diamonds with a low exit for \(s=1\). The maximum applicable block bound for each of \(n_e=6,7,8,9\) is \(138553549363/800000000000\). The fourth case includes the mixed \(K_6-e\) with a low tip. Ten edges would require a low vertex of degree at least five. These are integrated category bounds after cancellation across the graph. Individual roots need not have a pointwise bound of this size.

## 7. Degree six and integration

Here the local degree-six bound allows arbitrary degree-5 neighbors as well. At a degree-six root \(v\), fix the exterior of \(N[v]\). Keep neighbors that can occur together with \(v\) when all other neighbors are absent. Downward closure means an omitted neighbor can occur only with the root absent, hence omitting its terms can only increase the ratio defining \(F_v\). With no active neighbors \(F_v=0\). There are three possible active types.

| Neighbor type | Selected exterior degree | Remaining capacity before selecting the root |
|---|---:|---:|
| Free six | 0 | 2 |
| Six with one selected exterior neighbor | 1 | 1 |
| Free five | 0 | 1 |

For every subset of active neighbors with at most one of the second type, induced degrees and the table determine feasibility exactly. Count its internal edges plus hits to the selected exterior. If the root is included, add the subset size to the exponent and check all capacities, including the root's. For two or more of the second type, the root can occur only with exactly two, nonadjacent, and no other selected neighbor. Discard all other such subsets as denominator-only terms. Some of the candidate pairs may be forbidden by a shared exterior vertex. Each allowed pair adds \(\mu^2+\mu^4\) to the denominator and \(2\mu^3\) to the numerator counting selected root degree divided by \(\mu\). The desired polynomial inequality is affine in their number, so testing zero and all pairs suffices.

Write \(Z_*\) for this denominator and \(N_*\) for the numerator. The local bound per surplus unit is \(N_*/(4Z_*)\). `sixth_rows` enumerates every coloring of every unlabeled active neighborhood of size 1 through 6 (208 graphs in all). `sixth_bounds` uses the same basis formula with degree 6, multiplying by \(60\cdot16^6\). It verifies \(4U_i Z_* - N_*\ge0\) for each bin, using the sibling verifier's `V6_U_INT` divided by \(10^5\), reproduced here as `V6_U`. The 19,169 different polynomial pairs give 2,146,928 integer checks with minimum zero. The universal integral per unit is at most \(\sum_i U_i/16=55001/320000\). This local proof uses no degree-five conservation law.

For the theorem, a degree-six vertex with \(r\) low neighbors has at most \(j=6-r\) active neighbors and no free-five type. For each bin maximize the ceiling of \(10^5\) times the ratio of corresponding Bernstein coefficients of \(N_*,4Z_*\) over the two remaining types, all sizes up to \(j\), and all coefficient indices. The denominator coefficients are positive. This yields the following integrated bounds \(B(j)\) per unit.

| \(j\) | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| \(B(j)\) | 0 | 116129/1600000 | 12087/100000 | 113699/800000 | 31147/200000 | 10579/64000 | 55001/320000 |

The maximum of \(B(j)+(6-j)(11/1000)/2\) is \(B_6\). Each low–six edge is thereby paid for once. Combining Sections 6 and 7 proves the first inequality of the theorem. For the strict comparison the verifier checks
\[
 \max(B_5,B_6)<\frac{17319194}{10^8}<\frac{17328}{10^5}
 <\sum_{j=0}^7\frac1{2(2j+1)3^{2j+1}}
 =\frac{37334438704}{215448838605}<\frac{\log2}{4}.
\]
The last step follows from the positive series for \(\operatorname{arctanh}(1/3)\). This completes the proof, including all mixed \(\{4,5\}\) graphs and all \(\{4,6\}\) graphs with positive surplus.

## 8. Scope boundary and independent checks

**An obstruction to simply adding the two local bounds.** Take two disjoint \(K_6\)'s and a \(K_5-e\). Join one vertex of each \(K_6\) to a different tip of the missing edge. The two special vertices now have degree six and each sees all five vertices of a high clique. The port enumeration in Section 3 permits at most three at a high endpoint. The obstruction also appears numerically in the exact integral. According as the adjacent low vertex is vacant or occupied, the available clique is \(K_6\) or \(K_5\). Even the special vertex cannot occur in a selected triple because the other vertices have capacity one. Each high vertex contributes conditionally
\[
 \frac5{2(7+15\mu)}\quad\text{or}\quad\frac4{2(6+10\mu)},
\]
both at least \(1/(3+6\mu)\). The same holds after averaging. Its integral is \((\log3)/6>(\log2)/4\) since \(9>8\). Thus a separate budget of \((\log2)/4\) per high vertex fails even in aggregate on the high vertices. The overall graph has \(D_4=2896,\ i=316,\ S=14\) and satisfies the surplus inequality. A joint estimate allowing transfers from degree six would be needed to use this approach across arbitrary 5–6 edges.

**The exponent matters.** In two copies of \(K_7\) on \(0,\ldots,6\) and \(7,\ldots,13\), remove \(01,02,78\) and add \(17\), where pairs denote edges. The graph has all three degrees and \(D_4=1732,\ i=86,\ S=24\). Direct counting gives
\(2^{14}86^4<1732^4<2^{24}86^4\).
This refutes the alternative exponent \(|V|/4\) on unrestricted three-degree cores. Its average degree exceeds four, so it does not refute the connected Taletskii question at average degree at most four. The latter remains unresolved here. In particular this result does not supply a reduction of all connected graphs to the class in the theorem.

**Regression checks.** `count_graph` branches on membership, pruning when selected degrees exceed capacity. `brute` independently enumerates subsets and counts outside neighbors. They agree on the two scope examples and on connected examples with \(n_e=6,7,8,9\), respectively giving \((D_4,i)=(4253,917),(1401,304),(1977,426),(292,60)\). The pad tests use \(K_4-e,K_{3,3}-e,K_{4,4}-e,K_{3,4},C_5\) with two or four clique blocks. The degree profile is checked before every comparison. One additional edge promotes two high vertices, increasing \(S\) by 2. For the first formerly failing pad the correct values are \(S=12,D_4=705,i=146\). Both the pad and switch tests use the measured surplus and the strict fourth-power inequality. These 108 pads and 289 proposed switches are regression tests only. The 23 planted faults include a synthetic equality at \(S=12\), which the incorrect \(S=14\) test would accept.

## Reproduction

Use Python 3 with the standard library and the certificate next to the verifier.

```sh
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 WEIGHTS=0
sha256sum -c SHA256SUMS
python3 -I -B verify_mixed_456_exact.py
python3 -I -O -B verify_mixed_456_exact.py
python3 -I -B -W error verify_mixed_456_exact.py
```
