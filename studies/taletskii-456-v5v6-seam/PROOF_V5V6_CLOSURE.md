# Closing the edges between degrees five and six

## Theorem

Let \(G\) be a finite simple graph with all degrees in \(\{4,5,6\}\) and no \(K_6\) component. Edges between degrees 5 and 6 are unrestricted. Put \(S=n_5+2n_6=2|E|-4|V|\). If \(S>0\) then
\[
\log\frac{D_4(G)}{i(G)}\le B\,S,\qquad
B=\frac{18188142033604575241549055188355525011}{105017256459448019039152800000000000000}<\frac{17319194}{10^8}<\frac{\log2}{4},
\]
so \(D_4^4<2^S i^4\). If \(S=0\) then \(D_4=i\). In particular every connected graph with degrees in \(\{4,5,6\}\) except \(K_6\) satisfies \(\Phi(G)=4^{|V|}D_4^2/(2^{|E|}i^2)\le1\), with equality exactly for 4-regular graphs, since \(\Phi^2=D_4^4/(2^S i^4)\). The exclusion is needed: \(22^4>2^6\,7^4\) for \(K_6\).

This is a mathematical reduction to finitely many rational inequalities, all checked by `verify_taletskii_456_full.py`. It is not formalized in Lean and has not been refereed.

**What this does not prove.** A graph with these degrees and average degree at most 4 is 4-regular, where the claim is trivial. The connected Taletskii question at average degree at most 4 therefore needs an argument for vertices of degree at most 3 and at least 7. See Section 7. That question remains open here.

## 1. Starting point

`prior_45_seal/PROOF.md` (cited as [P]) proves the theorem when no edge joins degrees 5 and 6. Its notation is kept: \(A\) is the complement of a 4-dominating set, so \(d_A(v)\le d_G(v)-4\) for \(v\in A\), \(Z(\mu)=\sum_A\mu^{e(A)}\) and
\[
F_v=\frac{\mathbb E_\mu[{\bf 1}_{v\in A}d_A(v)]}{2\mu},\quad (\log Z)'=\sum_vF_v,\quad Z(0)=i,\ Z(1)=D_4 .
\]
Low, five and six mean degree 4, 5, 6. Clique and triangle references for blocks concern \(G[V_5]\) as in [P, §2]. That partition never used the absence of 5–6 edges.

A separate budget of \((\log2)/4\) per five is impossible: [P, §8] gives a graph where a five needs \((\log3)/6\). Sixes have spare budget. We therefore move budget along each 5–6 edge by a quantity that depends on the sample.

## 2. The transfer

Let \(v\) be a five in a block of category \(c\), and \(x\) a six adjacent to \(v\). For a sample \(A\) define the receipt of \(v\) from \(x\) as
\[
\rho_{vx}(A)=K_c-B_c\mathbf 1_{x\in A}+A_c\mathbf 1_{N[v]\cap A=\emptyset}
+\sum_{j=0,1}C_{j,c}\,\mathbf 1[v\notin A,\ N(v)\cap A=\{x\},\ d_A(x)=j].
\]
The five multipliers depend on \(\mu\), on the bin and on \(c\). They may have any sign. Every row at a five adds \(+2\rho\), and every row at a six subtracts \(2\rho\), over the same global samples with the same weights. The terms cancel exactly in the sum over the graph, so any choice of multipliers is legitimate. Different categories use different multipliers. A single shared rate per edge was not feasible in the exploratory linear programs.

## 3. Rows at fives that see a six

New categories, with \(s\ge1\) the number of edges from the block to sixes:

* `Vo n_g_s`: ordinary root, high neighborhood isomorphic to the \(g\)-th graph on \(n\) vertices (no \(K_4\)).
* `Vd h_s`: \(K_6-e\) block with \(h\) high exits.
* `Vx_s`: clique plus guest, where the guest has no further high neighbor.
* `Vc h_s`: clique with \(h\) high ports and \(s\) six ports.

The rows are those of [P, §§2–3], with the resampled regions unchanged and all sixes fixed in the exterior, except as follows.

**Capacity two.** A selected six with \(j<2\) selected neighbors can still take \(2-j\). Type-1 vertices are partitioned by the singleton they see, and each part has capacity 1 or 2. For a part of one or two vertices that does not contain a root seeing that six, capacity 2 imposes nothing and equals a finer partition. The other parts are enumerated with both capacities (`capped_groups`). In `transfer`, the current degree of the six is \(2-\mathrm{cap}\) plus its selected neighbors in the region.

**Occupied sixes.** A root's six-neighbors are all vacant, or exactly one is selected and can take the root, or some number \(1,\ldots,s\) are selected with the root blocked. If a low neighbor is selected the root is blocked and any number \(0,\ldots,s\) can occur. All are listed.

**Insertion at low neighbors.** Inserting a low neighbor erases at most three vertices. It preserves the event that no six next to the root is selected. The inequality "unblocked mass times the number of low neighbors is at most eight times the blocked mass" therefore also holds restricted to that event. This gives the second family of nonnegative multipliers `P..1`.

**Clique rows.** Let \(g\) count vacant six ports, and \(u_2,u_1\) those with a selected six of current degree 0, 1. Put \(a=l+f+g\) and \(Z_C=1+a+\mu(\binom a2+b+u_1+u_2)\). The receipts sum to
\[
sKZ_C-(s-g)BZ_C+gA+u_2C_0+u_1C_1 .
\]
Indeed the last three need the clique empty, because a vacant member seeing a selected member and a selected six sees two vertices. The auxiliary shares carry the extra indices \(g,\,u_1+u_2\). When a guest \(x\) consumes a singleton, the ports leading to it become unusable if it is a five, or a six of current degree 1. If it is a six of current degree 0 they stay matchable. The three cases are listed in `seam_ports`.

**Low ports.** [P, §4] used an arbitrary other port only through the event that its endpoint is vacant. For another six port the estimate for another low endpoint applies: it uses one possible lost neighbor of each low vertex, and no member of a restored clique is a six. So the constant for \(h\) high ports holds for every split of the remaining \(5-h\) ports into low and six ports. The verifier requires the new multipliers `W` to have endpoint average at most the largest old one, so every charge computed in [P, §4.4] is unchanged.

**Old categories.** A five without six-neighbors keeps its multipliers from [P]. Its high neighbors can now share a selected six of residual capacity two. This matters only for three or more of them. The 849 additional rows (`shared_six_rows`) are checked with the old multipliers. Fans have no such exterior, diamonds have at most two exits, and a clique uses at most one matching port, so nothing else changes.

## 4. The one estimate in [P] that used the hypothesis

[P, §5.1] bounded the deletion of a high neighbor \(z\) of a low vertex \(w\), where \(w\) is a neighbor of a Q root, assuming \(z\) sees no six. If \(z\) sees \(a\ge1\) sixes among the \(3-j\) neighbors used, the factor is at most
\[
M''=1+u+(1-u)(16/17)^{3-j-a}(32/33)^a .
\]
The loss in the reciprocal product is at most \(b_k\max(0,1-M_j/M'')\). Let \(J_s\) be the maximum over \(k,j\) and \(1\le a\le\min(s,3-j)\) (`path_loss`). For each path from a five \(z\) with \(s\) sixes, through a low \(w\), to a Q root, the cost after division by \(2Z\) is at most \(\overline P\,J_s(9/8)(9/5)^3/10\). We charge it to \(z\), which is in a `V` category. There are at most three Q roots per low exit of \(z\). Clique members and diamond tips have a single outside neighbor and incur nothing. The guest of `Vx` has at most \(\min(2,4-s)\) low exits. All other uses of vacancy bounds in [P, §§4–5] already allowed sixes, or used only that a remaining neighbor is vacant with probability at least \(1/2\).

## 5. Rows at a six

Let \(x\) be a six with \(r\ge1\) five-neighbors, \(n_6\) six-neighbors and \(6-r-n_6\) low neighbors, with budget \(F_{r,n_6}(\mu)\). Fix the exterior of \(N[x]\). As in [P, §7] a neighbor is active if it can occur together with \(x\) when the other neighbors are absent. A five is active exactly when it sees no selected exterior vertex. A six is active when it sees at most one and can be added.

Let \(m\ge\max(0,K_c,K_c+A_c)\) and \(k\ge K_c-B_c\) for all categories. Require \(F_{r,n_6}\ge r\,m\).

* **Discarded configurations.** They have \(x\) absent. Then \(\rho_{vx}\le m\), so their contribution \(2F-2\sum\rho\ge0\) can be dropped. This covers configurations with an inactive neighbor and those with two or more hits to the selected exterior in which \(x\) cannot be added.
* **Two open sixes with \(x\).** Each allowed nonadjacent pair contributes at least \(2\mu^2(F-rm)+2\mu^4(F-rk)-2\mu^3\). The sum is affine in their number, so zero and all candidate pairs suffice. Here \(x\) has degree 2, so no \(C\) term occurs.
* **All other configurations.** They are enumerated for every graph on at most six active vertices and every coloring by free six, open six and free five. For an active five \(v\), let \(z,X,\alpha,\gamma_0,\gamma_1\) be the generating polynomials of all configurations, those containing \(x\), and those in which the \(A,C_0,C_1\) indicators hold. Its receipt is \(Kz-BX+A\alpha+C_0\gamma_0+C_1\gamma_1\). An inactive five sees another selected vertex and receives \(Kz-BX\).

The category of each adjacent five is unknown at \(x\). For each five and each Bernstein index separately we subtract the maximum over all 55 categories. This is at least the coefficient for the true assignment. The result is
\[
2Fz-N-2\sum_{\text{active}}\max_c(\cdot)-2(r-r')\max_c(Kz-BX)+\min(0,\text{pairs}\cdot\text{pair term})\ge0
\]
for all 40303 local types and every compatible \((r,n_6)\).

All coordinates multiplying the class values are nonnegative Bernstein coefficients, so categories dominated in every component are dropped first. `packed_maximum` then computes the remaining inner products in fixed-width fields of one integer, after checking that no field can overflow.

A six without five-neighbors keeps the bound \(B(j)\) from [P, §7]. A low–six edge costs at most \(11/1000\) as before.

## 6. Exact verification and conclusion

On each of 16 bins all multipliers are linear with integer endpoints over \(10^{11}\). Rows at fives have degree at most 5, so 7 Bernstein coefficients after interpolation. Rows at sixes have degree 6, so 8 coefficients. All are nonnegative:

| Family | Rows per bin | Coefficients |
|---|---:|---:|
| Fives in [P] | 6380 | 714560 |
| Fives whose neighbors share a six | 867 | 97104 |
| Fives that see a six (3165 ordinary, 34 diamond, 219 fan, 1161 clique, 1453 port) | 6032 | 675584 |
| Sixes with fives (all compatible counts) | 45026 | 5763328 |
| Sixes in [P] | 19169 | 2146928 |

Summing all rows over the graph and dividing by \(2Z\) bounds \(\sum_vF_v\) by the budgets plus charges. After integration, including charges, the largest bound for the new five categories is below \(0.17016\). For a six it is at most \(549488637053/3200000000000<0.17172\) per unit of surplus. The maximum over all categories is still the old constant \(B\), at `Uq11`. This proves the theorem, given
\[
B<\tfrac{17319194}{10^8}<\sum_{j=0}^{7}\tfrac1{2(2j+1)3^{2j+1}}<\tfrac{\log 2}4 .
\]

**Independent checks.** `oracle` takes 19 connected graphs with at least four 5–6 edges, lists all samples and rebuilds the local rows from the definition of \(A\), \(\rho\), the edge potentials and the clique shares. Every rebuilt row must occur in the enumeration. It also evaluates the six inequalities on the actual neighborhoods, and tests \(D_4^4<2^Si^4\). It does not rebuild the insertion laws, low-port laws or marked triangles, which rest on the arguments in [P, §§2–5] and Section 3. During development this oracle was run without the intermediate occupancy counts of Section 3 and reported them missing. Fifteen planted seam faults and 23 inherited ones are rejected, including removal of all transfers.

The multipliers came from a floating-point linear program. No solver output is trusted: the verifier uses only Python integers and `Fraction`, the standard library and `cert_456_full.json`.

## 7. Scope

* **Closed:** the inequality \(\Phi\le1\) on all graphs with degrees 4, 5, 6 and no \(K_6\) component. This includes the statement named as the one open lemma in `taletskii_k4/connected_k4/CONNECTED_K4_FINDINGS.md`.
* **Not closed:** the reduction from connected graphs of average degree at most 4 to these cores. The cited note checks that certain vertex weights \(w(d)\) are negative for \(d\le3\) and \(d\ge7\). This settles graphs whose total weight is negative. It does not remove such vertices from a graph that also has fives and sixes. No proof of that step was found in the material available here, so the word "reduces" in that note is not supported. A full proof needs a bound with negative surplus at degrees 1 to 3 and rows for edges to degree at least 7.
* **Exponent:** the graph with \(D_4=1732,\ i=86,\ S=24\) still rules out the exponent \(|V|/4\).

## 8. Why-Peel

1. *Why did the seam resist?* The five bound fails by itself next to a six that is attached to a whole clique.
2. *Why did a flat discharge fail?* A constant rate ignores whether \(v\) can still be added. The five needs budget when it can be inserted, and the six has it to spare in other states.
3. *Why did state-dependent rates first fail at `Vo4_3`?* Several neighborhood shapes shared one budget. Splitting them by isomorphism type removed the obstruction.
4. *Why does this not finish the conjecture?* Surplus is nonnegative on degrees 4 to 6, while average degree at most 4 forces a deficit elsewhere. The next object is an edge potential between fives or sixes and vertices of degree at most 3.

## Reproduction

```sh
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
sha256sum -c SHA256SUMS
python3 -I -B verify_taletskii_456_full.py
python3 -I -O -B verify_taletskii_456_full.py
python3 -I -B -W error verify_taletskii_456_full.py
```
