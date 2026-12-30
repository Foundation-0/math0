# Fang-Huang Question 7.1 has a negative answer

**A connected vertex-transitive target can beat the fixed-copy density.** On 14 vertices take the complement of the heptagonal prism. It has 70 edges. For every \(n\ge14\) the construction below gives density

\[
 \frac{2\,390\,480}{2^{91}}
 =\frac{149\,405}{131\,072}\,2^{-70}>2^{-70}.
\]

**Priority N0.** The prism construction and the claimed infinite family were already in the body of [issue 3644](https://github.com/1337isnot1337/solved-conjectures/issues/3644) when retrieved. This report proves the claim independently. **N1_provisional** applies to the refinements below, in particular the four-extra-coordinate upper bound for regular targets and the spectral obstruction.

No priority is claimed for the negative answer. The [source record](PRIOR_ART.md) and [claim specification](CLAIMS_SPEC.md) give the original question, references and exact scope.

The failed implication is sufficiency of vertex transitivity. The converse for connected graphs and the all-orders question for \(C_4\) remain unresolved here. No exact optimum above the fixed-copy value is claimed.

## 1. Definitions and the lifting argument

Let \(H\) be a finite simple graph on \(h\) vertices with \(k\) edges. A family on the labeled vertices \([n]\) is \(H\)-intersecting if for **every** pair, including equal members, the intersection of the edge sets contains a subgraph isomorphic to \(H\). Extra edges may be present. Each pair can use its own injection.

Write \(D_n(H)\) for the largest density under the uniform measure on all \(2^{\binom n2}\) graphs. For \(n\ge h\), requiring one fixed copy gives \(D_n(H)\ge2^{-k}\). The question concerns connected \(H\) and equality for every such \(n\).

Fix a set of \(s\) edge coordinates, with associated host graph \(G\). Prescribe a family of allowed patterns, leaving all other coordinates free. Each pattern has \(2^{\binom n2-s}\) extensions. The density is the number of patterns divided by \(2^s\), and the family works exactly when the patterns themselves work, by setting every outside edge absent for necessity.

Isolates can be supplied from the ambient vertex set. This proves monotonicity in \(n\) and lifts any strict finite improvement to all larger orders.

We frequently list the edges **omitted** by a pattern. If the two omissions are \(A,B\), the common edges are \(G-(A\cup B)\). For \(s=k+d\) a strict improvement needs more than \(2^d\) omissions. For \(G=K_h\), the condition is precisely that \(A\cup B\) embeds into \(\overline H\) by a permutation. This last equivalence uses equal orders and non-induced containment.

## 2. The counterexample and its extensions

### A. Complements of prisms

Let \(L_m=C_m\square K_2\), two circular rails with corresponding vertices joined by rungs. For \(m\ge7\) set \(H_m=\overline{L_m}\). Simultaneous rotations and exchange of the rails are transitive and preserve complements. Each vertex of \(H_m\) has degree \(2m-4\), so a component would need at least \(2m-3\) vertices. Two such components cannot fit. Also \(e(H_m)=\binom{2m}{2}-3m\).

On a fixed set of \(2m\) vertices allow **all complements of matchings**, including the empty matching. A union of two matchings has maximum degree two. A shared edge forms an isolated edge component. The remaining nontrivial components alternate in color, so they are paths or even cycles of length at least four. Include isolated vertices as one-vertex paths.

For every cycle on \(2a\) vertices, reserve a fresh interval of \(a\) consecutive columns of the ladder obtained by cutting the two rail wraparounds. Travel forward on the top rail, across the last rung, backward on the bottom rail, and up the first rung. These cycles occupy disjoint intervals placed consecutively from one end.

If columns remain, traverse their top rail in order, cross at the end and return on the bottom rail. Splitting this path into the required vertex lengths embeds all remaining paths, including isolates. With no remaining columns there is nothing left to embed. Thus the union embeds into \(L_m\). Taking complements proves the pair condition.

Let \(I_j\) count matchings on \(j\) labeled vertices. A fixed vertex is free or has \(j-1\) choices of partner, so

\[
 I_0=I_1=1,\qquad I_j=I_{j-1}+(j-1)I_{j-2},\qquad
 I_j=\sum_{a=0}^{\lfloor j/2\rfloor}\frac{j!}{(j-2a)!\,2^a a!}.
\]

The last count orders the paired vertices and removes the orders of pairs and their endpoints. At \(m=7\), \(I_{14}=2\,390\,480>2^{21}=2\,097\,152\). If \(m\ge7\), then \(I_{2m+2}>(2m+1)I_{2m}>8I_{2m}\). Consequently \(I_{2m}>2^{3m}\) throughout. The density is \(I_{2m}2^{-\binom{2m}{2}}>2^{-e(H_m)}\) at every \(n\ge2m\). This completes a self-contained disproof without a computer.

### B. Orders, sparsity and size of the gap

More generally, on \(s\) vertices let \(D\) contain every disjoint packing of even cycles of length at least four together with one path on all leftover vertices, permitting an empty path. This is necessary and sufficient for all unions of two matchings to embed. Necessity follows by alternating colors on the cycles and path. For sufficiency split the path as above.

The construction beats the benchmark for \(\overline D\) exactly when \(I_s>2^{e(D)}\).

The square \(C_s^2\) joins vertices of cyclic distance one or two. It has \(2s\) edges for \(s\ge5\). A segment of \(b\ge4\) consecutive vertices supports a cycle by visiting the even local indices in increasing order and the odd ones in decreasing order, then closing. Every step has length one or two. Allocate consecutive segments and use the remaining ordinary path.

The complement is vertex-transitive by rotations and connected for every \(s\ge9\) by its degree \(s-5\). The recurrence gives

\[
 I_{32}=22\,481\,059\,424\,730\,751\,232>4^{32},\qquad
 I_{33}=139\,813\,029\,266\,338\,603\,264>4^{33}.
\]

Since \(I_{s+2}>(s+1)I_s\), the strict comparison holds for all \(s\ge32\). This includes every prime order at least 37.

**Sharp orders for the full matching construction.** For \(s\ge5\) an admissible \(D\) contains a Hamilton path and a four-cycle. If its complement is transitive then \(D\) is regular. Degree two would force the connected graph \(D=C_s\), which has no four-cycle. Thus degree is at least three, and at odd order at least four.

The recurrence gives \(I_{2j}\le8^j\) for \(1\le j\le6\), and \(I_s\le4^s\) for \(1\le s\le31\). For \(s=4\) a four-cycle requires at least four edges and \(I_4=10\). At \(s=2,3\) a transitive \(D\) containing the spanning path must be complete, and order one gives equality. Thus **14 even and 33 odd** are the least possible orders in this construction. Other types of junta may behave differently.

**Bounded degree.** For any \(a\ge3\) put a copy of \(H_7\) at every vertex of \(C_a\) and put all \(14^2\) edges between each pair of consecutive blocks. The resulting graph is connected, transitive by block rotations and independent internal automorphisms, and 38-regular on \(14a\) vertices. The triangle base \(a=3\) already gives a connected 38-regular vertex-transitive target.

Require all interblock edges of this target and use the independent matching construction within each block. The internal embeddings are compatible because all required links between blocks are complete. For every \(n\ge14a\) the density divided by the fixed-copy value is

\[
 \left(\frac{149405}{131072}\right)^a.
\]

This gives an unbounded multiplicative gap at fixed degree. The same product reasoning works over any connected transitive base with complete links along its edges.

## 3. Exact upper bounds in restricted regimes

### C. The spanning problem for sparse complements

Take \(n=h\) and \(D=\overline H\). Each omitted graph \(A\) has a parity vector recording its odd-degree vertices. There are at most \(2^{h-1}\) vectors by the handshake lemma. For two equal vectors the symmetric difference is an even-degree subgraph of \(A\cup B\), hence embeds into \(D\).

* If \(D\) is a tree, this forces \(A=B\). The bound \(2^{h-1}=2^{e(D)}\) is sharp.
* If \(D\) is connected with a unique cycle of odd length, a nonempty such difference must be precisely that cycle. Each pair of distinct omissions of equal vector therefore has opposite edge-count parity. A class has size at most two, giving \(2^h=2^{e(D)}\).

* If \(D=C_h\), distinct members in one class have symmetric difference a spanning cycle. Since the whole union embeds in that cycle, the members are edge-disjoint. If all classes have size at most two we are done. Otherwise take three in one class. At any vertex their degrees have pairwise sums two, so each degree is one. They are three pairwise disjoint perfect matchings in the edge sense.

  Every other omission must also be a matching, since at a vertex of degree two it would have to include each of the three different matching edges to avoid a union of degree three. For matchings the parity vector is the support. A proper support permits at most one matching in the family because a difference on that support cannot span. The full support permits at most \(h-1\) pairwise edge-disjoint matchings.

  The resulting bound \(2^{h-1}-1+(h-1)\le2^h\) suffices.

The fixed-copy family realizes each bound. For example this gives the exact spanning optimum for \(C_5\), for the triangular prism, and for every graph whose complement is a spanning tree, including nontransitive examples. Extending a lower bound by a junta does not extend these upper bounds.

### D. A bound for all regular targets on few coordinates

**Theorem.** Suppose \(H\) is \(r\)-regular, \(r\ge2\). Every \(H\)-intersecting junta on at most \(e(H)+4\) edge coordinates has density at most \(2^{-e(H)}\), with no restriction on the number of host vertices.

The proof reduces to a small finite computation. Project away every host edge in no copy of \(H\) in the host. Every common copy survives, and projection cannot lower density because the fibers have bounded size. Discard unused isolated vertices. If the family is nonempty the remaining host \(G\) contains \(H\) and has minimum degree at least \(r\). Write

\[
 |V(G)|=h+p,\quad e(G)=k+d,\quad b_i=\deg_G(i)-r\ge0,\qquad
 \sum_i b_i=2d-rp.
\]

For each pair of omissions there is a containing deletion set \(M\) of size \(d\), the complement in \(G\) of a witnessing copy. For some \(p\)-set \(U\) of unused vertices,

\[
 \deg_M(i)=b_i+r\,\mathbf 1_{i\in U}. \tag{1}
\]

In particular \(b_i\le d\), \(p\le d\), and \(d\ge r\) if \(p>0\). For \(d=0,1\) any pair has union size at most \(d\), giving at most \(2^d\) members. Assume \(2\le d\le4\). If \(p\ge2\) and \(r\ge3\), deleting edges incident to even two unused vertices costs at least \(2r-1>4\), impossible.

Call a vertex low if \(b_i=0\), and exposed if it is incident to some member's omitted edge. Any low vertex touched by \(M\) must be unused, in which case all its incident edges are in \(M\). Thus whole connected components of the graph induced by low vertices are unused as soon as one of their vertices is touched. In particular each pair of members can touch at most \(p\) low vertices in total.

**Reduction of low vertices.** Except for a case bounded directly below, there are at most \(p\) exposed low vertices in the entire family.

* This holds immediately for \(p=0,1\). For \(p\ge2\) we have \(r=2\).
* If \(p=4\) then \(d=4\) and all vertices are low. The four unused vertices form a union of whole cycles, necessarily a single four-cycle. Two different exposed components could not occur together in one completion.

* For \(p=3\), deleting all edges incident to \(U\) costs \(\sum_{i\in U}\deg_G(i)-e(G[U])\le4\). If all are low then \(G[U]\) has at least two edges, so is connected. Otherwise exactly one has degree three and the three form a triangle. The two low vertices are adjacent. In both cases all unused low vertices belong to one component, and two different exposed low components are impossible.

* Suppose \(p=2\) and more than two low vertices are exposed. No member can touch two, since pairing it with one touching a third would be impossible. Each exposed low component must be a singleton, since completing a touch on a component of size two would preclude exposure elsewhere.

  Exposed lows are therefore singleton low components, hence pairwise non-adjacent, and every two of them are touched by distinct members, since no member touches two. Each such vertex therefore has two high neighbors. A pair touching different exposed low vertices \(x,y\) forces precisely their four incident edges to be deleted, so \(d=4\). On the high vertices (1) says \(b=\mathbf 1_{N(x)}+\mathbf 1_{N(y)}\).

  With at least three exposed lows, comparison of pairs shows all these neighborhoods are identical. There are exactly two high vertices, both of degree four. No completion touching an exposed low can omit a high vertex, since the cost is at least \(2+4-1=5\). Consequently no member can omit a high-high edge, by pairing with a member touching an exposed low.

  Each nonempty omission is a nonempty subset of the two edges of one of at most four exposed lows. This gives at most \(1+4\cdot3=13<16\) members.

In all remaining cases keep the positive entries of \(b\) and exactly \(p\) zero slots, padding if necessary. Permanently label all exposed low vertices among the slots. In each completion, any other unused low vertices can be put into slots still available for that completion, even if those labels refer to vertices exposed by other pairs.

This works because **only unused lows have positive degree in the completion**: a borrowed slot's original vertex has \(\deg_M=0\) in that completion. There are no collisions with the low vertices touched by the current pair. Thus all members retain fixed labels, and every pair union is contained in a simple \(d\)-edge graph satisfying (1) on this reduced set.

We can allow all such graphs regardless of adjacency in \(G\).

**Finite step.** Partition \(2d-rp\) into positive parts at most \(d\), append \(p\) zeros, then try all \(p\)-subsets in (1). For \(p=0\) use \(r=0\) as an unused digit. The number of vertices is at most \(2d\le8\). Collect all graphs with the prescribed degrees as masks. The next table gives every nonempty case, grouped by parameters. Each item counts masks for one partition.

| \(d\) | \(r,p\) | Mask counts |
|---|---|---|
| 2 | 0,0 | 1, 3 |
| 2 | 2,1 | 1 |
| 3 | 0,0 | 1, 1, 2, 6, 15 |
| 3 | 2,1 | 1, 2, 10 |
| 3 | 2,2 | 1, 2 |
| 3 | 2,3 | 1 |
| 3 | 3,1 | 1 |
| 4 | 0,0 | 1, 1, 3, 3, 7, 10, 18, 45, 105 |
| 4 | 2,1 | 1, 3, 3, 9, 31, 105 |
| 4 | 2,2 | 1, 3, 11, 42 |
| 4 | 2,3 | 3, 13 |
| 4 | 2,4 | 3 |
| 4 | 3,1 | 1, 3, 15 |
| 4 | 4,1 | 1 |

For each row item form vertices from the distinct proper subsets of the masks. Connect two when their union lies in a common mask. A full mask in a family forces all members to be its subsets, hence can be dropped when searching for a strict improvement. A larger family exists in this relaxation exactly if the graph has a clique of size \(2^d+1\).

A reproducible decision recursion takes a candidate set \(P\) and needed size \(z\). Accept for \(z=0\), reject if \(|P|<z\), otherwise choose \(v\in P\) and take the disjunction of the tests on \((P\setminus\{v\},z)\) and \((P\cap N(v),z-1)\). This exhausts the possibilities. The two programs independently accelerate this decision as described in §6.

**All 41 decisions are negative.** One mask always supplies \(2^d\) compatible subsets if full masks are restored. This finishes the computer-assisted upper bound.

## 4. Attacking the converse

### E. Interchangeable attachment vertices

Let \(F\) have two distinct vertices \(u,v\) interchanged by an automorphism, allowing \(F\) to consist of the two isolated vertices. Form \(H\) by adding \(t\ge1\) new vertices adjacent to both \(u,v\), and one new leaf adjacent only to \(u\). No other new edges are required. Then for all \(n\ge |V(H)|+2\),

\[
 D_n(H)\ \ge\ \frac{5t+12}{16}\,2^{-e(H)}\ >\ 2^{-e(H)}.
\]

Require all edges of \(F\). Use \(t+2\) fresh vertices with two possible edges each to the anchors, called rows, and a single extra edge from \(u\) to another fresh vertex. If this extra edge is present, allow deletions in at most one row. If it is absent, allow at most one deletion among all rows.

Any intersection has at least \(t\) intact rows. If both members contain the extra edge, these rows and the extra edge suffice. Otherwise at most three row edges in total are lost, so at least \(2t+1\) row edges remain. Choose \(t\) intact rows. A further edge joins another vertex to one of the anchors. Interchanging the anchors in the embedding if necessary supplies the leaf.

The two cases contribute \(1+3(t+2)\) and \(1+2(t+2)\) patterns on \(2t+5\) coordinates. Since the target adds \(2t+1\) edges, the ratio follows.

For \(t=1\) the two isolated anchors give \(P_4\), recovering the known \(17/128\). An anchor edge gives the paw with \(17/256>1/16\). Taking the anchors as the endpoints of a path of length \(\ell-2\) gives **every cycle of length \(\ell\ge3\) with one pendant edge**. These connected examples are nonregular.

More generally any target with two leaves at the same parent can replace those two required edges by a three-of-four star, multiplying the density by \(5/4\) with two extra vertices. On disjoint components a strict improvement persists by fixing all the other components on fresh vertices.

**Why two or three overlapping generators alone cannot suffice.** We may close a family upward. With one or two minimal members a common copy is forced. With three minimal members \(A,B,C\), let their triple intersection have size \(b\). If \(b\ge k\) the size bound is immediate. Otherwise write \(s=k-b\). Each pair intersection outside the triple contains at least \(s\) edges.

These three regions are disjoint, and each member of the upward family contains the triple and at least two fixed \(s\)-sets, one from each of two regions. With \(x=2^{-s}\le1/2\) its density is bounded by

\[
 2^{-b}(3x^2-2x^3)\le 2^{-b}x=2^{-k}
\]

because \(1-3x+2x^2=(1-x)(1-2x)\ge0\). This explains a limitation of perturbations formed from just a few upward cones. It proves no converse based on automorphism orbits.

### F. A barrier to the direct Fourier approach

This section restricts a proof method for the diamond and related targets. It is independent of the counterexample.

Let \(E=E(K_n)\) and let \(\widehat f(T)=2^{-|E|}\sum_S f(S)(-1)^{|S\cap T|}\). Consider a real function satisfying

1. \(\widehat f(T)=0\) whenever \(T\) contains \(H\).
2. \(f(\varnothing)=2^k-1\).
3. \(g(S)=(-1)^{|S|} f(S)\ge-1\) for all \(S\).

Such a function would suffice. The matrix with entries \(\widehat f(E\setminus(A\triangle B))\) vanishes on pairs within an intersecting family. Acting on the character \((-1)^{|S\cap A|}\), substitution of \(T=E\setminus(A\triangle B)\) and inversion give eigenvalue \(g(S)\). Character orthogonality follows by pairing inputs that differ on one coordinate of a nonempty character.

For the family indicator of mean \(\mu\), the squared coefficients sum to \(\mu\), with constant term contributing \(\mu^2\). Its normalized quadratic form is therefore \(0\ge(2^k-1)\mu^2-(\mu-\mu^2)\), as desired. Condition 3 is even weaker than an absolute bound of one away from the empty set.

**Obstruction.** Let \(J\) be edge-transitive, choose an edge \(e\), and put \(H=J-e\). If \(H\) contains a four-cycle, no such \(f\) exists for \(n\ge |V(J)|+2\). In particular this applies to every \(K_t-e\) for \(t\ge4\).

To prove it, put \(w(S)=1+g(S)\). This is nonnegative, with \(w(\varnothing)=2^k\). For any copy \(L\) of \(H\) and any \(Y\),

\[
 \sum_{X\subseteq L} w(Y\triangle X)=2^k. \tag{2}
\]

Indeed, expand \(f\) in characters, multiply by the parity character and sum. Each frequency \(T\) cancels on any edge of \(L\setminus T\), and if there is none its coefficient is zero. The constant one in \(w\) supplies the entire sum.

Call \(Y\) saturated if \(w(Y)=2^k\). By (2), every other point in any such face through \(Y\) has weight zero. If \(Q\) is a copy of \(J\), every proper edge subset of \(Q\) lies in a copy of \(H\) by edge transitivity. Thus for saturated \(Y\), all \(Y\triangle X\) for nonempty proper \(X\subset Q\) have weight zero. Use (2) with \(L=Q-\{a\}\) through \(Y\triangle\{a\}\) for one \(a\in Q\).

The only possible nonzero point is \(Y\triangle Q\). It too is saturated.

Fix all vertices of \(J\) except the endpoints of \(e\). For one endpoint use either \(u_0,u_1\), and for the other use either \(v_0,v_1\), all four distinct and fresh. The symmetric difference of the four resulting copies of \(J\) consists of the four edges \(u_i v_j\). All other edges occur twice or four times. Starting at the empty set and toggling these copies makes this four-cycle saturated.

It must also have weight zero by (2) at the empty set, because it embeds in \(H\). This contradiction proves the obstruction.

For the six-vertex diamond test, both programs check all five-coordinate character sums on a six-edge clique, the transform of the forced local values, the 62 zero displacements and the four successive toggles. The general propagation argument is by hand. This excludes this particular normalized agreement-matrix certificate.

Other upper-bound techniques and the actual all-orders optimum for the diamond remain undecided here.

## 5. The finite search and its limits

### G. Scope and reproducible results

For every isolate-free target with one to six edges and at most eight vertices we considered **every** host with at most eight nonisolated vertices and \(d=2,3,4\) more edges than the target, up to isomorphism and containing a target copy. Cases \(d\le1\) are immediate. On each host we solved the strict-improvement decision over all pattern families, including nonsymmetric ones.

This includes thresholds, weighted thresholds and arbitrary perturbations on those coordinates. It does not exhaust the entire edge cube of every eight-vertex host when its size exceeds the coordinate bound.

| Host order | Target and host pairs | Strict improvements | Orbit tests | Orbit improvements |
|---|---:|---:|---:|---:|
| 3 | 1 | 0 | 1 | 0 |
| 4 | 21 | 0 | 19 | 0 |
| 5 | 207 | 4 | 149 | 4 |
| 6 | 2,105 | 39 | 1,224 | 34 |
| 7 | 11,698 | 125 | 6,011 | 102 |
| 8 | 33,100 | 471 | 17,508 | 423 |
| **Total** | **47,132** | **639** | **24,912** | **563** |

For a given pair take as masks the complements inside the host of all copies of the target. Apply the clique decision of §3. This works for nonregular as well as regular targets because these masks are actual copy complements. When there is more than one copy and a vertex transposition inducing a nonidentity permutation of the host edges, we additionally use the first such swap in lexicographic order.

Merge omissions into its orbits, discard internally incompatible orbits, require all cross pairs to be compatible, and weight each orbit by its size. This is an extra restricted search. Its choice of swap depends on the representative. The unrestricted results do not.

| Target edges | Types of order at most 8 | Types with a strict witness in this search | Additional types of order 9-12 with separate witnesses |
|---|---:|---:|---:|
| 1 | 1 | 0 | 0 |
| 2 | 2 | 2 | 0 |
| 3 | 5 | 3 | 0 |
| 4 | 11 | 7 | 0 |
| 5 | 24 | 9 | 2 |
| 6 | 56 | 10 | 12 |
| **Total** | **99** | **31** | **14** |

The 14 additional targets all have a two-edge path component or at least two isolated edge components. Fix the rest and require three of four star edges or three of four disjoint edges, respectively, on fresh vertices. This yields \(5/4\) times the benchmark. Their exact lists and hosts appear in [witnesses.json](witnesses.json).

There are no larger isolate-free targets through six edges, as each edge supplies at most two vertices. Thus 45 of the 113 types have certified improvements in these tests. The negative rows of the finite search do not establish global optimality.

The vertex-transitive types through six edges are the matchings \(tK_2\), \(1\le t\le6\), \(K_3,C_4,C_5,C_6,2K_3,K_4\). Indeed all components must be isomorphic and regular. Degree two gives cycles, degree three requires at least four vertices and six edges, and higher degree exceeds the budget. In particular the only **connected** options are \(K_2,K_3,C_4,C_5,C_6,K_4\).

The single-edge bound follows by pairing complements. The triangle and \(K_4\) optima are prior theorems. Section 3 rules out improvements within four extra coordinates for all the degree-at-least-two cases, including \(2K_3\), the triangular prism, \(K_{3,3}\), the cube and Petersen graph.

The search also found no improvement in its box for the diamond, \(K_{2,3}\), \(K_3\sqcup K_2\) or the rigid graph with edges \(02,14,25,34,35,45\). The last is a triangle with pendant paths of lengths one and two at different vertices. These examples illustrate why asymmetry alone is an unreliable search heuristic.

### The matching and threshold controls

For \(2K_2\), taking at least three edges of \(K_4\) admits complementary triples. Taking at least four admits pairs with just two adjacent common edges, by splitting the remaining four edges into two pairs. Thresholds five and six work because any four edges on those vertices contain a matching of size two. The four family counts are \(42,22,7,1\) out of 64, so none works at a density above \(1/4\).

In fact the bounded census rules out **all** six-coordinate families on those four vertices at a strict advantage.

On seven vertices use a five-cycle and a disjoint edge. When the edge is present require at least three cycle edges. Otherwise require the whole cycle. Two members using the disjoint edge share a cycle edge. In the other cases at least three cycle edges are common, which contain a matching of size two. This gives \((16+1)/64>1/4\). On eight vertices take at least three of four disjoint edges, giving \(5/16\).

Both lift. The target is disconnected.

For a target \(tB\) of disjoint isomorphic components take \(t+2j\) vertex-disjoint candidate copies of \(B\) and require \(t+j\) complete ones. One can also use \(t=1, B=H\) for any graph. Two success sets overlap on at least \(t\) whole blocks. With \(q=p^{e(B)}\), the measure divided by \(p^{t e(B)}\) equals

\[
 q^{-t}\sum_{i=t+j}^{t+2j}\binom{t+2j}{i}q^i(1-q)^{t+2j-i}.
\]

For \(j=1\) this is \(q(t+2-(t+1)q)\), strictly above one exactly when \((t+1)q>1\) for \(0<q<1\). Hence \(tK_r\) wins by this method for \(t\ge 2^{\binom r2}\) at uniform measure, with at least \((t+2)r\) vertices. For \(2K_3\) the three tested ratios at \(p=1/2\) are \(29/64,389/2048,20637/262144\). The 25 graph panels give all rational values for \(p=1/4,1/2,3/4\) and \(j=1,2,3\).

These complete-intersection thresholds test one specific structured class. Bias above \(1/2\) cannot be substituted for uniform density.

For fixed \(t\) the matching thresholds on \(t+2j\) disjoint edges tend to \(1/2\) as \(j\) tends to infinity. Indeed by symmetry their difference from half is bounded by a fixed number of central binomial masses, and \(\binom{2j}{j}/4^j=\prod_{i=1}^j(1-1/(2i))\) tends to zero by divergence of the harmonic series. The largest mass cannot increase on further fair coin flips, by averaging.

Complement pairing gives the matching asymptotic upper bound. This independently explains the failure of the disconnected matching examples.

## 6. Evidence and reproducibility

**Hand proofs** cover lifting, the unbounded prism and square families, least orders within the full matching construction, products, parity arguments, the regular-target reduction, anchor and threshold constructions, three-generator bound, and Fourier obstruction. The principal disproof is independent of the enumeration. The finite part of the regular-target theorem and the bounded census are computer-assisted.

The literature results in the source record are cited separately.

**Finite checks** use integers and rational numbers. Both programs explicitly test 3,542 ordered pairs on the listed small hosts, including the diagonal. Coordinates outside those hosts are free. The threshold panels additionally check ordered pairs of block states. For the prism the programs exhaust ordered pairs **by exact equivalence classes**. They do not run a loop of several trillion iterations.

For clarity, distinguish components of a union by kind and number of vertices, with an isolated vertex counted as a path. Each path on at least two vertices has two automorphisms, each cycle of length \(b\) has \(2b\), and repeated components contribute factorials to the automorphism count. Dividing \(14!\) by those factors counts the labeled unions of each type.

To restore the two ordered matchings multiply by one for an isolate, three for an isolated edge (first, second or both), and two for every other alternating component. These cases exhaust all pairs without overlap. The sum over 243 types is \(I_{14}^2=5\,714\,394\,630\,400\). Embeddability depends only on the uncolored union, so one exact embedding per type proves the pair check for every ordered pair.

On the square, segment embeddings work independently for every component size. The second program also verifies the labeled recurrence through 32 vertices.

* [Audit A](verify_fh3644.py) uses integer adjacency and omission masks, enumerated injections on short hosts, rooted tree codes for the longer examples, explicit prism placements, vertex-permutation orbit counts and pivoted clique search. For a pivot \(v\), any maximal clique in the current pool must meet the pool outside its open neighborhood, since otherwise \(v\) could be added.

  For two orbits of an involution, testing one representative of the first against the entire second suffices by symmetry.

* [Audit B](independent_recheck.py) uses sets, neighbor-constrained injections and component automorphism counts. It recursively selects the component of the least remaining label and independently searches the prism for paths and cycles.

  For a specified set of \(b\) labels a path contributes \(b!\) ordered colorings and labelings when \(b\ge3\), a cycle contributes \((b-1)!\), and the two shorter path cases contribute one and three. Its clique search uses common-copy index sets and a coloring bound, since at most one vertex per independent color can occur, of weight at most the class maximum.

* Both verify catalogue completeness. For a permutation of the vertices, the coefficient of \(x^e\) in \(\prod_O(1+x^{|O|})\) over its orbits on unordered pairs counts the invariant \(e\)-edge graphs. Averaging counts unlabeled graphs by orbit-stabilizer. Subtract the count one vertex smaller to remove graphs with isolates.

  Audit A enumerates permutations, while B sums over cycle partitions, using \(\gcd(a,b)\) orbits of length \(\operatorname{lcm}(a,b)\) between distinct cycles and cyclic distances inside each cycle. Distinct graph invariants separate every listed representative, checked by each implementation with different invariants. Together with the counts this precludes duplicates and omissions.

  For small targets the fingerprints are checked for injectivity on the whole target catalogue before use.

* [Discovery code](explore_fh3644.py) grows hosts by edges and canonicalizes by degree refinement and permutations. Regeneration reproduced [survey.json](survey.json) byte for byte. [Mutation testing](mutate_fh3644.py) gave **185/185 kills in each checker**, with no survivors or crashes.

  Tests include tied densities, invalid common intersections, duplicate masks, wrong groups, counts, spectral data and altered rational values. These are selected data mutations.

* [R4](R4.json) records **9/9 passes** for both audits and the mutation harness, each under isolated, optimized and warnings-as-errors modes with bytecode disabled. All stderr streams are empty and each program's stdout is byte-identical across modes. See the [reproduction instructions](CLAIMS_SPEC.md).

## 7. Open boundary

The connected equivalence fails. Neither the spanning upper bounds nor the finite-coordinate theorem establishes \(P(H)\) at all orders for a connected nontransitive target. The Fourier obstruction is about the method only. The searches do not decide \(C_4\), the exact optimum of the prism example, or the smallest counterexample among arbitrary constructions.

A full classification is outside the conclusions of this report.
