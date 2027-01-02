# Diwan Question 2 at modulus five: certified order-eleven bound and structural theorems

## Certified result

**Theorem (order-eleven certificate).** Every nonempty finite simple graph of order at most **11** and minimum degree at least **6**, with arbitrary integer weights on vertices and edges, has a simple cycle of total weight divisible by five. Consequently, any smallest counterexample to Diwan Question 2 at $k=5$ has order $n \ge 12$.

**Scope.** The all-order Diwan Question 2 at $k=5$ remains **open**. This work proves the finite bound $n \ge 12$ together with the certified structural and connectivity theorems stated below. No claim is made about arbitrary order.

This study extends the earlier order-ten certificate and the all-order no-$K_{5,5}$ exclusion of [studies/circular_costas_and_diwan_k5](../circular_costas_and_diwan_k5/) by one order and by the additional structural results proved here. Diwan, *Cycles of weight divisible by k*, [arXiv:2407.01198, Question 2, p. 14](https://arxiv.org/pdf/2407.01198#page=14), asks whether $\delta(G)\ge k+1$ suffices for every integer weighting to have a cycle of weight divisible by $k$. Here $k=5$, so the degree threshold is $\delta(G)\ge 6$.

The graph is finite, nonempty, undirected and simple. A cycle has length at least three and no repeated vertices except the closing vertex. Every vertex and every edge on the cycle is counted exactly once, with no orientation signs. There is **no nonzero-label restriction**. Neither weighted degrees nor a connectivity hypothesis enter the question.

## 1. Conventions and the weight reduction

Write $b_v, a_{uv}$ for the original integer vertex and edge labels. Work modulo five with

$$
w_{uv} = a_{uv} + 3(b_u + b_v).
$$

Each cycle vertex contributes $6b_v = b_v$ modulo five. Conversely, choosing $b=0$ realizes any desired edge-weight vector $w$. Each edge vector has $5^n$ preimages over the field. This reduction is made once on the ambient graph. A path between $u,v$ then counts each internal vertex fully and each endpoint with coefficient $3$. For fixed ends this translates the original inclusive path spectrum by a constant. Two disjoint interiors combine with correct endpoint weights.

A **zero-free graph** admits at least one weighting with no zero cycle. When a weighting is fixed, every subgraph inherits zero-freeness. A **forcing** graph has no such weighting, so its presence even as a noninduced subgraph suffices. A subdivision also suffices, by summing each replacement path to get an edge label and lifting a cycle along internally disjoint paths.

For a specified weighted copy $B$, $P_{uv}(B)$ consists of all sums of simple $u,v$ paths in $B$, including the direct edge if present. An external path uses no edge of $B$ and has no internal vertex in $B$. Its sum must lie in

$$
D_{uv} = \mathbb F_5 \setminus (-P_{uv}).
$$

Indeed, each internal path with those ends gives a simple cycle with the external one. Several external paths with disjoint interiors and distinct endpoint pairs can be compressed to edges when their interiors also avoid $B$ and the new edges are absent from $B$. Every simple cycle in the compressed graph lifts.

## 2. The five-vertex separator (D1)

Let $S = \{0,\ldots,4\}$ span a $K_5$ in a zero-free graph $G$ with $\delta(G)\ge 6$, and suppose the copy extends to a $K_7 - e$ on $S \cup \{5,6\}$ with the edge $56$ possibly absent. Exhaustive enumeration over all scaled weight vectors on $K_6$ (990 scaled vectors in 11 classes) extended by a seventh vertex adjacent to all of $S$ yields **220 scaled** (880 unscaled) zero-free weightings of $K_7 - e$, falling into **8 orbits** under $S_5 \times S_2$ and scaling. In every one, $P_{56} = \mathbb F_5$.

**Separator lemma.** In a zero-free host, the two terminals $5,6$ of this copy cannot be joined in $G - S$. A simple joining path would be external, even if it were the edge $56$ itself. This excludes $K_7$ and gives $\kappa \le 5$ in every connected host containing the copy.

If terminal $6$ has an outside neighbor, take a component $B$ of $G - V(K_7 - e)$ adjacent to it. No vertex forming a full pair with $6$ can attach to $B$. Consequently $|N(B)| \le 7 - f_6$, where $f_6$ counts full pairs incident to terminal $6$. Removing that neighborhood separates $B$ from vertex $5$. Minimum degree six guarantees the outside neighbor since the terminal has internal degree five. The eight orbits give bounds $7 - f_6 \in \{5,5,5,5,5,5,2,3\}$.

**Induced deletion.** Choose a counterexample of minimum vertex count among all weightings and graphs satisfying the degree requirement. It is connected. Suppose a clique $S$ of size five has three distinct common neighbors $h_1,h_2,h_3$. A pair cannot be adjacent, as that makes $K_7$. The separation puts the three in distinct components $C_i$ of $G - S$. Delete all vertices of $C_3$ and take the induced graph on the rest. Every retained vertex outside $S$ loses no neighbor; each vertex in $S$ keeps four clique neighbors and both $h_1,h_2$, six distinct neighbors. The graph is nonempty, strictly smaller, simple and still zero-free, contradicting minimality.

**Corollary.** $K_5 \vee \overline{K}_3$ (eight vertices, 25 edges) is excluded from any minimum-order counterexample. The configuration alone admits a zero-free weighting; the exclusion is a minimum-order conclusion.

## 3. Bipartite separation at $K_{5,5}$ (D5)

Rows and columns name the two sides of a complete bipartite graph. Scale globally and permute each side independently. The finite class counts for zero-free weightings are:

| Rows $\times$ columns | 2×2 | 3×2 | 3×3 | 4×3 | 4×4 | 5×4 | 6×4 | 7×4 | 5×5 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Classes | 35 | 199 | 580 | 413 | 31 | 25 | 25 | 25 | 3 |

**The 25 classes persist for every $m \ge 5$ in $K_{4,m}$.** Among the five-row forms, 3 have all rows equal, 15 have multiplicities $4,1$, and 7 have $3,1,1$. Duplicating the unique majority gives precisely the six-row forms, and again the seven-row forms. In any larger matrix every five rows have the five-row property; only the majority can grow, with at most two exceptional rows. Conversely every simple cycle uses at most four rows, so four identical majority rows at level six already suffice to realize every cycle pattern after duplication.

For $K_{5,5}$ there are exactly **3** oriented zero-free forms; for $K_{5,5} - e$ there are **7**. A full-spectrum side means every pair on that side has all five internal residues. Among the seven punctured classes, classes 0, 4, 6 have a full-spectrum side and force graph separation; classes 1, 3, 5 admit simultaneous one-edge augmentations on both sides that disprove the ambient separation conclusion for the specified copy. Class 2 still forces separation by an external-path argument using the exceptional row and column.

**The actual split is four classes forcing graph separation, three admitting its failure.** Explicit proper supergraph witnesses exist, including a 26-edge graph on ten vertices with minimum degree **five** (class 5 plus edges $04$ of weight 0 and $59$ of weight 1) that violates separation without containing a spanning $K_{5,5}$.

**All-order exclusion.** A smallest counterexample at $\delta \ge 6$ contains no $K_{5,5}$, even as a noninduced subgraph. The replacement argument keeps $S$ and two hub components, erases edges within $S$, and puts a single weighted clique there. A cycle using clique edges lifts to the original graph through distinct ordinary hubs, giving the same weight; the case of four ordinary hubs forces total weight $2\sum a_s = 8 \not\equiv 0 \pmod 5$. The smaller graph is zero-free, contradicting minimum order.

## 4. External cycles and joins (D2, T2, T3)

**$K_4 \vee H$.** If $H$ is a forest, marking the four clique vertices and weighting each edge by the number of marked ends gives cycle sums $2t$, $1 \le t \le 4$, none divisible by five. Conversely, if $H$ contains a cycle with consecutive vertices $y,x,z$, the four clique vertices together with $x$ form $S = K_5$. Both $y,z$ are complete to it. Section 2 separates $y,z$ on deleting $S$, while the remainder of the chosen cycle joins them outside $S$. This proves: **$K_4 \vee H$ admits a zero-free weighting if and only if $H$ is a forest.**

**$\overline{K}_4 \vee H$.** Fix a $K_{4,6}$ with columns $L$ and rows $R$. For all 25 forms every one of the 15 row pairs has at least four residues. All 20 row triangles per class give no successful weighted extension. Among 45 two-edge matchings per class, only classes 0, 8, 9, 23, 24 admit any, and in the last four every feasible single row edge has weight zero. Compressing the arcs of a simple cycle in $G - L$ between consecutive visits to $R$ gives the all-order obstruction. It follows that **$\overline{K}_4 \vee H$ admits a zero-free weighting exactly when $|H| \le 5$ or $H$ is a forest.**

**General joins.** For arbitrary graphs $J, H$ with $4 \le a = |J| \le b = |H|$, **$J \vee H$ admits a zero-free weighting if and only if it has a feedback vertex set of size at most four.** The positive cases are exactly:

| Sizes | Condition |
|---|---|
| $4,4$ | At least one factor is a forest |
| $4,5$ | $H$ is a forest or $J$ is independent |
| $4,b\ge6$ | $H$ is a forest |
| $5,5$ | At least one factor is independent |
| $5,b\ge6$ | $H$ is independent |
| $a\ge6$ | None |

## 5. Eight-vertex complements and small cuts (D3, T4)

Consider $K_8 - F$ where $F$ has four edges. The 11 canonical isomorphism types of $F$ (up to isolated vertices) have masses summing to $\binom{28}{4} = 20{,}475$, proving completeness. Exactly **five force** a zero cycle under every weighting:

| $F$ | Missing edges | Mass | Result |
|---|---|---:|---|
| $4K_2$ | 01 23 45 67 | 105 | forces |
| $P_3 + 2K_2$ | 01 12 34 56 | 2,520 | forces |
| $2P_3$ | 01 12 34 45 | 2,520 | forces |
| $K_{1,3} + K_2$ | 01 02 03 45 | 1,680 | forces |
| $K_{1,4}$ | 01 02 03 04 | 280 | forces |

The five forcing types have total mass 7,105. Two additional forcing complements are also certified: $K_{1,3} + 2K_2$ (23 present edges) and $2K_{1,3}$ (22 present edges). A genuine eight-vertex 22-edge control is $2K_2 + C_4$ with omissions `01 23 45 56 67 47`; the word `0211110011111111111100` has cycle counts $(0, 696, 57, 168, 516)$.

The 22-edge obstruction with omissions `56 07 17 27 37 47` is $K_7$ with edge $56$ subdivided once. It forces by Section 2 and is **edge-minimal**: deleting a half-edge leaves $K_7 - e$ with a leaf, and deleting any other edge gives a subdivision of $K_7 - e$.

**Cut bounds.** Throughout, $G$ is zero-free with $\delta(G) \ge 6$. For a cut vertex $v$ with component $C$ of $G - v$, every vertex of $C$ has all neighbors in $C \cup \{v\}$, so $|C| \ge 6$. Equality forces $K_7$. At $|C| = 7$ the interior is $K_7$ minus a matching; the cases $m = 0,1,2,3$ missing interior edges reduce to $K_7$, a subdivided edge, the 23-edge $K_{1,3}+2K_2$ complement, and the $4K_2$ complement respectively, all forcing. Thus $|C| \ge 8$ and $n \ge 17$.

**Stronger cut theorem.** On 7, 8 or 9 vertices, if $a,b$ are adjacent and all other vertices have degree at least six, every weighting has a zero cycle. Exhaustive enumeration gives 10 distinct graphs at $n=8$ (85 raw decorations) and 69 at $n=9$ (296 raw); one contains $K_7$, the rest are rejected by the solver. For a cut vertex, each component of $G - v$ has **at least nine vertices**, giving $n \ge 19$. For a separating pair in a 2-connected host, each component has **at least eight vertices**, giving $n \ge 18$.

**Connectivity corollary.** Every counterexample is **2-connected through order 18** and **3-connected through order 17**. These are lower bounds, without any claim of attainment.

## 6. Full certification through order eleven (D4, T6)

At order $n \ge 7$ with $d = n - 7$, the complement $F$ has maximum degree at most $d$. Add missing edges in $F$ while respecting this cap, stopping at maximality. Every original counterexample restricts to one of the resulting spanning graphs. The vertices of $F$ with degree below $d$ must induce a clique; with $t$ such vertices, $t \le d$. Filtering by even total degree gives the maximal-complement profiles.

### All ten profiles at order 11

| Profile | Types | Labeled maximal mass | Zero-free survivors |
|---|---:|---:|---:|
| $(3,3,3,3)$ | 2 | 153,450 | 0 |
| $(2,2,2)$ | 6 | 3,193,575 | 0 |
| $(1,1)$ | 16 | 56,340,900 | 0 |
| $(2,3,3)$ | 35 | 474,566,400 | 0 |
| $(0,)$ | 60 | 731,088,666 | 0 |
| $(1,3)$ | 126 | 2,761,743,600 | 0 |
| $(2,2)$ | 154 | 2,979,900,000 | 0 |
| $()$ | 266 | 5,188,453,830 | 0 |
| $(2,)$ | 720 | 19,204,305,120 | 0 |
| $(3,3)$ | 1,131 | 31,506,454,980 | 0 |
| **All ten** | **2,516** | **62,906,200,521** | **0** |

The original five profiles (those also treated at order ten) account for 119 types and 1,265,342,991 labeled maximal graphs.

### Counts by order

| Order | Types of maximal complements | Labeled mass | Zero-free types |
|---:|---:|---:|---:|
| 7 | 1 | 1 | 0 |
| 8 | 1 | 105 | 0 |
| 9 | 9 | 78,319 | 0 |
| 10 | 71 | 64,971,795 | 0 |
| 11 | 2,516 | 62,906,200,521 | 0 |

No smaller simple nonempty graph has minimum degree six. Every zero-free graph of order at most 11 is 5-degenerate. Deleting vertices of degree at most five down to five vertices gives at most $5(n-5) + 10 = 5n - 15$ edges for $5 \le n \le 11$. Equality is attained by $K_4 \vee T_{n-4}$. Thus at 11 vertices **40 edges are attainable and 41 force**.

### Independent orbit counts

Two independent counting routes confirm every profile total. **Route 1** uses Burnside's lemma over the relabeling group preserving degree blocks, with fixed edge sets counted by selecting entire edge orbits under each permutation cycle type. **Route 2** generates all candidate complements by rows, pre-installing the low clique, and computes automorphism orders by equitable partition refinement with individualization and twin reduction. Both the number of distinct representatives and the sum $\sum n!/|\operatorname{Aut}(F)|$ must equal Route 1 for **each** profile individually.

For the full family of order-11 graphs with $\delta \ge 6$: **868,311 types** and **26,566,919,914,276 labeled graphs**. Among them **108,376 types** and **2,847,216,403,296 labeled graphs** have at least one universal vertex. These are counts of the whole families covered by monotonicity, distinct from the maximal masses.

### Independent weighted search

The solver uses an exterior of **three** vertices $x,y,z$ with $xy, yz$ present, optional $xz$, and every remaining vertex adjacent to at least one of them. The remaining induced graph $A$ is the core.

1. **Full-pair invariant.** Any two distinct vertices of $A$ have an external path through the connected triple. A zero-free host therefore has no full pair in $A$ or any smaller induced subgraph, justifying immediate rejection during construction.
2. **Core enumeration.** `viable` deletes one minimum-degree vertex, canonically orders the remainder, and reconstructs all weighted extensions. Each old weighted state is preserved. Scalar orbits are covered by fixing the first nonzero label to 1.
3. **Arm choices.** After some incident edges have labels $w_i$, entry $V_j$ is the union of $w_i + P_{ij}$ over their ends $i$. A new edge of label $x$ to $j$ is possible precisely when $-x \notin V_j$.
4. **Exterior consistency.** For each exterior vertex independently, enumerate all arms into $A$. Paths between two exterior vertices with nonempty interior in $A$ consist of the first arm, a core path, and the last arm. Enumerate $w_{xy}, w_{yz}$ and check their sum for $xz$; if the triangle is present, enumerate $w_{xz}$ too and exclude a zero triangle.
5. **Final cycle test.** `reject` searches full assignments at the largest exterior vertex of a possible cycle, enumerating every simple cycle touching the exterior. All core cycles were handled earlier. Every positive assignment is restored to the original labels and independently recounted by `witness`.

These tests are sufficient for a negative result because every hypothetical zero-free weighting, up to one scalar, survives every necessary filter and the final cycle test. Positive controls for orders 10 and 11 pass through the same solver.

## 7. Consequences

A minimum-order counterexample to Diwan Question 2 at $k=5$ has:

- order $n \ge 12$;
- minimum degree at least six;
- $\kappa \ge 3$ if $n \le 17$ and $\kappa \ge 2$ if $n \le 18$;
- no $K_{5,5}$ and no $K_5 \vee \overline{K}_3$, even as noninduced subgraphs;
- no $K_7$, no subdivided $K_7 - e$, none of the five forcing four-edge complements at order eight, neither additional forcing complement, no $\overline{K}_4 \vee C_m$ for $m \ge 6$, and no $K_4 \vee C_m$ for $m \ge 3$.

A copy of $K_7 - e$ has the five-vertex separator of Section 2. These statements allow extra edges in the host. The all-order question remains open.

## 8. Reproduction

The independent checker `verify_diwan_q2_k5_certified.py` is a standalone CPU-only Python program using integer operations, built-in data structures and standard-library combinatorics (`math.comb`, `math.factorial`, `math.gcd`, `math.prod` on integers only). It reads no input, imports no shipped code, and uses no stored graph catalog, third-party graph package or external solver. Checks raise exceptions and remain active under optimization. The source has zero `assert` statements, zero floating constants, zero floating conversions and zero true divisions.

```sh
cd studies/diwan_q2_k5_certified_order_11
tmp="$(mktemp -d)"
python3 -I -B       verify_diwan_q2_k5_certified.py > "$tmp/m1.out" 2> "$tmp/m1.err"
python3 -I -O -B    verify_diwan_q2_k5_certified.py > "$tmp/m2.out" 2> "$tmp/m2.err"
python3 -I -B -W error verify_diwan_q2_k5_certified.py > "$tmp/m3.out" 2> "$tmp/m3.err"
cmp "$tmp/m1.out" "$tmp/m2.out"
cmp "$tmp/m1.out" "$tmp/m3.out"
test ! -s "$tmp/m1.err" && test ! -s "$tmp/m2.err" && test ! -s "$tmp/m3.err"
sha256sum "$tmp/m1.out"
```

All three modes exit zero with empty stderr and byte-identical stdout ending in `PASS: all finite certificates, including all ten profiles at order 11`.
