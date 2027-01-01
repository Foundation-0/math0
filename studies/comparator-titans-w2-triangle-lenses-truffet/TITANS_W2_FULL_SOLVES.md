# Three exact comparator proofs

The source is [openai/math](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/ComparatorChallenges) at `a2bbc6fd79ca59f967fa6599169d1e688ca75185`. The line ranges below include the proof introducer and preserve the source whitespace. The three files are distinct, import only Mathlib, and pass the 40-file exclusion test.

The matching definitions live in a shared namespace in the first file. No excluded file is imported.

These are proofs of specific existing declarations with upstream solution modules. The mathematical arguments below are self-contained. The appendix targets the exact declarations. The stronger results in the prose include a smaller lens constant, a face correspondence without a nonemptiness hypothesis and the entire normalized optimum set of a family of tropical programs.

## 1. The tight triangle face

`lean/ComparatorChallenges/TriangleFace.lean:169-184` in `OAI.TriangleFace198`.

```lean
theorem triangle_expansion_face {V : Type uV} {E : Type uE}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : LooplessGraph V E) (v : V)
    (hdeg : Fintype.card {e : E // G.Incident v e} = 3)
    (_hmatching : Nonempty G.Matching) :
    ∃ (c : E → Fin 3) (hc : LocalLabels G v c),
      let H := triangleExpansion G c v
      let f := localExtension G c v hc
      let Q := {y | y ∈ H.polytope ∧ H.cutMass y (triangleVertices v) = 1}
      f '' G.polytope = Q ∧
      Convex ℝ Q ∧ IsExtreme ℝ H.polytope Q ∧
      (∀ x, oldRestriction (f x) = x) ∧
      (∀ y ∈ Q, f (oldRestriction y) = y) ∧
      (∀ x e, f x (Sum.inl e) = x e) ∧
      (∀ x i, f x (Sum.inr i) = x (localEdge G c v hc i)) ∧
      (∀ x, (∀ e, x e = (1/3 : ℝ)) → ∀ e, f x e = (1/3 : ℝ)) ∧
      (∀ x ∈ G.polytope, CanonicalFace198.minFace H.polytope (f x) = f '' CanonicalFace198.minFace G.polytope x)  := by
```

### Construction and inverse

Edges have identities, so parallel edges cause no ambiguity. Choose any bijection from the three incident edge identities to the residues modulo three. Use it for $c$ on those edges and assign zero elsewhere. Write $e_i$ for the unique incident edge labelled $i$. This gives exactly `LocalLabels`, including the uniqueness that identifies the chosen `localEdge`.

The tips in order are the old copy of $v$ and the two fresh vertices. An old edge changes its endpoint at $v$, if any, to the corresponding tip. Looplessness means at most one endpoint changes. Precisely the three old incident edges cross the tip cut. The new edge $d_i$ joins tips $i+1,i+2$ and misses tip $i$.

Write $P,U$ for the old and expanded convex hulls of perfect matching indicators. Define $f$ by keeping old coordinates and setting $(fx)_{d_i}=x_{e_i}$. Write $r$ for restriction to old edges. Both maps are linear, $rf$ is the identity on the whole old space, and $f$ preserves every constant vector.

A perfect matching uses exactly one $e_i$. Keeping its edges and adding $d_i$ covers the three tips once and changes no other vertex coverage. Its indicator is exactly the lift. Conversely, if an expanded perfect matching uses $k$ cut edges and $j$ internal edges, counting tip incidences gives $k+2j=3$. Thus $k$ is one or three.

In the first case the external edge $e_i$ forces $d_i$. Erasing $d_i$ and identifying the tips restores a perfect matching, since exactly one retained edge meets $v$ and all other old incidences agree. This proves a bijection onto the tight matchings.

### From matchings to all faces

Let $m$ sum the cut coordinates. A convex combination of expanded indicators satisfies

$$m(y)=1+2\sum_{N:\,k(N)=3}\lambda_N.$$

Consequently $Q=U\cap\{m=1\}$ is precisely the convex hull of the tight indicators. Linearity and the bijection give $Q=f(P)$ and $fr=1$ on $Q$. The slice is convex. If a strict convex combination of two points of $U$ belongs to it, both masses must equal one since neither is smaller. This proves extremality, including the required subset condition.

For any convex extreme subset $A$ of $P$, $f(A)$ is convex and extreme in $U$. Indeed a strict segment in $U$ meeting $f(A)$ has endpoints in $Q$, and restriction puts both endpoints in $A$ by extremality in $P$. Lifting recovers the endpoints.

Conversely every convex extreme subset of $U$ contained in $Q$ restricts to a convex extreme subset of $P$ by applying $f$ to any testing segment in $P$. These operations are inverse. For $x\in P$, every face of $U$ containing $fx$ intersects $Q$ in another such face, since convexity and the endpoint condition survive intersection.

The intersection defining the minimal face is therefore unchanged if restricted to faces lying in $Q$ (which itself contains $fx$). The corresponding old faces are exactly the faces through $x$. Their images intersect in the image of their intersection, since each point in all the images has the same unique preimage under $f$, namely its restriction by $r$.

This is the stated `sInter` equality.

This proves every clause for **every** local labelling and without requiring a perfect matching. In particular the given nonemptiness assumption entails the stated special case.

### Exact boundary cases

In $K_4$ expand vertex zero in order $01,02,03$. There are three old matchings, one for each choice of partner of zero, and three lifts. The only loose matching uses all three spokes. The three non-spoke old edges read the three tight barycentric coefficients individually. The fourth coefficient is $(m-1)/2$.

Thus the expanded hull is a tetrahedron, the tight face a triangle, and every nonempty subset of its vertices is the support of a minimal face. Indeed zero barycentric coordinates cut out a face, and positivity of the others forces each supported vertex into every face through the point by isolating that term in the combination.

The tight barycenter has all nine coordinates $1/3$. Mixing it equally with the loose matching gives mass two and breaks the right inverse. In the graph of three parallel edges the loose case is impossible because all three cut edges meet a single outside vertex. For the three-leaf star all three spokes are forced, so the old hull and tight face are both empty.

These examples realize both possible matching cut sizes and show why the slice matters.

## 2. A quantitative midpoint bound in the full dual

`lean/ComparatorChallenges/MidpointLenses.lean:328-336` in `OAI.SegmentLenses`.

```lean
theorem midpoint_lens_main :
    (∀ (H : Finset ForestVertex) (_ : Ancestral ForestAncestor H)
      (x y : X) (_ : x = head H x) (R : ℝ) (_ : 0 ≤ R)
      (_ : ‖x + y‖ ≤ R) (_ : ‖x - y‖ ≤ R),
      ‖tail H y‖ ≤ 2 * Real.sqrt (R ^ 2 - ‖x‖ ^ 2)) ∧
    (∀ (H : Finset InfiniteVertex) (_ : Ancestral List.IsPrefix H)
      (x y : BInfinite) (_ : x.val = head H x.val) (R : ℝ) (_ : 0 ≤ R)
      (_ : ‖x + y‖ ≤ R) (_ : ‖x - y‖ ≤ R),
      ‖tail H y.val‖ ≤ 2 * Real.sqrt (R ^ 2 - ‖x‖ ^ 2)) :=
```

We prove, for either tree system and both **full duals**,

$$
 \|\operatorname{tail}_H y\|^2
 \le \kappa\left(\frac{\|x+y\|^2+\|x-y\|^2}{2}-\|x\|^2\right),
 \qquad \kappa=\frac{9+\sqrt{17}}4 < \frac{10}3 <4 .
$$

The only center condition is $x=\operatorname{head}_H x$ for a finite ancestral $H$. The proof uses the disjoint segment and opposite crossing argument of the upstream `OAI.Analysis.SegmentLenses` library (especially `TreeGeometry`, `GateRecovery` and `TailBudget`). Centering the signed tests at the first exterior vertices gives the improved coefficient.

### Localizing to a finite tree

In the infinite tree the ancestors of a list are its prefixes. In the forest take prefixes with the same first component. Thus each vertex has finitely many ancestors in chain order. A segment is a nonempty interval on one such chain. For a finite test $u$ set $u(S)=\sum_{v\in S}u_v$. The primal norm squared is

$$N(u)^2=\sup_F\sum_{S\in F}u(S)^2,$$

over finite disjoint segment families, including the empty family. This agrees with the defined seminorm supremum because the columns give exactly the sums, every test is bounded by $\sum_v|u_v|$, and the pointwise supremum is itself a seminorm. Singletons separate points.

On a segment, an ancestral set takes an initial part and its complement takes the final part. Either may be empty. Cutting each member of a disjoint family accordingly proves that both coordinate restrictions are contractive. For tests supported in a finite ancestral $K$ one can compute the norm entirely inside $K$, by the same cutting argument.

The head functional pairs with a test as the original functional on its head restriction, by the coordinate definition and the finite basis expansion. Subtraction gives the analogous tail formula. These identities and inequalities extend by continuity since tests are dense in their completion.

Work first inside $K\supseteq H$. A dual functional of norm $D$ is a finite probability average of atoms

$$A(u)=\sum_{S\in F}a_S u(S),\qquad \sum_{S\in F}a_S^2\le D^2.$$

For each of finitely many families, the coefficient ball has compact convex image. Their convex hull is compact since it is the image of the weight simplex times the product of these images, combining repeated families by convexity.

Its maximum evaluation at $u$ equals $D N(u)$ by Euclidean Cauchy-Schwarz, with maximizing coefficients proportional to the segment sums if nonzero. If the functional lay outside this hull, take a Euclidean nearest point in coefficient coordinates.

The displacement towards the functional has nonpositive dot product with every displacement from the nearest point into the hull, by expanding squared distances along each short segment. Using that displacement as a test strictly separates the functional above $D N(u)$, a contradiction. Zero functionals use zero atoms.

Pool such laws for $x+y$ and $x-y$ with probability one half each, using their respective norms for $D$. Label the two parts $\sigma=1,-1$. Then $\mathbb E A=x$, $\mathbb E\sigma A=y$ and the expected atom energy is at most the mean squared endpoint norm $B$. Put $r=\|x\|$. Choose a test $q$ supported on $H$ with $N(q)=r$ and $x(q)=r^2$.

For $r>0$ maximize $x$ on the compact unit ball on $H$ and multiply by $r$. The maximum is $r$ by head contractivity and the center condition. For $r=0$ use zero.

For each atom put $b_S=q(S)$, $d_S=a_S-b_S$ and $L=r^2-\sum b_S^2\ge0$. Define $\eta=\mathbb E\sum d_S^2$ and $\theta=\mathbb E L$. Expanding and using $\mathbb E A(q)=r^2$ gives

$$\eta+\theta=\mathbb E\sum a_S^2-r^2\le B-r^2. \tag{1}$$

### Opposite crossings

Call a first vertex outside $H$ on an ancestral chain a gate. This includes a root outside $H$. The descendant regions of distinct gates are disjoint. For each gate $g$ use $b_g,d_g$ from the segment containing $g$, padding with zeros when missing. A segment meets at most one gate. Nonzero $b_S$ on a segment meeting the exterior requires crossing one gate.

Put $\mu=\mathbb E(b_g)_g$, $M=\|\mu\|_2$. Since $x$ vanishes on exterior unit vectors, $\mathbb E(d_g)_g=-\mu$, so $M^2\le\eta$.

Compare any two outcomes, using primes for the second. If $b_g b'_g<0$, their two nonempty head portions end at the same parent and are nested suffixes of its ancestry. They cannot coincide. In the family with the longer portion, split that segment immediately before the shorter head begins.

Its two sums are the difference of the head sums and the shorter sum (the exterior contributes zero). If the longer and shorter sums are $u,v$, the gain is

$$(u-v)^2+v^2-u^2=2v^2-2uv\ge |uv|-uv.$$

All the splits in either family use distinct segments and preserve disjointness. Each total gain is bounded by that family's $L$. Other gates have $|b_g b'_g|-b_g b'_g=0$. Summing and averaging over **independent** outcomes gives

$$\sum_g(\mathbb E|b_g|)^2\le M^2+2\theta. \tag{2}$$

### Centering and the smaller constant

Take any exterior test $p$ with $N(p)\le1$. In each region take the maximum and minimum of sums on segments beginning at its gate, allowing zero. Write $h_g\ge l_g\ge0$ for their two absolute values in decreasing order. Then

$$h^2+l^2\le1,\qquad h=\|(h_g)\|_2,\quad l=\|(l_g)\|_2.$$

Indeed for two opposite nonzero extrema the paths share an initial segment. If the common sum is nonnegative remove that initial segment from the negative path, otherwise remove it from the positive one. The remaining path has at least the former absolute sum and is disjoint from the unchanged path. A zero extremum needs no path. Different regions do not interfere, so the resulting family is admissible.

Let $t_S=\sigma p(S)$, with $t_g$ indexed and padded as before. A segment through a gate tests just its exterior path starting there. The unsigned path sums for a gate lie in an interval of length $h_g+l_g$ including zero. Thus $c=\mathbb E(t_g)_g$ satisfies

$$C=\|c\|_2\le (h+l)/2,$$

because each coordinate is half the difference of the two conditional means. Also $\mathbb E\sum t_S^2\le1$. In the pairing $y(p)=\mathbb E\sum (b_S+d_S)t_S$, the $b$ contribution is at most $h\sqrt{M^2+2\theta}$ in absolute value by (2) and Cauchy-Schwarz. Terms without a gate have either $b_S=0$ or $p(S)=0$.

For the other contribution, subtract means only in the padded gate slots. All remaining slots may be indexed by their nongate segments and filled with zeros when absent. Subtracting means reduces the two expected squared lengths by $M^2,C^2$, respectively. Expanding the dot product gives the mean term $-\mu\cdot c$ and the centered product. Cauchy-Schwarz over outcomes and slots therefore gives

$$
 |y(p)|\le h\sqrt{M^2+2\theta}+CM+
 \sqrt{(1-C^2)(\eta-M^2)}.
$$

Cauchy-Schwarz on the first two terms gives $\sqrt{2(h^2+C^2)}\sqrt{M^2+\theta}$. Applying it again to this bound and the last term yields

$$|y(p)|^2\le (1+2h^2+C^2)(\eta+\theta).$$

The coefficient is at most $1+2h^2+(h+l)^2/4$. On $h^2+l^2\le1$ this is at most $\kappa$, since

$$
 \kappa(h^2+l^2)-\left(h^2+l^2+2h^2+(h+l)^2/4\right)
 =\frac{\sqrt{17}-4}{4}\big(h-(\sqrt{17}+4)l\big)^2.
$$

Equality in this scalar comparison occurs for $h^2+l^2=1$ and $l=(\sqrt{17}-4)h$. The rational relaxation $10/3$ follows from $9\cdot17<13^2$. This finishes the finite bound by (1), since exterior restriction is contractive.

### Passage to the stated spaces and sharp exponent

For any finitely supported test in either space take $K$ to be the ancestors of its support together with $H$. Restrict the two functionals to $K$. The center norm is unchanged by head contractivity, both endpoint norms can only decrease, and the tail pairing on the test is unchanged. Thus the same bound holds on every test and by continuity on the completion.

This avoids any requirement of norm convergence of truncated dual functionals. The mean squared endpoint norm dominates $r^2$ by (1) and is at most $R^2$. Take square roots and use $\sqrt\kappa<2$.

In the second clause the coordinate predual has exactly the inherited norm, so applying the full-dual result to the two values gives precisely the required inequality, even for empty heads and zero radius.

For a root and one child, take $H$ to consist of the root, $0<s\le1$, $x=(1,0)$, $y=(s^2,2s)$ and $R=1+s^2$ in coordinate functionals. The positive endpoint divided by $R$ is a convex mixture of the root and the two-vertex segment with weight $2s/R$ on the latter. The root test gives equality.

The negative endpoint has coefficients $(1-s^2,-2s)$ of Euclidean length $R$ on disjoint singletons. The same vector as primal test has norm $R$ because its signs oppose, so the dual norm is exactly $R$. The tail norm is $2s$ by the singleton test. These functionals belong to the coordinate span in both systems. Hence the squared ratio is $4/(2+s^2)$, approaching two.

Dividing both endpoints by $R$ fixes the radius at one, with deficit tending to zero. Every exponent greater than $1/2$ on that deficit fails for any fixed finite multiplier. This proves sharpness of the exponent and gives a lower bound $\sqrt2$ for the universal multiplier. The precise optimal multiplier remains undetermined here.

### A rational pooled certificate

On a three-vertex chain $0,1,2$ take $H=\{0,1\}$, $q=x=(2,-1,0)$ and $p=(0,0,1)$. The singleton family gives $r^2=5$, also the maximum since the two nonzero signs oppose. A bracket denotes a segment functional.

| Probability | Sign | Atom | Energy | Gate sum | Gate error |
|---|---|---|---|---|---|
| $1/2$ | $+$ | $[0,2]$ | 1 | 1 | 0 |
| $1/4$ | $-$ | $3[0,0]-2[1,2]$ | 13 | -1 | -1 |
| $1/4$ | $-$ | $3[0,0]-4[1,1]$ | 25 | 0 | 0 |

Here $\mu=c=1/4$ in the single gate slot, $\mathbb E|b_g|=3/4$, $\theta=2$, $\eta=3$, and $y(p)=1$. The expected energy is ten. For this arithmetic example atoms obey a common radius five and need not minimize the separate endpoint budgets. The identity in (1) uses the actual expected energy. The proof uses norm-bounded representations to obtain its final comparison with $B$.

## 3. A forced tropical elimination with arbitrary loss

`lean/ComparatorChallenges/TruffetCounterexample.lean:118-128` in `OAI.TruffetV4Counterexample`.

```lean
theorem finite_execution_not_optimal :
    crossRowRestriction initial ∧
    ForcedSingletonStep initial middle 0 1 ∧
    ForcedSingletonStep middle finalState 1 0 ∧
    (¬ ∃ j, finalState.remaining j) ∧ stop finalState ∧
    feasible initial output ∧ feasible initial better ∧
    output 2 = 0 ∧ better 2 = 0 ∧
    (output 1 : Coeff) = eval (lowerForm initial 0 1) output ∧
    (output 0 : Coeff) = eval (lowerForm middle 1 0) output ∧
    eval initial.cost output = eval finalState.cost output ∧
    eval initial.cost better < eval finalState.cost output := by
```

Use $\bot$ for the absorbing element of addition, below every finite coefficient. Write $X,Y,Z$ for the forms with a lone zero in columns zero, one, two, and $O$ for the null form. The column two coordinate is kept throughout. For $a,b>0$ consider the two rows

$$\max(X,Y)\ge Z,\qquad X\ge\max(a+Y,-b+Z)$$

with cost $X$ and both variables live. Taking $a=1,b=2$ recovers the exact initial state.

For **each** real $\alpha$ take $w=(t,t,0)$ with $t=\alpha-b-1$. Both left sides are $t$. The second right side is at least $-b$ so $t<\alpha-b$, and the first right side is zero so $t<\alpha$. These are both ordered cross-row tests. The witnesses need not be feasible.

Initially the lower pairs (row, variable) are $(0,0),(0,1),(1,0)$ and the only upper pair is $(1,1)$. Thus only variable one dominates and only $(0,1)$ is eligible. Its lower form is $Z$. Substitution erases column one, leaving row zero as $\max(X,Z)\ge Z$, which cleans to $(O,O)$. Row one becomes $X\ge a+Z$ since $a>-b$. It survives cleanup because of column two.

The cost stays $X$, with finite column zero. This is the middle state with just variable zero live.

The sole lower pair is now $(1,0)$ and there is no upper pair. With no dominating variable the implication in eligibility is vacuous. The lower form is $a+Z$. Substitution erases column zero, makes the second row identical on both sides and leaves the first row null. Cleanup produces two null rows and the new cost is $a+Z$, with finite column two. No variables remain.

In each state every erased column is null on both sides of every row and in the cost, proving well-formedness at both ends of both steps. Each live variable at either source has a lower pair, proving boundedness. At the two sources the right constant strictly exceeds the left in rows zero and one respectively, so neither stops.

A live lower pair rules out both switch and failure in each. At the end both constant comparisons are equalities, so stop holds. These checks cover every conjunct of both forced steps.

Normalize $z=0$. Back-substitution gives $x=a$, $y=0$. Indeed the second lower form evaluates to $a$ and the first to zero. The original and final costs there are both $a$. Feasibility is exactly

$$x\ge0,\qquad y\le x-a.$$

Necessity follows because $x\ge a+y>y$ forces the first left maximum to equal $x$. Conversely these inequalities imply both rows since $-b<0$. Thus all optima are $(0,y,0)$ with $y\le-a$. The output is feasible and loses exactly $a$, unbounded over the family. For $(a,b)=(1,2)$ the prescribed better point is $(0,-1,0)$, an optimum, while the output $(1,0,0)$ has cost one.

This proves the strict upstream comparison and both normalizations.

## Lean 4 appendix

Each block is tagged `uncompiled_source` as a source delivery. Direct elaboration checks with Lean 4.34.1, Mathlib and automatic implicit parameters disabled reported only `propext`, `Classical.choice` and `Quot.sound` for the three theorems. This is a local source check, without a package build or a comparator run. No target theorem is imported.

The source formalizes the exact upstream bounds. The extra mathematical strengthenings above are separate.

### TriangleFace | uncompiled_source

Replace lines 169-185 inclusive with this block, keeping the surrounding namespaces and definitions.

```lean
section
variable {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
open CanonicalFace198

private theorem segmap (f : A →ₗ[ℝ] B) {x y z : A} (h : z ∈ openSegment ℝ x y) :
    f z ∈ openSegment ℝ (f x) (f y) := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := h
  exact ⟨a,b,ha,hb,hab,by rw [map_add,map_smul,map_smul]⟩

private theorem faceMap (f : A →ₗ[ℝ] B) (r : B →ₗ[ℝ] A)
    {P : Set A} {U Q : Set B} (cp : Convex ℝ P) (cq : Convex ℝ Q)
    (eq : IsExtreme ℝ U Q) (im : f '' P = Q) (rf : ∀ x, r (f x) = x)
    (x : A) (hx : x ∈ P) : minFace U (f x) = f '' minFace P x := by
  have into : ∀ {u}, u ∈ P → f u ∈ Q := fun {u} hu => im ▸ Set.mem_image_of_mem f hu
  have back : ∀ {w}, w ∈ Q → r w ∈ P ∧ f (r w) = w := by
    intro w hw
    rw [← im] at hw
    obtain ⟨u,hu,rfl⟩ := hw
    rw [rf]
    exact ⟨hu,rfl⟩
  apply Set.Subset.antisymm
  · intro w hw
    have hq : w ∈ Q := Set.mem_sInter.mp hw Q ⟨cq,eq,into hx⟩
    refine ⟨r w,Set.mem_sInter.mpr ?_,(back hq).2⟩
    intro K hK
    obtain ⟨ck,ek,xk⟩ := hK
    have ef : IsExtreme ℝ Q (Q ∩ r ⁻¹' K) := by
      refine ⟨Set.inter_subset_left,?_⟩
      intro a ha b hb z hz h
      exact ⟨ha,ek.left_mem_of_mem_openSegment (back ha).1 (back hb).1 hz.2 (segmap r h)⟩
    have hw' : w ∈ Q ∩ r ⁻¹' K := Set.mem_sInter.mp hw _ ⟨cq.inter (ck.linear_preimage r),
      eq.trans ef,into hx,by change r (f x) ∈ K; rwa [rf]⟩
    exact hw'.2
  · rintro _ ⟨u,hu,rfl⟩
    apply Set.mem_sInter.mpr
    intro F hF
    obtain ⟨cf,ef,xf⟩ := hF
    have ep : IsExtreme ℝ P (P ∩ f ⁻¹' F) := by
      refine ⟨Set.inter_subset_left,?_⟩
      intro a ha b hb z hz h
      exact ⟨ha,ef.left_mem_of_mem_openSegment (eq.subset (into ha))
        (eq.subset (into hb)) hz.2 (segmap f h)⟩
    have hu' : u ∈ P ∩ f ⁻¹' F := Set.mem_sInter.mp hu _ ⟨cp.inter (cf.linear_preimage f),ep,hx,xf⟩
    exact hu'.2

private theorem sliceMap (f : A →ₗ[ℝ] B) (L : B →ₗ[ℝ] ℝ) (S : Set A) (T : Set B)
    (up : ∀ x ∈ S, f x ∈ T ∧ L (f x) = 1)
    (dn : ∀ y ∈ T, (y ∈ f '' S ∧ L y = 1) ∨ 1 < L y) :
    let Q := {y | y ∈ convexHull ℝ T ∧ L y = 1}
    f '' convexHull ℝ S = Q ∧ Convex ℝ Q ∧ IsExtreme ℝ (convexHull ℝ T) Q := by
  let P := convexHull ℝ S
  let U := convexHull ℝ T
  let Q := {y | y ∈ U ∧ L y = 1}
  have cp : Convex ℝ P := convex_convexHull _ _
  have cu : Convex ℝ U := convex_convexHull _ _
  have cq : Convex ℝ Q := by
    intro x hx y hy a b ha hb hab
    refine ⟨cu hx.1 hy.1 ha hb hab,?_⟩
    rw [map_add,map_smul,map_smul,hx.2,hy.2,smul_eq_mul,smul_eq_mul,mul_one,mul_one,hab]
  let D := {y | 1 ≤ L y ∧ (L y = 1 → y ∈ f '' P)}
  have cd : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    have ax := mul_le_mul_of_nonneg_left hx.1 ha
    have by' := mul_le_mul_of_nonneg_left hy.1 hb
    have eval : L (a • x + b • y) = a * L x + b * L y := by
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    refine ⟨by rw [eval]; linarith,?_⟩
    intro h
    rw [eval] at h
    rcases ha.eq_or_lt with h0 | h1
    · subst a
      simp only [zero_add] at hab
      subst b
      simpa using hy.2 (by linarith)
    rcases hb.eq_or_lt with h0 | h2
    · subst b
      simp only [add_zero] at hab
      subst a
      simpa using hx.2 (by linarith)
    have lx : L x = 1 := hx.1.eq_or_lt.elim Eq.symm fun e =>
      False.elim (by linarith [mul_lt_mul_of_pos_left e h1])
    have ly : L y = 1 := hy.1.eq_or_lt.elim Eq.symm fun e =>
      False.elim (by linarith [mul_lt_mul_of_pos_left e h2])
    exact (cp.linear_image f) (hx.2 lx) (hy.2 ly) ha hb hab
  have sub : U ⊆ D := by
    apply convexHull_min _ cd
    intro y hy
    rcases dn y hy with ⟨⟨x,hx,rfl⟩,h⟩ | h
    · exact ⟨h.ge,fun _ => ⟨x,subset_convexHull ℝ _ hx,rfl⟩⟩
    · exact ⟨h.le,fun e => False.elim (h.ne' e)⟩
  refine ⟨Set.Subset.antisymm ?_ ?_,cq,fun _ h => h.1,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    have pre : P ⊆ f ⁻¹' Q := by
      apply convexHull_min _ (cq.linear_preimage f)
      exact fun z hz => ⟨subset_convexHull ℝ _ (up z hz).1,(up z hz).2⟩
    exact pre hx
  · exact fun _ h => (sub h.1).2 h.2
  · intro x hx y hy z hz h
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := h
    refine ⟨hx,?_⟩
    have e := hz.2
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at e
    apply le_antisymm _ (sub hx).1
    by_contra! h'
    linarith [mul_lt_mul_of_pos_left h' ha,mul_le_mul_of_nonneg_left (sub hy).1 hb.le]
end

section
variable (G : LooplessGraph V E) (c : E → Fin 3) (v : V)

omit instFintypeV instDecidableEqE in
private theorem color_exists (h : Fintype.card {e // G.Incident v e} = 3) :
    ∃ d, LocalLabels G v d := by
  let p := Fintype.equivFinOfCardEq h
  let d := fun e => if he : G.Incident v e then p ⟨e,he⟩ else 0
  have hd (e : E) (he : G.Incident v e) : d e = p ⟨e,he⟩ := by simp [d,he]
  refine ⟨d,fun i => ⟨(p.symm i).val,⟨(p.symm i).property,?_⟩,?_⟩⟩
  · rw [hd _ (p.symm i).property]
    exact p.apply_symm_apply i
  · intro e he
    exact congrArg Subtype.val (p.injective
      ((hd e he.1).symm.trans (he.2.trans (p.apply_symm_apply i).symm)))

omit instFintypeV [DecidableEq V] in
private theorem tip_inj : Function.Injective (triangleTip v) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [triangleTip] at h ⊢

omit instFintypeV [DecidableEq V] in
private theorem tip_ne {w : V} (h : w ≠ v) (i : Fin 3) :
    triangleTip v i ≠ Sum.inl w := by
  fin_cases i <;> simp [triangleTip, Ne.symm h]

omit instFintypeV in
private theorem tip_cases (w : V ⊕ Fin 2) :
    (∃ u, u ≠ v ∧ w = Sum.inl u) ∨ ∃ i, w = triangleTip v i := by
  rcases w with u | i
  · by_cases hu : u = v
    · exact Or.inr ⟨0,by subst u; rfl⟩
    exact Or.inl ⟨u,hu,rfl⟩
  · right
    fin_cases i
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩


omit instFintypeV [Fintype E] instDecidableEqE in
private theorem outside_old {w : V} (hw : w ≠ v) (e : E) :
    (triangleExpansion G c v).Incident (Sum.inl w) (Sum.inl e) ↔ G.Incident w e := by
  have t (a : V) : reattach v (c e) a = Sum.inl w ↔ a = w := by
    by_cases h : a = v
    · simp [reattach,h,tip_ne v hw,Ne.symm hw]
    simp [reattach,h]
  exact or_congr (t (G.left e)) (t (G.right e))

omit instFintypeV [Fintype E] instDecidableEqE in
private theorem outside_new {w : V} (hw : w ≠ v) (i : Fin 3) :
    ¬ (triangleExpansion G c v).Incident (Sum.inl w) (Sum.inr i) :=
  not_or.mpr ⟨tip_ne v hw (i + 1),tip_ne v hw (i + 2)⟩

omit instFintypeV [Fintype E] instDecidableEqE in
private theorem tip_old (i : Fin 3) (e : E) :
    (triangleExpansion G c v).Incident (triangleTip v i) (Sum.inl e) ↔ G.Incident v e ∧ c e = i := by
  have t (a : V) : reattach v (c e) a = triangleTip v i ↔ a = v ∧ c e = i := by
    by_cases h : a = v
    · simp [reattach,h,(tip_inj v).eq_iff]
    simp [reattach,h,Ne.symm (tip_ne v h i)]
  exact (or_congr (t (G.left e)) (t (G.right e))).trans or_and_right.symm

omit instFintypeV [Fintype E] instDecidableEqE in
private theorem tip_new (i j : Fin 3) :
    (triangleExpansion G c v).Incident (triangleTip v i) (Sum.inr j) ↔ i ≠ j := by
  change (triangleTip v (j + 1) = triangleTip v i ∨ triangleTip v (j + 2) = triangleTip v i) ↔ _
  rw [(tip_inj v).eq_iff,(tip_inj v).eq_iff]
  exact (by decide : ∀ a b : Fin 3, (b + 1 = a ∨ b + 2 = a) ↔ a ≠ b) i j

omit instFintypeV instDecidableEqE in
private theorem cross_old (e : E) :
    Sum.inl e ∈ (triangleExpansion G c v).cut (triangleVertices v) ↔ G.Incident v e := by
  have t (a : V) : reattach v (c e) a ∈ triangleVertices v ↔ a = v := by
    by_cases h : a = v
    · exact iff_of_true (by rw [reattach,ite_eq_left h]; exact Finset.mem_image.mpr ⟨c e,Finset.mem_univ _,rfl⟩) h
    apply iff_of_false _ h
    rw [reattach,ite_eq_right h]
    intro hh
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hh
    exact tip_ne v h i hi
  rw [LooplessGraph.cut,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and,
    LooplessGraph.Crosses,triangleExpansion,Sum.elim_inl,t,LooplessGraph.Incident]
  have ne : ¬ (G.left e = v ∧ G.right e = v) := fun h => G.loopless e (h.1.trans h.2.symm)
  tauto

omit instFintypeV instDecidableEqE in
private theorem cross_new (i : Fin 3) :
    Sum.inr i ∉ (triangleExpansion G c v).cut (triangleVertices v) := by
  have t (j) : triangleTip v j ∈ triangleVertices v := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  rw [LooplessGraph.cut,Finset.mem_filter]
  simp [LooplessGraph.Crosses,triangleExpansion,t]

private def mass : (E ⊕ Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun y := (triangleExpansion G c v).cutMass y (triangleVertices v)
  map_add' x y := by simp [LooplessGraph.cutMass,Finset.sum_add_distrib]
  map_smul' a x := by simp [LooplessGraph.cutMass,Finset.mul_sum]

omit instFintypeV in
private theorem one_mass (N : (triangleExpansion G c v).Matching)
    (h : ∃! e : E, Sum.inl e ∈ N.val ∧ G.Incident v e) :
    mass G c v ((triangleExpansion G c v).indicator N) = 1 := by
  obtain ⟨e,⟨he,hv⟩,hu⟩ := h
  change (∑ b ∈ (triangleExpansion G c v).cut (triangleVertices v), (triangleExpansion G c v).indicator N b) = 1
  rw [Finset.sum_eq_single_of_mem _ ((cross_old G c v e).mpr hv)]
  · exact ite_eq_left he
  · rintro (b|i) hb ne
    · exact ite_eq_right (fun h => ne (congrArg Sum.inl (hu b ⟨h,(cross_old G c v b).mp hb⟩)))
    · exact False.elim (cross_new G c v i hb)

omit instFintypeV [Fintype E] instDecidableEqE in
private theorem vertex_outside (M : Finset E) (N : Finset (E ⊕ Fin 3))
    (h : ∀ e, Sum.inl e ∈ N ↔ e ∈ M) {w : V} (hw : w ≠ v) :
    (∃! b, b ∈ N ∧ (triangleExpansion G c v).Incident (Sum.inl w) b) ↔ (∃! e, e ∈ M ∧ G.Incident w e) := by
  constructor
  · rintro ⟨(e|i),⟨he,hi⟩,hu⟩
    · refine ⟨e,⟨(h e).mp he,(outside_old G c v hw e).mp hi⟩,?_⟩
      exact fun a ha => Sum.inl.inj (hu (.inl a)
        ⟨(h a).mpr ha.1,(outside_old G c v hw a).mpr ha.2⟩)
    · exact False.elim (outside_new G c v hw i hi)
  · rintro ⟨e,⟨he,hi⟩,hu⟩
    refine ⟨.inl e,⟨(h e).mpr he,(outside_old G c v hw e).mpr hi⟩,?_⟩
    rintro (a|i) ⟨ha,hb⟩
    · exact congrArg Sum.inl (hu a ⟨(h a).mp ha,(outside_old G c v hw a).mp hb⟩)
    · exact False.elim (outside_new G c v hw i hb)

omit instFintypeV in
private theorem match_image (hc : LocalLabels G v c) (M : G.Matching)
    (N : (triangleExpansion G c v).Matching) (old : ∀ e, Sum.inl e ∈ N.val ↔ e ∈ M.val)
    (d : E) (hd : d ∈ M.val ∧ G.Incident v d)
    (new : ∀ i, Sum.inr i ∈ N.val ↔ i = c d) :
    localExtension G c v hc (G.indicator M) = (triangleExpansion G c v).indicator N ∧
    mass G c v ((triangleExpansion G c v).indicator N) = 1 := by
  constructor
  · funext a
    rcases a with e | i
    · change G.indicator M e = _
      simp only [LooplessGraph.indicator,old]
    · have aux : localEdge G c v hc i ∈ M.val ↔ i = c d := by
        have h : G.Incident v (localEdge G c v hc i) ∧ c (localEdge G c v hc i) = i :=
          (Classical.choose_spec (hc i)).1
        constructor
        · intro he
          exact h.2.symm.trans (congrArg c ((M.property v).unique ⟨he,h.1⟩ hd))
        · intro hi
          rw [(hc i).unique h ⟨hd.2,hi.symm⟩]
          exact hd.1
      change G.indicator M (localEdge G c v hc i) = _
      simp only [LooplessGraph.indicator,new,aux]
  · apply one_mass
    simp only [old]
    exact M.property v

omit instFintypeV in
private theorem match_up (hc : LocalLabels G v c) (M : G.Matching) :
    ∃ N : (triangleExpansion G c v).Matching,
      localExtension G c v hc (G.indicator M) = (triangleExpansion G c v).indicator N ∧
        mass G c v ((triangleExpansion G c v).indicator N) = 1 := by
  obtain ⟨d,hd,hu⟩ := M.property v
  let P : E ⊕ Fin 3 → Prop := Sum.elim (fun e => e ∈ M.val) (fun i => i = c d)
  classical
  let N := Finset.univ.filter P
  have old (e) : Sum.inl e ∈ N ↔ e ∈ M.val := by simp [N,P]
  have new (i) : Sum.inr i ∈ N ↔ i = c d := by simp [N,P]
  have hm : (triangleExpansion G c v).IsPerfectMatching N := by
    intro w
    rcases tip_cases v w with ⟨u,h,rfl⟩|⟨i,rfl⟩
    · exact (vertex_outside G c v M.val N old h).mpr (M.property u)
    by_cases hi : i = c d
    · subst i
      refine ⟨.inl d,⟨(old d).mpr hd.1,(tip_old G c v _ d).mpr ⟨hd.2,rfl⟩⟩,?_⟩
      rintro (e|j) ⟨h,k⟩
      · exact congrArg Sum.inl (hu e ⟨(old e).mp h,((tip_old G c v _ e).mp k).1⟩)
      · exact False.elim (((tip_new G c v _ j).mp k) ((new j).mp h).symm)
    · refine ⟨.inr (c d),⟨(new _).mpr rfl,(tip_new G c v _ _).mpr hi⟩,?_⟩
      rintro (e|j) ⟨h,k⟩
      · obtain ⟨he,he'⟩ := (tip_old G c v _ e).mp k
        exact False.elim (hi (he'.symm.trans (congrArg c (hu e ⟨(old e).mp h,he⟩))))
      · exact congrArg Sum.inr ((new j).mp h)
  exact ⟨⟨N,hm⟩,match_image G c v hc M ⟨N,hm⟩ old d hd new⟩

omit instFintypeV [Fintype E] instDecidableEqE in
private theorem get_old (N : (triangleExpansion G c v).Matching) (i : Fin 3)
    (h : ∀ j : Fin 3, Sum.inr j ∈ N.val → j = i) :
    ∃ e : E, Sum.inl e ∈ N.val ∧ G.Incident v e ∧ c e = i := by
  obtain ⟨e|j,⟨he,hv⟩,_⟩ := N.property (triangleTip v i)
  · exact ⟨e,he,(tip_old G c v i e).mp hv⟩
  · exact False.elim (((tip_new G c v i j).mp hv) (h j he).symm)

omit instFintypeV in
private theorem match_down (hc : LocalLabels G v c) (N : (triangleExpansion G c v).Matching) :
    (∃ M : G.Matching, localExtension G c v hc (G.indicator M) = (triangleExpansion G c v).indicator N ∧
      mass G c v ((triangleExpansion G c v).indicator N) = 1) ∨
      1 < mass G c v ((triangleExpansion G c v).indicator N) := by
  by_cases has : ∃ i : Fin 3, Sum.inr i ∈ N.val
  · left
    obtain ⟨i,hi⟩ := has
    have unique (j : Fin 3) (hj : Sum.inr j ∈ N.val) : j = i := by
      obtain ⟨k,hk,hk'⟩ := (by decide : ∀ a b : Fin 3, ∃ k, k ≠ a ∧ k ≠ b) i j
      exact Sum.inr.inj ((N.property (triangleTip v k)).unique
        ⟨hj,(tip_new G c v k j).mpr hk'⟩ ⟨hi,(tip_new G c v k i).mpr hk⟩)
    obtain ⟨d,hd,hv,hc'⟩ := get_old G c v N i unique
    let M := Finset.univ.filter (fun e : E => Sum.inl e ∈ N.val)
    have old (e : E) : Sum.inl e ∈ N.val ↔ e ∈ M := by simp [M]
    have hm : G.IsPerfectMatching M := by
      intro w
      by_cases hw : w = v
      · subst w
        refine ⟨d,⟨(old d).mp hd,hv⟩,?_⟩
        rintro e ⟨he,he'⟩
        have ce : c e = i := by
          by_contra hne
          have impossible : (Sum.inl e : E ⊕ Fin 3) = Sum.inr i :=
            (N.property (triangleTip v (c e))).unique
              ⟨(old e).mpr he,(tip_old G c v (c e) e).mpr ⟨he',rfl⟩⟩
              ⟨hi,(tip_new G c v (c e) i).mpr hne⟩
          cases impossible
        exact (hc i).unique ⟨he',ce⟩ ⟨hv,hc'⟩
      exact (vertex_outside G c v M N.val old hw).mp (N.property (.inl w))
    refine ⟨⟨M,hm⟩,match_image G c v hc ⟨M,hm⟩ N old d ⟨(old d).mp hd,hv⟩ ?_⟩
    intro j
    rw [hc']
    exact ⟨unique j,fun h => h.symm ▸ hi⟩
  · right
    have empty (i j : Fin 3) (h : Sum.inr j ∈ N.val) : j = i := False.elim (has ⟨j,h⟩)
    obtain ⟨d,hd,hv,hd'⟩ := get_old G c v N 0 (empty 0)
    obtain ⟨e,he,hw,he'⟩ := get_old G c v N 1 (empty 1)
    have ne : d ≠ e := by
      rintro rfl
      exact (by decide : (0 : Fin 3) ≠ 1) (hd'.symm.trans he')
    let H := triangleExpansion G c v
    have sub : ({Sum.inl d,Sum.inl e} : Finset (E ⊕ Fin 3)) ⊆ H.cut (triangleVertices v) := by
      intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact (cross_old G c v d).mpr hv
      · exact (cross_old G c v e).mpr hw
    change 1 < ∑ b ∈ H.cut (triangleVertices v), H.indicator N b
    apply lt_of_lt_of_le _ (Finset.sum_le_sum_of_subset_of_nonneg sub ?_)
    · simp [LooplessGraph.indicator,ne,hd,he]
    · intros
      unfold LooplessGraph.indicator
      split <;> norm_num
end

theorem triangle_expansion_face {V : Type uV} {E : Type uE}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : LooplessGraph V E) (v : V)
    (hdeg : Fintype.card {e : E // G.Incident v e} = 3)
    (_hmatching : Nonempty G.Matching) :
    ∃ (c : E → Fin 3) (hc : LocalLabels G v c),
      let H := triangleExpansion G c v
      let f := localExtension G c v hc
      let Q := {y | y ∈ H.polytope ∧ H.cutMass y (triangleVertices v) = 1}
      f '' G.polytope = Q ∧
      Convex ℝ Q ∧ IsExtreme ℝ H.polytope Q ∧
      (∀ x, oldRestriction (f x) = x) ∧
      (∀ y ∈ Q, f (oldRestriction y) = y) ∧
      (∀ x e, f x (Sum.inl e) = x e) ∧
      (∀ x i, f x (Sum.inr i) = x (localEdge G c v hc i)) ∧
      (∀ x, (∀ e, x e = (1/3 : ℝ)) → ∀ e, f x e = (1/3 : ℝ)) ∧
      (∀ x ∈ G.polytope, CanonicalFace198.minFace H.polytope (f x) = f '' CanonicalFace198.minFace G.polytope x)  := by
  obtain ⟨c,hc⟩ := color_exists G v hdeg
  refine ⟨c,hc,?_⟩
  let H := triangleExpansion G c v
  let f := localExtension G c v hc
  let Q := {y | y ∈ H.polytope ∧ H.cutMass y (triangleVertices v) = 1}
  have transport : f '' G.polytope = Q ∧ Convex ℝ Q ∧ IsExtreme ℝ H.polytope Q := by
    apply sliceMap f (mass G c v) (Set.range G.indicator) (Set.range H.indicator)
    · rintro _ ⟨M,rfl⟩
      obtain ⟨N,he,hm⟩ := match_up G c v hc M
      exact ⟨⟨N,he.symm⟩,he.symm ▸ hm⟩
    · rintro _ ⟨N,rfl⟩
      rcases match_down G c v hc N with ⟨M,he,hm⟩|h
      · exact Or.inl ⟨⟨G.indicator M,⟨M,rfl⟩,he⟩,hm⟩
      exact Or.inr h
  obtain ⟨im,cq,eq⟩ := transport
  have rf (x : E → ℝ) : oldRestriction (f x) = x := rfl
  refine ⟨im,cq,eq,rf,?_,fun _ _ => rfl,fun _ _ => rfl,?_,
    faceMap f oldRestriction (convex_convexHull _ _) cq eq im rf⟩
  · intro y hy
    change y ∈ Q at hy
    rw [← im] at hy
    obtain ⟨x,_,rfl⟩ := hy
    rfl
  · rintro x hx (e|i)
    · exact hx e
    · exact hx (localEdge G c v hc i)
```

### MidpointLenses | uncompiled_source

This block is a separate module in the full pinned upstream tree. The sparse challenge checkout alone omits the sibling dependencies. The import supplies the segment definitions and the finite inequality `finite_main_tail`.

Its transitive upstream sources are `Basic`, `TreeGeometry`, `FiniteLaws`, `Pairing`, `AtomicBalls`, `LawRecovery`, `HeadTests`, `GateRecovery` and `TailBudget` under `lean/OAI/Analysis/SegmentLenses/`. All nine were matched by Git blob to the pinned tree before the direct check. The proof below passes to both completed spaces without importing `Completed` or `Main`.

The proof in Section 2 establishes the finite inequality as well.

```lean
import OAI.Analysis.SegmentLenses.TailBudget

namespace OAI.SegmentLenses
open Finset
noncomputable section

private theorem byFiniteHeads {V : Type*} [DecidableEq V] [PartialOrder V]
    [LocallyFiniteOrder V] [TreeOrder V] [SegmentSystem V] [IntervalSegments V]
    (finitePast : ∀ b : V, {a : V | a ≤ b}.Finite)
    (H : Finset V) (hH : Ancestral (· ≤ ·) H)
    (x y : FullDual V) (hx : x = head H x)
    (R : ℝ) (hR : 0 ≤ R) (hp : ‖x + y‖ ≤ R) (hm : ‖x - y‖ ≤ R) :
    ‖tail H y‖ ≤ 2 * Real.sqrt (R ^ 2 - ‖x‖ ^ 2) := by
  classical
  apply dual_norm_le _ (by positivity)
  intro u
  let D : Finset V := H ∪ u.coeff.support
  let K := D.biUnion fun b => (finitePast b).toFinset
  have past (a : V) : a ∈ K ↔ ∃ b ∈ D, a ≤ b := by simp [K]
  have hK : Ancestral (· ≤ ·) K := by
    intro a b hb hab
    obtain ⟨c, hc, hbc⟩ := (past b).mp hb
    exact (past a).mpr ⟨c, hc, hab.trans hbc⟩
  have sub : D ⊆ K := fun b hb => (past b).mpr ⟨b, hb, le_rfl⟩
  have hk : H ⊆ K := Finset.subset_union_left.trans sub
  have hs : u.coeff.support ⊆ K := Finset.subset_union_right.trans sub
  have hfixed : head K x = x := head_eq_of_subset hk x hx.symm
  have p := (norm_head_le hK (x + y)).trans hp
  have m := (norm_head_le hK (x - y)).trans hm
  change ‖headLinear K (x + y)‖ ≤ R at p
  change ‖headLinear K (x - y)‖ ≤ R at m
  simp only [map_add, map_sub, headLinear_apply, hfixed] at p m
  have est := finite_main_tail hH hK hk x (head K y) hx.symm (head_head K y) R hR p m
  let w := u.coeff.filter (· ∉ H)
  have keep : w.filter (· ∈ K) = w := by
    ext a
    by_cases ha : a ∈ K
    · simp [ha]
    · have hz : u.coeff a = 0 := Finsupp.notMem_support_iff.mp (fun h => ha (hs h))
      simp [w, Finsupp.filter_apply, ha, hz]
  have same : tail H (head K y) (u : Primal V) = tail H y (u : Primal V) := by
    rw [tail_pairing, tail_pairing, head_pairing]
    change y ((Test.ofFinsupp (w.filter (· ∈ K)) : Test V) : Primal V) =
      y ((Test.ofFinsupp w : Test V) : Primal V)
    rw [keep]
  rw [← same]
  have hu := (tail H (head K y)).le_opNorm (u : Primal V)
  rw [Real.norm_eq_abs, UniformSpace.Completion.norm_coe] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right est (norm_nonneg u))

private theorem listPast (b : InfiniteVertex) : {a : InfiniteVertex | List.IsPrefix a b}.Finite := by
  refine b.inits.finite_toSet.subset ?_
  exact fun a h => (List.mem_inits a b).mpr h

private theorem forestPast (b : ForestVertex) : {a : ForestVertex | a ≤ b}.Finite := by
  refine Set.Finite.of_injOn (f := fun a : ForestVertex => a.val.2)
    (t := {w : InfiniteVertex | List.IsPrefix w b.val.2}) (fun a ha => ha.2) ?_ (listPast b.val.2)
  exact fun a ha c hc e => Subtype.ext (Prod.ext (ha.1.trans hc.1.symm) e)

theorem midpoint_lens_main :
    (∀ (H : Finset ForestVertex) (_ : Ancestral ForestAncestor H)
      (x y : X) (_ : x = head H x) (R : ℝ) (_ : 0 ≤ R)
      (_ : ‖x + y‖ ≤ R) (_ : ‖x - y‖ ≤ R),
      ‖tail H y‖ ≤ 2 * Real.sqrt (R ^ 2 - ‖x‖ ^ 2)) ∧
    (∀ (H : Finset InfiniteVertex) (_ : Ancestral List.IsPrefix H)
      (x y : BInfinite) (_ : x.val = head H x.val) (R : ℝ) (_ : 0 ≤ R)
      (_ : ‖x + y‖ ≤ R) (_ : ‖x - y‖ ≤ R),
      ‖tail H y.val‖ ≤ 2 * Real.sqrt (R ^ 2 - ‖x‖ ^ 2)) :=
  by
    classical
    constructor
    · exact byFiniteHeads forestPast
    · intro H hH x y hx R hR hp hm
      exact byFiniteHeads listPast H hH x.val y.val hx R hR hp hm

end
end OAI.SegmentLenses
```

### TruffetCounterexample | uncompiled_source

Replace lines 118-129 inclusive with this block.

```lean
private theorem allThree (p : Fin 3 → Prop) :
    (∀ i, p i) ↔ p 0 ∧ p 1 ∧ p 2 := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_two]
  rfl

private theorem column_zero : column 0 = 0 := rfl
private theorem column_one : column 1 = 1 := rfl

private theorem cross_initial : crossRowRestriction initial := by
  intro i r h a
  refine ⟨![a - 3, a - 3, 0], ?_⟩
  fin_cases i <;> fin_cases r <;>
    simp [eval, initial,
      -WithBot.coe_sup, ← WithBot.coe_zero, ← WithBot.coe_one, ← WithBot.coe_add,
      ← WithBot.coe_max] at h ⊢
  · exact lt_of_lt_of_le (show a - 3 < a + -2 by linarith)
      (add_le_add_right (le_max_right _ _) _)

set_option maxHeartbeats 2000000 in
theorem finite_execution_not_optimal :
    crossRowRestriction initial ∧
    ForcedSingletonStep initial middle 0 1 ∧
    ForcedSingletonStep middle finalState 1 0 ∧
    (¬ ∃ j, finalState.remaining j) ∧ stop finalState ∧
    feasible initial output ∧ feasible initial better ∧
    output 2 = 0 ∧ better 2 = 0 ∧
    (output 1 : Coeff) = eval (lowerForm initial 0 1) output ∧
    (output 0 : Coeff) = eval (lowerForm middle 1 0) output ∧
    eval initial.cost output = eval finalState.cost output ∧
    eval initial.cost better < eval finalState.cost output := by
  refine ⟨cross_initial, ?_⟩
  norm_num [ForcedSingletonStep, wellFormed, bounded, stop, switch, failure, eligible,
    dominating, lower, upper, advance, cleanup, substitute, lowerForm, initial, middle,
    finalState, feasible, eval, output, better, nullForm, column_zero, column_one,
    State.mk.injEq, Row.mk.injEq, funext_iff, Fin.forall_fin_two, Fin.exists_fin_two,
    allThree, Fin.exists_fin_succ,
    -WithBot.coe_sup,
    ← WithBot.coe_zero, ← WithBot.coe_one, ← WithBot.coe_add, ← WithBot.coe_max]
  simp only [← WithBot.coe_one, ← WithBot.coe_add, ← WithBot.coe_max,
    WithBot.coe_eq_coe, WithBot.coe_le_coe, WithBot.coe_lt_coe]
  norm_num
```
