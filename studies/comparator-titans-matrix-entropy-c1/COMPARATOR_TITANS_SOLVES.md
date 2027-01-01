# Three comparator proofs

The three proofs below build on the linked preprints. Each section identifies the construction it uses and the changes made here. No priority claim is intended. The Lean excerpts preserve the supplied declarations including their placeholders. All proof blueprints are `uncompiled_source` and rely on auxiliary lemmas described in prose. The standalone programs check finite identities, examples and controls. The arguments below supply the universal quantifiers and limiting steps.

|Target|Conclusion and additional information|
|---|---|
|A|The minimum copy count after any budget of edits is computed exactly for the tree matrices.|
|B|A single signed code gives a strict power separation and explicit dimension bounds.|
|C|Two auxiliary spheres suffice. The total homology spectral radius is exactly two.|

Upstream statement paths are relative to `refs/ComparatorChallenges/` in the supplied snapshot of [openai/math](https://github.com/openai/math/tree/main/lean/ComparatorChallenges).

## A. Ordered matrix removal and the exact edit profile

`MatrixRemoval.lean:63-71`

```lean
theorem no_polynomial_removal_bound :
    ∀ c C : ℝ, 0 < c → 0 < C →
  ∃ n : ℕ, 1 ≤ n ∧
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∃ A : BinaryMatrix n,
        fixedDistance A ≥ ε ∧
        (copyCount fixedH A : ℝ) <
          c * Real.rpow ε C * ((n : ℝ) ^ 132) := by
  sorry
```

We use the host of [openai/math, Polynomial removal fails for ordered binary matrices, §§2-4](https://github.com/openai/math/tree/main/preprints/Polynomial-removal-fails-for-ordered-binary-matrices-September-25-2026) and determine its entire edit profile. For every integer $h\ge1$, put $m=2^h,\ d=386h+2,\ n=dm$. For every integer $e\ge0$ we claim
$$
\min_{\operatorname{dist}_{\rm Ham}(A_h,B)\le e} \mathrm{copyCount}(H,B)
=2m^{128}\max\{m^2-e,0\}. \tag{A1}
$$
Edits can flip bits either way. The slope matters because a single edit may destroy many original copies while forcing replacements elsewhere.

### Host and indexing

Use zero-based indices. Lines 30-51 give $H$ with leading block $S$ of size 64, two added columns and rows with signatures $e_0,e_1$ (unit vectors in that order), and corner $P=((1,0),(1,1))$ in row order. The block $S$ is the inequality matrix except that rows 32 through 63 in columns 59 through 63 spell out the integers 0 through 31 in five bits, most significant first. The bit argument is $v-58$ and the exponent is $63-v$.

At each depth $i=0,\ldots,h$ and node $0\le p<2^i$, take row blocks $R_i^\pm(p)$ and column blocks $C_i^\pm(p)$ of length $m/2^i$. Signs designate disjoint blocks at internal nodes and the **same** singleton at a leaf. On rows use recursive order minus, left subtree, right subtree, plus. On columns use plus, left, right, minus. At leaves emit the singleton once. A dummy block $R_*$ follows all tree rows, and $C_*$ precedes all tree columns, each of length $m$. Omitting $(p)$ takes the union over nodes, and a subscript $i,t$ restricts to $p\bmod2=t$. Write $\pi p=\lfloor p/2\rfloor$.

For $1\le i\le h$ use six modes per depth, with $t=0,1$ in the last two rows. Fix the order shown, increasing depth first and then increasing parity within a row. The table lists the roles in pattern order, so selected positions must still pass both strict order tests.

|Mode|First row|Second row|First column|Second column|
|---|---|---|---|---|
|$V_i^+$|$R_i^+$|$R_{i-1}^+$|$C_*$|$C_{i-1}^+$|
|$V_i^-$|$R_{i-1}^-$|$R_i^-$|$C_*$|$C_{i-1}^-$|
|$W_{i,t}^+$|$R_{i,t}^+$|$R_*$|$C_{i-1}^+$|$C_{i,t}^+$|
|$W_{i,t}^-$|$R_{i,t}^-$|$R_*$|$C_{i,t}^-$|$C_{i-1}^-$|

Prepend to each axis, before even the dummy, 64 successive groups of $m$ positions per mode, in mode order. Each axis has $(64\cdot6h+2h+1+1)m=n$ positions. Identify them by rank with $\mathrm{Fin}\ n$.

* Anchor groups in a common mode see $S$ on their group indices. Different modes see zeros. A tree or dummy position sees, across the opposite 64 groups of a given mode, the unit vector of its role (first or second), or zero when absent. These roles are disjoint on each axis.
* Between non-anchors every dummy incidence is one. For a tree row $R_i^\sigma(p)$ and same-sign column $C_i^\sigma(q)$ use $[p\le q]$ for plus and $[p<q]$ for minus, with plus alone governing the common leaf pair. Against $C_{i-1}^\sigma(b)$ use $[\pi p\le b]$ for plus and $[\pi p<b]$ for minus when $i>0$. Both rules for parent columns apply at a leaf because those columns are distinct. Fill every unspecified entry with zero.

### Lower bound after arbitrary edits

Select a uniform leaf and the path to it. Choose one position independently and uniformly within each path block on either axis, identifying the two leaf names on each axis. Independently choose one position per anchor group and dummy block. This is finite counting with equal weights. Protect every selected cell incident to an anchor or dummy and every selected root versus root cell. A fixed cell of these types is selected with probability $m^{-2}$. Each tree position has marginal $2^{-i}/(m/2^i)=1/m$, anchor and dummy choices are independent of the opposite axis, and the root has just one node. With probability at least $1-e/m^2$ no protected cell has changed.

On that event some mode gives a copy on the selected positions. Otherwise the same-sign root bits, initially $(1,0)$, must propagate to the shared leaf. Suppose the previous bits are $(1,0)$. Let $u_+,u_-$ be the edited child-row versus parent-column bits and $v_+,v_-$ the edited child versus child bits. In $V^+,V^-$ the four entries are respectively
$((1,u_+),(1,1))$ and $((1,0),(1,u_-))$.
Avoiding $P$ forces $(u_+,u_-)=(1,0)$. In $W^+,W^-$ at the child's parity the entries are then
$((1,v_+),(1,1))$ and $((v_-,0),(1,1))$.
Hence $(v_+,v_-)=(1,0)$. Recursive order makes all four rectangles ordered along a path. Each occurrence of $P$ completes the unchanged anchors and signatures of its mode. The leaf bits are the same cell, giving the contradiction.

For a **fixed** ordered copy, the chance it occurs in this argument is at most $1/(2m^{130})$. Its first 64 row positions determine the mode if possible, and hitting its exact 128 anchor positions costs $m^{-128}$. Its one dummy position costs $1/m$. For depth $i$ write $l=m/2^i$. The required child node costs $2^{-i}$ and the three tree offsets cost $1/(l(2l)^2)$ in a $V$ mode or $1/(l^2(2l))$ in a $W$ mode. This includes $l=1$, with deterministic leaf offsets. Incompatible nodes give probability zero. Multiplying gives at most $m^{-128}/(2m^2 l^2)$. The mode and roles uniquely specify which sampled positions are used. A union bound over actual ordered copies proves the lower bound in (A1).

**A deterministic distance certificate.** For just the edit threshold, one can dispense with averaging. Index the $m^2$ selections by $x,y$ in $\mathbb Z/m\mathbb Z$. In the anchor groups, dummy blocks and root blocks take row offset $x$ and column offset $y$. At each positive depth take position $z=x+y\pmod m$ on both axes in each signed class ordered by node then offset. This follows the ancestors of leaf $z$. Each protected cell belongs to exactly one selection, since its two class indices use $(x,y)$, $(x,z)$ or $(z,y)$, all bijective coordinates. With fewer than $m^2$ edits some selection has no protected changes. The propagation proof applies to that selection.

### Optimal repairs and rigidity

Cap $e$ at $m^2$. Clear the first $e$ cells of $R_*\times C_h$ in row-major order with increasing leaf index. Dummy rows now have at most three types, with the leaves fully cleared, a partial prefix cleared, or unchanged. Dummy columns remain identical.

We first force every ordered copy of $S$ into one mode. Its rows are distinct by the diagonal zeros in the first 59 columns and the different bit words on the remaining five rows. Its columns are distinct by those diagonal zeros and the five different bit functions with 16 zeros each. Every row has at least 58 ones, every column at least 48. In the first 32 positions of any row or column there is at most one zero. A copy can use at most one representative per anchor group, at most three dummy rows and at most one dummy column.

Five non-anchor columns cannot display all 32 words on non-anchor rows. A dummy column is constant there. In a fixed signed depth class (leaves counted once), every such row has ones on a suffix by node order, including the modified dummy rows. Two chosen columns from one class therefore miss at least one ordered bit pair. For five distinct classes, each tree row sees ones in at most three classes, so only dummy rows could give the five weight-four words, and they give at most three. If both axes used at most 32 anchors, the bit submatrix in $S$ would contradict this fact.

Consequently the first 32 positions of some axis are anchors. A tree position on the other axis has at most four ones against them. An internal tree row can participate as a child in $V,W$ and as a parent in $V$ for the next depth. An internal tree column can participate as a child in $W$ and as a parent in one $V$ and both parities of $W$. At leaves there are at most four row roles or two column roles, counting both signs. Each role gives at most one entry equal to one. So the other axis has no tree positions, and at least 61 anchors. Any two of these share a one among the first 32 and must have the same mode. Every selected anchor on the starting axis belongs to that mode too, since otherwise it has at most three ones. Each non-anchor on the other axis would now have at most one entry equal to one among the first 32, impossible. With all 64 opposite anchors in this mode, the same unit-vector bound excludes every remaining non-anchor on the starting axis. This proves rigidity in either orientation. Order fixes all group indices. In a copy of $H$, the signatures then force the two remaining positions on each axis into their specified roles, since another anchor would give a dense word or a zero word.

Let $p,q$ be child row and column indices and $a,b$ parent row and column indices wherever used. Comparing the subtrees of nodes at the parent depth, with each parent bracketing its descendants, gives the order inequalities below.

* In $V^+$ order gives $\pi p\le a$, and the bottom-right one requires $a\le b$. This makes the top-right bit one. In $V^-$ order gives $\pi p\ge a$, and the top-right zero requires $a\ge b$, making the bottom-right bit zero.
* In $W^+$ the first one and column order give $\pi p\le b\le\pi q$. Equal parity implies $p\le q$, excluding the required zero. In $W^-$ the zero and column order give $\pi p\ge b\ge\pi q$, hence $p\ge q$. A first one requires a shared leaf and $p=q$, whence $b=\pi p$.

In that last case every choice works exactly when the dummy row still has a one at the leaf column. Each of the $m^2-e$ surviving pairs fixes the leaf row, the mode and the parent node. There are two parent-column offsets and $m^{128}$ anchor choices. These are distinct pairs of strictly increasing maps and exhaust the count. This proves (A1), including the zero plateau for larger budgets. It also distinguishes hitting from repair. The $m$ leaf diagonal cells hit all original copies, and there are $m$ cell-disjoint copies by using distinct dummy rows and distinct offsets in all anchor row groups for different leaves (their row sets are disjoint). Flipping the diagonal creates $W^+$ copies on the same paths.

### Quantifiers and Lean interface

By lines 53-61 the sentinel $n^2+1$ cannot improve on the exhibited free repair, and (A1) gives exactly $\mathrm{fixedDistance}=m^2/n^2=d^{-2}$. Choose $\varepsilon=d^{-2}\in(0,1)$. The required ratio is
$$
\frac{2m^{130}}{\varepsilon^C n^{132}}=2d^{2C-132}4^{-h}.
$$
For arbitrary real $C>0$ bound this by $2d^k4^{-h}$ with $k=\lceil2C\rceil$. The successive quotient tends to $1/4$, so it is eventually at most $1/2$ and the bound tends to zero. Any $c>0$ therefore permits a positive integer $h$ giving the strict inequality, with $n\ge1$. This handles nonintegral exponents and arbitrarily small $c$.

### Lean 4 blueprint · `uncompiled_source`

Use finite lists for both recursive orders, prove nodup and block lengths by induction, then transport by list indexing. Encode the sample by a leaf and independent offsets in a product of finite types. Count good samples by erasing the union of edit fibers. Count pairs of a sample and a witnessed copy in both orders, clearing denominators using $2^i l=m$. For the reverse inequality enumerate the repaired copies by an equivalence with surviving cells times two offsets times 128 choices in $\mathrm{Fin}\ m$. Apply the resulting minimum lemma to the image in lines 53-58. The following assembly uses local lemmas with the contracts proved above. Identifiers for planned lemmas are schematic.

```lean
-- uncompiled_source
  intro c C hc hC
  obtain ⟨h, hh, hsmall⟩ := choose_depth hc hC
  let m := 2 ^ h
  let d := 386 * h + 2
  refine ⟨d * m, by
    change 0 < d * m
    unfold d m
    positivity, ((d : ℝ) ^ 2)⁻¹,
    by positivity, ?_, treeHost h, ?_, ?_⟩
  · exact inv_square_lt_one (show 1 < d by unfold d; omega)
  · exact (host_distance hh).ge
  · rw [host_count hh]
    exact clear_positive_denominators hh hsmall
```

## B. Metric entropy duality for a cube

`MetricEntropyDuality.lean:45-53`

```lean
theorem exists_entropy_duality_counterexample_with_covers
    (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ n : ℕ, 0 < n ∧ ∃ K : Set (RealSpace (Fin n)),
      IsSymmetricConvexBody K ∧
      Coverable K (cube (Fin n)) ∧
      Coverable (polar (cube (Fin n))) (a⁻¹ • polar K) ∧
      b * Real.log (coveringNumber (polar (cube (Fin n))) (a⁻¹ • polar K) : ℝ) <
        Real.log (coveringNumber K (cube (Fin n)) : ℝ) := by
  sorry
```

**Proof and provenance.** The [upstream metric entropy preprint](https://github.com/openai/math/tree/main/preprints/Counterexamples-to-the-duality-conjecture-for-metric-entropy-September-24-2026) supplies the partition and pivot strategy. We give a variant using unrestricted arrays, a simultaneous determinant condition, and a single code for signed coefficients. All entries of the separating matrix are rational. The proof only takes logarithms in the final comparison.

### Parameters and partitions

Write $[m]=\{1,\ldots,m\}$. Put
$$
 s=\lceil24a\rceil,\qquad B=\lceil b\rceil,\qquad
 R_j=3^j-1\quad(0\le j\le s),\qquad h=3^{s-1},
$$
$$
 r=2Bhs^2,\quad D=r^h,\quad u=shD,\quad
 H=s^2 2^u,\quad C=u(2H+1)^{s^2 2^u}.
$$
Choose a prime $p>\max\{hD u^{hD}, C\}$. All these bounds are integers fixed before choosing the field. In particular $s\ge24$, $B\ge1$ and $D>2B$.

Let $X=\mathbb F_p^{[r]^h}$, so $|X|=p^D$. View an array $x$ as the multilinear function
$$
 x(v_1,\ldots,v_h)=\sum_{\alpha\in[r]^h} x_\alpha\prod_{k=1}^h (v_k)_{\alpha_k}.
$$
For each $i\in[u]$ and each slot $k\in[h]$, choose a vector $t_{i,k}\in\mathbb F_p^r$ as follows. A tuple $I\in[u]^h$ defines the linear functional
$$
 E_I(x)=x(t_{I_1,1},\ldots,t_{I_h,h}).
$$
We require that every list of $D$ tuples with pairwise disjoint index sets gives a basis of the dual of $X$.

To see existence, treat the coordinates of the vectors as indeterminates. For each such ordered list take the determinant of the matrix of the $D$ functionals in the array basis. For this list alone, match its tuples bijectively to $[r]^h$. For tuple $I$ matched to $\alpha$, set $t_{I_k,k}=e_{\alpha_k}$ for all $k$. The assignments are consistent by disjointness across tuples and separate slots within a tuple, even with repeated indices. Each functional now reads one different coordinate. Hence the determinant is a nonzero polynomial of degree at most $hD$. Their product is nonzero in the polynomial ring over the field and has degree at most $hD u^{hD}<p$. A nonzero polynomial of degree below $p$ has a nonzero value over this field. Induct on the variable count, first specializing the earlier variables to keep a nonzero coefficient of the last variable and then avoiding its fewer than $p$ roots. The constant case starts the induction. Fix such a specialization of the product.

Let $\mathcal T$ consist of all subsets $T\subseteq[u]$ missing at most $u/s$ indices. For each $0\ne z\in X$, greedily take a maximal collection of tuples with $E_I(z)=0$ and mutually disjoint index sets. Its size is less than $D$ by the basis condition. Deleting the indices used removes at most $h(D-1)<u/s$, so the remaining $T$ is admissible, nonempty, and satisfies
$$
 E_I(z)\ne0\qquad (I\in T^h).
$$

For each $i$ record as label $L_i(x)$ all $h$ arrays obtained by contracting slot $k$ against $t_{i,k}$, one array per slot. Each array has $r^{h-1}$ entries, hence there are at most $q=p^{h r^{h-1}}$ labels per index. In particular, equality of two labels at $i$ implies equality of their evaluations at any tuple having $i$ in any slot.

### Separation by balls

Let $B_T(v,j)$ be the set of points reachable from $v$ in at most $j$ steps, a step preserving some label indexed by $T$. Steps reverse and paths concatenate. No convention for infinite distances is needed. For $x\ne y$, use the admissible $T$ above for $z=y-x$. Any path of length at most $h$ from $x$ to $y$ would give a tuple in $T^h$ by listing a witnessing index per step and padding with any member of $T$. The evaluation for this tuple is constant along the path, contradicting $E_I(z)\ne0$.

Use $Y=X\times\mathcal T$ for the coordinate set and define a matrix with rows $R(x)$ by
$$
 R(x)_{v,T}=g_{v,T}(x)=\frac1s\sum_{j=0}^{s-1}\mathbf1_{B_T(v,R_j)}(x).
$$
The largest radius used is $h-1$. Column $(x,T)$ above gives values 1 and 0 at $x,y$, respectively. Thus distinct rows have sup distance exactly 1.

### A single signed code

For any real $\lambda$ on $Y$ with $\sum_y|\lambda_y|\le1$, set $f_\lambda(x)=\langle R(x),\lambda\rangle$. We construct one of at most
$$
 M=Cq^{s^2}
$$
decoded functions within $4/s$ uniformly of $f_\lambda$. Fix in advance a representative point of every realized label of every index.

* Choose $i\in[u]$ for which the absolute coefficient mass of columns $(v,T)$ with $i\notin T$ is at most $1/s$. Such an index exists by summing that mass over the indices, since each column is missed at most $u/s$ times. Omit these columns, at uniform cost at most $1/s$.
* At each level $j<s$, start afresh with the retained columns. While some point $z$ lies in balls $B_T(v,R_j)$ of unassigned columns of total absolute mass greater than $1/s$, assign all such incident columns to a new slot with pivot $z$. The removed masses are disjoint, so at most $s$ slots suffice. Suppressing the residual columns at this level costs at most $1/s$ at each point. Averaging preserves this error bound.
* Store only the label $L_i(z)$ for the slot. Its fixed representative $z'$ is at most one step from $z$ in every assigned column's graph, since $i\in T$. For each assigned column replace the ball by $B_T(z',2R_j+1)$. Path concatenation gives
$$
 B_T(v,R_j)\subseteq B_T(z',2R_j+1)\subseteq B_T(v,3R_j+2)=B_T(v,R_{j+1}).
$$
For each fixed column and point the absolute indicator change, counted as zero when unassigned, is bounded by the difference of the outer and inner indicators. These differences telescope over $j$ to at most 1. Weighting by absolute mass and averaging over levels bounds the uniform replacement cost by $1/s$, including for negative coefficients.
* For each level, slot and $T$, sum the **signed** assigned coefficients of that type to a weight $w\in[-1,1]$. This is exact because the replacement indicator depends only on these data and the stored label. Replace $w$ by $\lfloor H w\rfloor/H$. There are at most $s2^u$ weights per level, each changing by at most $1/H$. This costs at most $1/s$ after averaging.

The four bounds add to $4/s$. Unused slots use a fixed realized label and zero weights. The decoder needs one index, $s^2$ labels and at most $s^2 2^u$ integers in $[-H,H]$. This proves the count $M$, without charging a choice of a point of $X$ per slot.

### Body, cover witnesses and strict inequality

Let $L=[-1,1]^Y$. Take
$$
 K=\operatorname{conv}\bigl(\{\pm3R(x):x\in X\}\cup s^{-1}L\bigr).
$$
The cube is the convex hull of its finite set of corners, as seen by interpolating one coordinate at a time. Thus $K$ is the image of a compact finite simplex under a linear map, is convex, is invariant under negation in both directions, and contains the open sup ball of radius $1/s$ about zero. Since $K\subseteq3L$, the grid $\{-3,\ldots,3\}^Y$ gives a finite primal cover. A translate of $L$ has diameter 2 even with arbitrary center. It contains at most one of the points $3R(x)$, so every primal cover has at least $p^D$ centers.

The one-sided definition of polar gives $L^\circ=\{\lambda:\sum_y|\lambda_y|\le1\}$ by testing coordinate signs and using the triangle inequality. Assign each such $\lambda$ one valid code. For every used code choose a coefficient vector $\lambda'$ in its fiber as center. Then $\delta=\lambda-\lambda'$ satisfies
$$
 \|\delta\|_1\le2,\qquad \max_x |\langle R(x),\delta\rangle|\le8/s.
$$
On the generating set of $K$, pairing against $\delta$ is bounded above by $\max(2/s,24/s)=24/s\le1/a$. Convexity extends this bound to all of $K$. Hence $a\delta\in K^\circ$ and $\delta\in a^{-1}K^\circ$ since $a>0$. Enumerating the used codes gives a dual cover of size at most $M$.

Both sets being covered contain zero. Thus zero centers never suffice, and each nonempty set of admissible natural sizes contains its infimum. Denote the resulting positive covering numbers by $N_P,N_D$ for primal and dual. The choice of $r$ gives $2B s^2 h r^{h-1}=D$. Consequently
$$
 N_D^B\le M^B=C^B p^{D/2}<p^{B+D/2}<p^D\le N_P .
$$
Here $D$ is even and $D>2B$. Taking logs and using $b\le B$ and $\log N_D\ge0$ proves the desired strict inequality. The coordinate count $n=|Y|$ is positive since $0\in X$ and $[u]\in\mathcal T$. A bijection with $\mathrm{Fin}\ n$ preserves finite sums, cube bounds and translates and induces a linear homeomorphism. This transports all witnesses to the stated space. The construction includes $a=b=1$ and needs no upper bound on either real parameter.

One quantitative consequence is $p^D\le n<p^{D+1}$, since $|\mathcal T|\le2^u<C<p$. Thus the same examples have $N_P>n^{D/(D+1)}$ and $N_D<n^{1/(2B)+1/D}$.

### Lean 4 blueprint · `uncompiled_source`

Use finite functions over `ZMod p` with a prime instance. In a scratch proof module add the finite-field, matrix, finite convex hull and polynomial imports needed for the auxiliary lemmas. Represent reachability recursively by the zero-step relation and a step allowing equality. Prove monotonicity, symmetry and concatenation by induction. Encode labels as functions from a slot and the other indices to the field. For the signed code, use `Fin s` twice and the finite type of admissible subsets. A bounded integer subtype records the floor. Prove the greedy invariant by induction on the number of unassigned columns, using strict mass removal to bound the count. Transport to `Fin n` with `Fintype.equivFin` before supplying the cover witnesses.

The following fragment isolates the last step. The helper `arrayCoverData` is the construction proved above, packaged to return $n,K$, positivity of the dimension, the body proof, both cover witnesses and the strict power comparison with exponent $\lceil b\rceil$. The helper `cover_pos` takes a coverability proof and a membership proof for zero, uses `Nat.sInf_mem` on the witnessed set and rules out `Fin 0` by evaluating the minimal cover at zero. The first helper remains to be formalized. The second helper and the final proof fragment follow in separate blocks.

```lean
-- uncompiled_source
lemma cover_pos {ι : Type} {U V : Set (RealSpace ι)}
    (hc : Coverable U V) (hz : (0 : RealSpace ι) ∈ U) :
    0 < coveringNumber U V := by
  let S := {m : ℕ | ∃ c : Fin m → RealSpace ι, Covers U V c}
  have hs : S.Nonempty := hc
  have hmem : sInf S ∈ S := Nat.sInf_mem hs
  obtain ⟨c, h⟩ := hmem
  obtain ⟨j, _⟩ := h 0 hz
  exact lt_of_le_of_lt (Nat.zero_le j.val) j.isLt

```

```lean
-- uncompiled_source
-- In the theorem body, after defining arrayCoverData
  classical
  obtain ⟨n, K, hn, hK, hp, hd, hpow⟩ := arrayCoverData a b ha hb
  refine ⟨n, hn, K, hK, hp, hd, ?_⟩
  let d := coveringNumber (polar (cube (Fin n))) (a⁻¹ • polar K)
  let m := coveringNumber K (cube (Fin n))
  have hd0 : 0 < d := cover_pos hd (by simp [polar, pairing])
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt hd0
  have hlt : (d : ℝ) ^ ⌈b⌉₊ < (m : ℝ) := by exact_mod_cast hpow
  have hlog := Real.log_lt_log (by positivity) hlt
  rw [Real.log_pow] at hlog
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (Nat.le_ceil b) (Real.log_nonneg hd1)) hlog
```

## C. Zero entropy with a degree-two homology class

`C1EntropyCounterexample.lean:65-67`

```lean
theorem exists_C1_entropy_counterexample :
    ∃ q : ℕ, 0 < q ∧ ∃ f : CounterexampleManifold q → CounterexampleManifold q, ∃ hf : IsC1SelfMap q f, Dynamics.coverEntropy f (Set.univ : Set (CounterexampleManifold q)) = (0 : EReal) ∧ (∃ v : RealSingularHomology 2 (CounterexampleManifold q), v ≠ 0 ∧ realHomologyMap 2 f hf.1 v = (2 : ℝ) • v) ∧ 0 < Real.log (2 : ℝ) ∧ Real.log (2 : ℝ) ≤ Real.log (totalRealHomologySpectralRadius f hf.1) ∧ ¬ Function.Bijective f ∧ 5 ≤ 2 * q + 3 := by
  sorry
```

### A seven-dimensional witness

This proof specializes the [clock construction in the upstream preprint](https://github.com/openai/math/tree/main/preprints/A-C1-Counterexample-to-the-Entropy-Conjecture-September-25-2026) using [Gogolev's two auxiliary spheres](https://people.math.osu.edu/gogolyev.1/index_files/EC_example7.pdf). The choices below fix every cutoff and gain. The entropy argument uses a finite subcover to control long transients.

Take $q=2$. Identify the circle with $\mathbb R/20\mathbb Z$ by $t\mapsto \exp(2\pi i t/20)$ and each unit two-sphere with $\Sigma=\mathbb C\cup\{\infty\}$ by stereographic coordinates. Write the resulting point as $(t,z,w_1,w_2)$, with $z$ the first sphere. This identifies the product smoothly with the embedded manifold. The product is compact, nonempty and of dimension $2q+3=7$.

**Formula.** Let $H(x)=3x^2-2x^3$ on $[0,1]$, extended by zero to the left and one to the right. Then $H$ is $C^1$ with $0\le H'\le3/2$. Use the cutoff
$$
 C_{a,b,c,d}(x)=H((x-a)/(b-a))H((d-x)/(d-c)),\qquad a<b\le c<d.
$$
It equals one on $[b,c]$ and vanishes outside $(a,d)$. In clock formulas on one turn take $0\le t<20$. Set
$$
 b(t)=H(|t-10|/2),\quad e(z)=H(4|z|-2),\quad h(t,z)=b(t)+(1-b(t))e(z).
$$
Use periodic extensions in $t$, and the limiting constant for radial cutoffs at infinity. The advance $h$ lies in $[0,1]$ and equals one off $(8,12)$ or whenever $|z|\ge3/4$. On $[0,10]$, $t+b(t)\le10$ since $H(x)\le 2x$ for $x\ge0$ by the derivative bound. Define
$$
 \alpha=C_{4,5,6,7},\quad d=C_{2,3,19,20},\quad
 \chi=C_{1/3,1/2,2,3},\qquad
 \beta_i^0=C_{a_i-1/8,a_i,a_i+1/2,a_i+5/8},\quad
 (a_1,a_2)=(16,33/2).
$$
Use $\beta_i^0$ on the real line and $\beta_i$ for its periodization. Each read interval has length $3/4$, and at every point of $[16,17]$ some $\beta_i=1$.

Put $R=128$ and, on the real lift, define
$$
 G(t,z)=(t+h(t,z),z^2),\qquad T_m(t,z)=\pi_1G^m(t,z).
$$
For the representative in this turn put
$$
 s_i(t,z)=\frac{\alpha(t)\chi(|z|)}4
 \sum_{m\ge1}R^{1-m}\beta_i^0(T_m(t,z))
       (z/|z|)^{2^{m+1}}.
$$
Set the signals to zero at either pole and extend them periodically in $t$. The use of the real-line cutoff inside the sum excludes predictions in later turns.

For finite nonzero $w$ with $r=|w|$, put
$$
 p(r)=\big((1-H(r-1))r+2H(r-1)\big)\big(1-H((r-3R)/R)\big),
 \quad A(w)=R p(r)w/r,\quad D(w)=(1-H(r-1))w.
$$
Both maps take value zero at $0,\infty$. On the unit disk they are $Rw,w$ respectively. Always $|A|\le2R$. The simultaneous update defining $f$ is
$$
 t'=t+h(t,z)\pmod{20},\qquad
 z'=z^2+8\sum_{i=1}^2\beta_i(t)D(w_i),\qquad
 w_i'=d(t)A(w_i)+s_i(t,z).
$$
Infinity stays infinity in the main sphere. At $t=1$, all register inputs give the same output for fixed $z$, proving noninjectivity.

**Regularity and the ambient hypothesis (lines 25-38).** Measure tangent vectors on the lift in the maximum of the clock and unit round sphere norms. In the sphere chart the length element is $2|dz|/(1+|z|^2)$. Thus $|b'|\le3/4$, $\|De\|\le6$ on its transition annulus and the derivative norm of squaring is $2r(1+r^2)/(1+r^4)\le2$, since $1+r^4-r-r^3=(r-1)^2(r^2+r+1)$. Hence $\|DG\|\le 1+3/4+6=31/4\le8$ and $\|DT_m\|\le8^m$. The absolute value in $b$ is harmless at 10 since $H'(0)=0$. On $[1/3,3]$ the norm of the radius derivative is at most five, and that of the phase derivative is at most fifteen. Consequently the norm of the differential of the $m$-th signal term including its prefactor is at most
$$
 \frac{R^{1-m}}4\left(\frac32+45+12\cdot8^m+15\cdot2^{m+1}\right).
$$
Here the radial slope of $\chi$ is at most nine, and $|(\beta_i^0)'|\le12$. The terms themselves are bounded by $R^{1-m}/4$. These majorants sum geometrically, so differentiation is valid by uniform convergence in local charts, including at infinite delays. The signals vanish near the clock seam and both poles. The remaining formulas are $C^1$, with the main output near infinity given in inverse coordinates by $u^2/(1+cu^2)$ for the additive correction of modulus at most 32 (each $|D|\le2$), denoted by $c$. The embedded map extends to the open product where every ambient vector is nonzero by first normalizing each vector to unit length, then applying the map and embedding the result. Define the extension arbitrarily outside this open set. This gives precisely the local ambient maps and continuity of the specified self-map.

**All forward orbits.** Lift the clock without reducing modulo 20. It is nondecreasing. If bounded, it tends to $10\bmod20$ because its increments tend to zero and dominate $b$. Eventually the main sphere simply squares, and $e(z)\le h\to0$ gives eventual modulus below $3/4$, hence convergence to zero. The auxiliary maps eventually iterate $A$ alone. After one step the radius is at most $2R$. A nonzero radius below one multiplies by $R$ until it reaches at least one. From $[1,2R]$ it goes into $[R,2R]$, then to $2R$, with phase preserved. The limit is therefore a fixed point.

Otherwise follow one full lifted turn beginning at the first crossing of a subsequent multiple of 20, and subtract this multiple from the readings. Every closed interval of length one in the turn is met since steps have size at most one and the lift is unbounded. Both registers are reset in $[0,2]$. There are at most three preparation indices $j$ with $\alpha(t_j)>0$, since in $(4,7)$ the step is one. Each register has at most one index $k$ with $\beta_i(t_k)>0$, again by unit steps and interval width below one.

For a register read at $k$, a prediction begun at any preparation index $j$ agrees with the actual clock through that read. Until the first read the main coordinate is squaring, and from the first read to the end of the turn the clock advances by one independently of the main coordinate. The predicted clock reaches the end as well and never decreases afterwards. Thus only $m=k-j$ contributes to that register's signal at $j$. At each time $n$ from the step immediately after reset through $k$, this register equals
$$
 w_{i,n}=\sum_{j<n,\ \alpha(t_j)>0} R^{n-1-j}s_i(t_j,z_j),
 \qquad |w_{i,n}|\le\tfrac34 R^{n-k}
$$
where indices are restricted to this turn. Indeed each displayed contribution is at most $R^{n-k}/4$. Starting with zero, this bound keeps every input in the linear disk, and $d=1$ from preparation through readout, proving the formula inductively. It also gives $D(w_{i,k})=w_{i,k}$. There is no need to assume linearity after a read.

Choose a preparation time $j_*$ in $[5,6]$. If $|z_{j_*}|\le1/2$, squaring preserves that disk, the advance equals $b$, and the clock can never cross 10 by the barrier inequality. This contradicts unboundedness. If the main sphere is at infinity it remains there. In the remaining case all preparation values are finite and nonzero. Induct on the reads in chronological order. Before the first, the phase squares at each step. At a read $k$, each nonzero preparation contribution has phase $(z_j/|z_j|)^{2^{k-j+1}}$, exactly the phase of $z_k^2$ if the phase has squared at all earlier steps. Thus simultaneous contributions add on the same ray, proving the induction and $|z_{k+1}|\ge |z_k|^2$. This also holds at steps without a read.

If $|z_{j_*}|>2$ this already gives escape. Otherwise $\alpha(t_{j_*})=\chi(|z_{j_*}|)=1$. A time in $[16,17]$ has a read with $\beta_i=1$. The contribution from $j_*$ then has modulus exactly $1/4$ at readout, pushing the next modulus to at least two. By the end of the turn at least one further squaring has made the modulus greater than three. After the next reset all signals vanish and the main sphere squares forever, tending to infinity. Thus the orbit approaches the circle $(t,\infty,0,0)$ of period 20.

**Entropy.** For $F=f^{20}$, every orbit approaches the closed fixed set $Z=\operatorname{Fix}F$. Fix a finite open cover $\mathcal U$ of size $a\ge1$ and a positive block length $m$. The open set
$$
 V=\bigcup_{U\in\mathcal U}\bigcap_{0\le j<m} F^{-j}U
$$
contains $Z$. For $B=F^m$ the number of visits outside $V$ in the first $r$ steps is uniformly $o(r)$. To prove this, fix any positive integer $s$. Every point eventually stays in $V$ under $B$, hence has a finite positive prefix with at most a fraction $1/s$ outside. The same prefix bound holds in a neighborhood by preserving each of its finitely many inside visits. Compactness gives finitely many such neighborhoods, with largest prefix length $K_s$. Concatenate the available prefixes along each orbit until fewer than $K_s$ steps remain. This gives at most $r/s+K_s$ exceptions, proving the uniform claim.

For $r$ consecutive blocks there are at most $2^r$ possible exceptional sets. A good block needs a single cover label and a bad block at most $a^m$ label strings. The joined cover through $mr$ iterates of $F$ thus admits a subcover of size at most $2^r a^{r+m\,o(r)}$. A final incomplete block costs at most $a^m$. The rate is at most $\log(2a)/m$, hence zero. Apply this to the join of the first 20 pullbacks under $f$ of any finite open cover to obtain zero rate for $f$. This computes the uniform cover entropy on the whole compact space as well. For any entourage choose a finite open cover by sets of diameter small enough that every pair in each belongs to that entourage. Each nonempty joined-cover member lies in the corresponding dynamical ball about any one of its points. The uniform rates are thus at most zero, and nonemptiness gives the opposite inequality. This proves the stated equality in $\mathrm{EReal}$.

**Homology (lines 44-63).** Multiply the increment, additive correction and both register outputs by a common parameter decreasing from one to zero. The inverse chart formula above and bounded finite register outputs give a continuous homotopy to $(t,z^2,0,0)$. Over the reals the product homology basis from the circle and sphere fundamental and point classes diagonalizes this map by the Künneth formula. Squaring has degree two by the two positive regular preimages of 1. A register fundamental class is killed. Thus diagonal entries are among $0,1,2$, with a nonzero eigenvector of eigenvalue two in degree two from the main sphere. For any pair $u,v$ in the supremum definition take a coordinate with at least one coefficient nonzero. Its diagonal entry $\lambda$ satisfies $(\lambda-a)^2+b^2=0$ by the determinant of the two real equations. Hence every admitted radius is at most two, and the displayed eigenvector with companion zero attains two. This verifies boundedness as well as attainment of the real supremum. The log inequality is equality and strict positivity follows from $1<2$.

### Lean 4 blueprint · `uncompiled_source`

The helper names below denote obligations proved mathematically above. In order, define the transported update, prove the ambient extension using the summable differential bound, bound the dynamical cover numbers by the block count, and transport the diagonal homology calculation through homotopy. Use the same continuity proof throughout.

```lean
-- uncompiled_source
  let f : CounterexampleManifold 2 → CounterexampleManifold 2 := clockUpdate
  have hf : IsC1SelfMap 2 f := clockExtension
  have hr : totalRealHomologySpectralRadius f hf.1 = 2 := clockRadius hf
  refine ⟨2, by decide, f, hf, clockCoverZero, clockMainClass hf,
    Real.log_pos (by norm_num), ?_, ?_, by decide⟩
  · rw [hr]
  · intro hb
    exact clockResetCollision hb.1
```

### Varying the degree

The same seven-dimensional construction realizes every integer spectral radius $k\ge2$. Replace squaring by the $k$-th power, the phase exponent by $k^{m+1}$, and the gain $R$ by $64k$. The round derivative bound becomes $k$, since $1+r^{2k}-r^{k-1}(1+r^2)=(1-r^{k-1})(1-r^{k+1})\ge0$. Both derivative series converge because $\max(8,k)<64k$. The signal coefficients at readout stay unchanged and the phase induction uses the new power throughout. The trap and escape estimates improve or stay equal on the disks of radius at most one and on radii at least two, respectively. All other orbit and entropy arguments apply unchanged, while the main sphere has degree $k$. Taking $k=2$ recovers exactly the requested eigenvalue.
