# Three finite constructions in openai/math

A positive integer left after clearing denominators, a degree comparison inside an induced graph, and divisibility of homogeneous components give the three proofs below. Each construction works for every input in its declaration.

## Scope and provenance

The paths are relative to [openai/math](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185) at `a2bbc6fd79ca59f967fa6599169d1e688ca75185`. The local prefix is `refs/openai_math/`. The three distinct file stems have empty intersection with the 43 excluded stems. These claims cover the named declarations only.

| Upstream location | Fully qualified declaration | Construction |
|---|---|---|
| `lean/ComparatorChallenges/EgyptianFractions.lean:64-68` | `OAI.Problem337.one_expansions_finite_and_bounded` | Inject the expansions into a finite product of intervals.

|
| `lean/ComparatorChallenges/SwitchChain.lean:163-164` | `OAI.Problem315.switch_connectivity` | Align one vertex at a time with reversible valid switches. |
| `lean/ComparatorChallenges/Nagata.lean:174-181` | `OAI.Nagata.Workers.W30.exists_positive_degree_equation_of_homogeneous_cycle` | Multiply homogeneous generators with prescribed prime multiplicities.

|

The appendix contains each declaration verbatim through `:= by` in its own proof block. The tag `uncompiled_source` describes the source-only delivery. The paper also proves sharp bounds for specific families. The Lean blocks prove the three displayed upstream targets.

## 1. Egyptian fractions

By lines 25-33, a length $k$ expansion is a strictly increasing tuple of **positive** integers $n_0,\ldots,n_{k-1}$ with reciprocal sum one. $F(k)$ is the natural cardinality of the set of expansions. In particular, the lower bound on a denominator here is one.

### Clearing a proper prefix

For $0\le i<k$, put

$$
 P_i=\prod_{j<i}n_j,\qquad
 R_i=1-\sum_{j<i}\frac1{n_j}=\sum_{i\le j<k}\frac1{n_j}.
$$

Every $n_j$ for $j<i$ divides $P_i$. Hence $P_iR_i=P_i-\sum_{j<i}P_i/n_j$ is an integer. It is positive since the tail contains $1/n_i$. By monotonicity each term of the tail is at most $1/n_i$. Thus

$$
 1\le P_iR_i\le\frac{(k-i)P_i}{n_i},\qquad
 n_i\le (k-i)P_i\le kP_i. \tag{1}
$$

Strong induction on $i$ now gives

$$
 n_i\le k\prod_{j<i} k^{2^j}
      = k^{1+\sum_{j<i}2^j}=k^{2^i}.
$$

The geometric sum identity starts at zero and adding $2^i$ takes $2^i-1$ to $2^{i+1}-1$. The empty product starts the induction.

Encode the tuple by $(n_i-1)_{i<k}$ in $\prod_{i<k}\{0,\ldots,k^{2^i}-1\}$. Positivity ensures subtraction loses no information, so this is injective. The target is finite with cardinality $\prod_{i<k} k^{2^i}=k^{2^k-1}$. This proves finiteness before using `ncard` as a count and proves both conjuncts.

At $k=0$ the empty sum is zero. There is no expansion, the coordinate statement is vacuous and the empty box has size $0^0=1$. At $k=1$ the tuple $(1)$ attains both bounds. For $k>1$ the all-zero code is missing, so the count bound is strict. Also $n_0<k$ by strict increase and (1) is already stronger than $kP_i$ for $i>0$.

At $k=2$, $n_0<2$ would force $n_0=1$ and leave no positive remainder. Without ordering, $(6,2,3)$ has sum one but violates $n_0\le3$.

### A sharp endpoint for every attainable length

For an exact maximum of the last denominator let $B_0=1$, $s_j=B_j+1$ and $B_{j+1}=B_js_j$. Then

$$
 1/B_j-1/s_j=1/B_{j+1}.
$$

For $k\ge3$, $(s_0,\ldots,s_{k-2},B_{k-1})$ is strictly increasing since $B_{k-2}>1$, and sums reciprocally to one. The first two examples for $k\ge3$ are $(2,3,6)$ and $(2,3,7,42)$. Each proper prefix has $P_iR_i=1$.

To prove optimality put $x_j=1/n_j$, $y_j=1/s_j$ and $D_t=\sum_{j<t}(y_j-x_j)$. Suppose $t<k$ is the first prefix with $D_t<0$. Set $w_j=1/x_j$, increasing in $j$. Expanding the differences $D_{j+1}-D_j$ gives

$$
 \sum_{j<t}(y_j/x_j-1)
   =w_{t-1}D_t-\sum_{j=1}^{t-1}(w_j-w_{j-1})D_j<0.
$$

Consequently $\prod_{j<t}y_j/x_j<1$. Indeed, among positive ratios of sum less than $t$, pair one above one with one below one, replacing $a>1>b$ by $1,a+b-1$. The product increases by $(a-1)(1-b)$ for that pair. After finitely many steps all entries are at most one with some strictly smaller. Thus the original product was less than one.

But $R_t=1/B_t+D_t<1/B_t=\prod_{j<t}y_j$, whereas integrality gave $R_t\ge1/P_t=\prod_{j<t}x_j$. This contradicts the product inequality. Hence $D_{k-1}\ge0$, so $1/n_{k-1}\ge1/B_{k-1}$. The sharp maximum is $B_{k-1}$, also valid for $k=1$.

## 2. Connectivity by switches

Lines 11-73 and 150-153 use labelled simple graphs on `Fin n` with the specified degree at every label. A step requires a four-element set, an ordered pair of distinct perfect matchings on it, and validity in the starting graph. We build a path for any two given states $G,H$.

Their existence already supplies graphicality, and the proof needs no further size hypotheses.

### Realizing and reversing one step

Write $ab$ for the unordered edge $\{a,b\}$. Suppose $v,x,y,z$ are distinct, $vx,yz$ are present and $vy,xz$ are absent. Use

$$
 S=\{v,x,y,z\},\quad M=\{vx,yz\},\quad N=\{vy,xz\}.
$$

Treat each matching as a graph on the full vertex set. Each vertex in $S$ has exactly one matching neighbor, and every vertex outside has none. The matchings differ at $v$. The stated presence and absence conditions are precisely `validSwitch`. The true branch of `proposalResult` gives $(G\setminus M)\cup N$.

Each affected vertex loses one edge and gains one new edge. All others are unchanged. This gives a state with the same degree function. Now $N$ is present and $M$ absent, so the reverse proposal is valid and restores $G$. Other edges on $S$ may have arbitrary status.

### Two nested inductions

Keep an active set $A$. Assume $G,H$ agree on all edges with at least one endpoint outside $A$. Write $N_G(a)$ for the neighbors of $a$ **inside** $A$ and $d_A(a)=|N_G(a)|$. This is also $|N_H(a)|$ since the full degrees agree and the outside contributions coincide by symmetry.

Induct on $|A|$. At zero the graphs are equal, so take the reflexive path. Otherwise choose $v\in A$. Use a second induction on $|N_G(v)\mathbin{\triangle} N_H(v)|$. When the rows agree, freeze $v$ by applying the outer induction to $A\setminus\{v\}$. When they differ, equal cardinalities give both

$$
 x\in N_G(v)\setminus N_H(v),\qquad
 y\in N_H(v)\setminus N_G(v).
$$

They are distinct from each other and from $v$.

First assume $d_A(x)\le d_A(y)$. In $G$ form

$$
 U=N_G(x)\setminus\{y\},\qquad V=N_G(y)\setminus\{x\}.
$$

The edge $xy$ costs either one from each count or zero from each. Thus $|U|\le|V|$. Since $v\in U\setminus V$, inclusion $V\subseteq U$ would force $|V|<|U|$. Choose $z\in V\setminus U$. We have $z\in A$, $z\ne x$ by deletion, $z\ne y$ by looplessness, and $z\ne v$ since $vy$ is absent.

It follows that $yz$ is present and $xz$ absent, the latter because $z\ne y$ and $z\notin U$.

Apply the step above in $G$, obtaining $K$. It stays inside $A$ and changes precisely $x,y$ in the row at $v$, making both entries agree with $H$. Prepend $G\to K$ to the path from $K$ to $H$ given by the inner induction. If $d_A(y)\le d_A(x)$ instead, the same argument with $(H,G,y,x)$ produces $H\to K$ and its inverse.

Now the inner induction joins $G$ to $K$. Append $K\to H$. The induction parameter decreases by two on either branch, even when discrepancies away from $v$ increase.

Starting with every vertex active gives the required directed reflexive transitive closure. This includes singleton fibers and equal endpoints.

### Sharp distances and a failed degree comparison

With $m$ active vertices and pivot degree $a$, at most $\min(a,m-1-a)$ repairs occur before freezing that pivot. This bounds the initial one-sided row difference and every repair deletes one from it. For $m<4$ a difference would produce four distinct active vertices, an impossibility.

Thus a path of length at most $\sum_{m=4}^n\lfloor(m-1)/2\rfloor$ suffices. At $n=4$ distinct perfect matchings require exactly one step. At $n=5$ a five-cycle and its complement both have all degrees two and have disjoint edge sets. At least three steps are necessary to replace five edges, and the bound gives three.

More generally take the matching $G=\{(2i,2i+1):0\le i<r\}$ and $H=\{(2i+1,(2i+2)\bmod (2r)):0\le i<r\}$ for $r\ge2$. Their exact distance is $r-1$. Superpose the current matching and $H$, retaining double edges. The alternating cycles start as one and finish as $r$. Cutting two current edges in one cycle and rejoining produces at most two cycles there.

Cutting in different cycles cannot increase their number. Thus a switch gains at most one cycle. Conversely, in a cycle of length at least four, switch the two current edges incident to the ends of a chosen target edge to install that edge and join the two remaining endpoints. Both new edges were absent since the current graph is a matching.

This splits off a double edge and leaves one shorter cycle, including a second double edge in the length-four case. This attains the lower bound.

Full degrees alone can choose the wrong side. On labels $0,\ldots,6$ freeze $6$ and take

$$
 G=\{01,13,23,45,26\},\qquad H=\{02,13,14,35,26\}.
$$

The full degrees of $1,2$ tie at two. In $G$, replacing $01$ by $02$ would need a neighbor of $2$ missing at $1$. Only the frozen $6$ qualifies. Inside the active set the degrees are two and one, so start in $H$. Replace $02,14$ by $01,24$, then $35,24$ by $23,45$ to get $G$. Both proposals leave $26$ intact.

## 3. An equation for a homogeneous prime cycle

In lines 153-172 the ring is $R=\mathbb C[X,Y,Z]$. The cycle $c$ is a finitely supported function from ideals to natural numbers. Write $[p]$ for the class modulo units and $\delta_I$ for the function with value one at $I$ and zero elsewhere.

The definition factors $[p]$ in the monoid of associates, then pushes the exponents forward by $[f]\mapsto(f)$, adding weights at coincident images. Here $(f)$ means the principal ideal generated by $f$. We must realize $c$ exactly, including its values outside its support.

### Degree and factorization facts

A lexicographically largest monomial in each of two nonzero polynomials gives, by multiplication, the largest monomial of their product with nonzero coefficient. This proves the domain property. The top homogeneous parts likewise have nonzero product and give the top part of the product.

Total degrees therefore add, and the units are precisely the nonzero constants. For nonzero elements equality of principal ideals is equivalence up to units. Indeed $p=aq$ and $q=bp$ imply $ab=1$ by cancellation. Hence the indicated map on nonzero classes is injective.

For clarity, unique factorization here can be obtained one variable at a time. Start with a field, in which every nonzero element is a unit. If $D$ is a unique factorization domain with fraction field $K$, extract from a nonzero polynomial over $D$ the gcd of its coefficients, leaving a primitive polynomial.

For each prime of $D$, reducing two primitive polynomials modulo that prime gives two nonzero polynomials over a domain, so their product is nonzero there. Hence products of primitive polynomials are primitive. Any nonzero polynomial over $K$ can be scaled to a primitive one over $D$ by clearing denominators and removing the gcd.

Two primitive representatives differing by a scalar in $K^\times$ differ by a unit of $D$, since a prime in a reduced denominator would divide every coefficient on one side and a prime in the numerator would do the same on the other.

Over $K$, division with remainder gives gcds as linear combinations by repeated degree descent. An irreducible thus divides a product only by dividing a factor, by multiplying a gcd combination for a coprime factor by the other one. Splitting by degree gives existence, and this prime property gives uniqueness by cancellation.

Lift the nonconstant irreducibles over $K$ to primitive representatives over $D$. They remain irreducible since a factorization would either split them over $K$ or give a common nonunit coefficient divisor. Their product is primitive and hence differs from the original primitive part only by a unit.

Uniqueness follows by comparing in $K$ and then comparing coefficient gcds in $D$. This proves the induction step and covers all three variables.

In the monoid of associates the only unit is the class of one, so normalization fixes classes. The factorization of a prime class has just that class with exponent one, and exponents add on products of nonzero classes. Equivalently, for a product of known prime factors, any irreducible decomposition must contain an associate of the first prime by primality.

Cancel and repeat until a unit remains. These facts explain exactly the multiplicities used by `equationMultiplicity`.

### Recovering a homogeneous generator

For every $I$ in the support choose $p_I$ with $I=(p_I)$ by principality. The exclusion of the zero ideal gives $p_I\ne0$. Primality makes $I$ proper, hence $p_I$ a nonunit. If $p_I\mid ab$, then $ab\in I$, so $a\in I$ or $b\in I$. Thus $p_I$ is prime.

Write $p_I=\sum_j p_{I,j}$ by total degree and $e_I=\deg p_I$. Homogeneity of **the ideal** puts every component $p_{I,j}$ in $(p_I)$. Every nonzero such component is a nonzero multiple of $p_I$, so $j\ge e_I$ by degree additivity. But $j\le e_I$ by definition.

Thus only degree $e_I$ occurs and $p_I$ is homogeneous, with $e_I>0$ because it is a nonzero nonunit.

### Exact realization and forced degree

Set

$$
 P=\prod_{I\in\operatorname{supp}c}p_I^{c(I)},\qquad
 E=\sum_{I\in\operatorname{supp}c}c(I)e_I.
$$

The ring is a domain, so $P\ne0$. All monomials surviving multiplication have degree $E$, hence $P$ is homogeneous of its total degree $E$. The support is nonempty by $c\ne0$, and all its weights and degrees are positive, giving $E>0$. Factoring and then applying the specified map yields

$$
 \sum_I c(I)\delta_{[p_I]}\quad\longmapsto\quad
 \sum_I c(I)\delta_{(p_I)}=\sum_I c(I)\delta_I=c,
$$

where each sum ranges over the support. No unlisted ideal receives weight. This also shows why changing generators by scalars has no effect. Conversely, injectivity on classes implies that any nonzero polynomial with this cycle has the very same prime classes and exponents. It is a scalar multiple of $P$. Thus $E$ is forced.

### Witnesses and hypotheses

The singleton cycle of $(X)$ has smallest possible positive degree one. A mixed example with orders $2,3,2$ is

$$
 X^2(X+Y+Z)^3(XZ-Y^2)^2 .
$$

Its degree is nine. The two linear ideals are prime by eliminating $X$ in their quotients. For the conic send $X,Y,Z$ to $u^2,uv,v^2$ in $\mathbb C[u,v]$. Reduction by $Y^2-XZ$ gives $A(X,Z)+YB(X,Z)$. The even-even and odd-odd exponent pairs in its image are disjoint, with distinct monomials within each part.

Thus the kernel is exactly $(XZ-Y^2)$, a prime ideal since the image lies in a domain. The three forms are pairwise nonassociate and generate homogeneous ideals because multiplication by a homogeneous form shifts each component by its degree.

The zero cycle could yield only units among nonzero polynomials. The principal homogeneous ideal $(XY)$ is not prime and cannot be a single prime-class image. The prime homogeneous ideal $(X,Y)$ is not principal since a common divisor of $X,Y$ is a unit and this ideal is proper. The zero ideal is prime here but cannot be generated by a nonzero prime element.

Finally $(X+1)$ is prime and principal but inhomogeneous. Its singleton cycle forces a scalar multiple of $X+1$, which has two degrees. These examples separate the roles of the hypotheses.

## Exact finite checks

`verify_titans_w3.py` reproduces the following independent checks on the constructions. The inductions above justify the universal statements.

* At residual $a/b>0$ with $r>1$ terms left, the next denominator $m$ must exceed its predecessor and satisfy $b/a<m<rb/a$. The lower inequality leaves positive mass and the upper follows from strict increase. Recurse with $(am-b)/(bm)$ and use exact divisibility at $r=1$. For $k=0,\ldots,6$ the counts are $0,1,0,1,6,72,2320$.

  The script checks every encoding and proper prefix, and constructs maximal last denominators through $k=12$.

* Enumerating all labelled simple graphs on four, five and six vertices gives $54,533,6944$ degree fibers. The script constructs paths for all $88,3436$ ordered pairs in common fibers at the first two sizes, and from every one of the $32768$ six-vertex graphs to a representative of its fiber. Reversal then connects the entire fiber.

  It checks the frozen-vertex example and both directions of the alternating cycles for $2\le r\le12$.

* For the three displayed factors the script expands the $63$ nonzero multiplicity triples in $\{0,1,2,3\}^3$ using two scalar choices. Repeated exact division recovers the multiplicities. A nondivisible leading monomial rules out divisibility, and each successful subtraction lowers the lexicographic leading monomial.

  The degree-nine example has 24 nonzero terms. The coefficients of $X^7Z^2$ and $X^2Y^7$ are both one.

## Appendix. Lean 4 source

Use one block per file, retaining its surrounding namespace, imports and local instances. The pinned versions are Lean `4.34.1` and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` with `autoImplicit=false`. For an isolated check, concatenate the prefix, the block, and the suffix below. Line ranges are inclusive. This omits every other open challenge.

For a full-file replacement use the indicated splice range instead.

| File | Prefix | Suffix | Splice |
|---|---|---|---|
| `EgyptianFractions.lean` | 1-47 | 120 to end | 64-69 |
| `SwitchChain.lean` | 1-154 | 167 to end | 163-165 |
| `Nagata.lean` | 1-173 | 184, then `end` and `end OAI` on separate lines | 174-182 |

### EgyptianFractions.lean:64-68

```lean uncompiled_source
open Finset

private theorem clearedTail {k : ℕ} {n : Fin k → ℕ} (h : IsOneExpansion n)
    (i : Fin k) : n i ≤ k * ∏ j ∈ Iio i, n j := by
  let P := ∏ j ∈ Iio i, n j
  let m := ∑ j ∈ Iio i, P / n j
  let t := ∑ j ∈ Ici i, (P : ℚ) / n j
  have hn (j : Fin k) : 0 < (n j : ℚ) := by
    exact_mod_cast (show 0 < n j from h.1 j)
  have hp : 0 < (P : ℚ) := by
    exact_mod_cast (show 0 < P from prod_pos fun j _ => h.1 j)
  have hpref : (m : ℚ) = ∑ j ∈ Iio i, (P : ℚ) / n j := by
    unfold m
    rw [Nat.cast_sum]
    exact sum_congr rfl fun j hj => Nat.cast_div_charZero (dvd_prod_of_mem n hj)
  have split : (m : ℚ) + t = P := by
    have hd : Disjoint (Iio i) (Ici i) :=
      disjoint_left.mpr fun _ hj hk => (not_lt_of_ge (mem_Ici.mp hk)) (mem_Iio.mp hj)
    have hu : Iio i ∪ Ici i = univ := by
      ext j
      simp only [mem_union, mem_Iio, mem_Ici, mem_univ, iff_true]
      exact lt_or_ge j i
    unfold t
    rw [hpref, ← sum_union hd, hu]
    calc
      _ = (P : ℚ) * ∑ j, (1 : ℚ) / n j := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => (mul_one_div _ _).symm
      _ = P := by rw [h.2.2, mul_one]
  have ht : 0 < t := sum_pos (fun j _ => div_pos hp (hn j)) ⟨i, mem_Ici.mpr le_rfl⟩
  have hm : m < P := by
    have : (m : ℚ) < P := by linarith
    exact_mod_cast this
  have hs : (m : ℚ) + 1 ≤ P := by exact_mod_cast (Nat.succ_le_of_lt hm)
  have ht1 : 1 ≤ t := by linarith
  have hc : (Ici i).card ≤ k := by simp
  have hi : (1 : ℚ) ≤ (k : ℚ) * P / n i := calc
    1 ≤ t := ht1
    _ ≤ ∑ _j ∈ Ici i, (P : ℚ) / n i := by
      apply sum_le_sum
      intro j hj
      exact div_le_div_of_nonneg_left hp.le (hn i)
        (by exact_mod_cast h.2.1.monotone (mem_Ici.mp hj))
    _ = ((Ici i).card : ℚ) * P / n i := by rw [sum_const, nsmul_eq_mul, mul_div_assoc]
    _ ≤ (k : ℚ) * P / n i := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hp.le) (hn i).le
  rw [le_div_iff₀ (hn i), one_mul] at hi
  exact_mod_cast hi

private theorem prefixPowers {k : ℕ} (i : Fin k) :
    (∑ j ∈ Iio i, 2 ^ j.val : ℕ) + 1 = 2 ^ i.val := by
  have e : (∑ j ∈ Iio i, 2 ^ j.val : ℕ) = ∑ a ∈ range i.val, 2 ^ a := by
    refine sum_bij (fun j _ => j.val) (fun j hj => mem_range.mpr (show j < i from mem_Iio.mp hj))
      (fun _ _ _ _ he => Fin.ext he) ?_ (fun _ _ => rfl)
    intro a ha
    have hlt := mem_range.mp ha
    exact ⟨⟨a, hlt.trans i.isLt⟩, mem_Iio.mpr hlt, rfl⟩
  rw [e]
  simpa only [one_add_one_eq_two, mul_one] using geom_sum_mul_add (1 : ℕ) i.val

private theorem coordinateBound {k : ℕ} {n : Fin k → ℕ} (h : IsOneExpansion n)
    (i : Fin k) : n i ≤ k ^ (2 ^ i.val) := by
  induction i using WellFoundedLT.induction with | ind i ih =>
    calc
      n i ≤ k * ∏ j ∈ Iio i, n j := clearedTail h i
      _ ≤ k * ∏ j ∈ Iio i, k ^ (2 ^ j.val) :=
        Nat.mul_le_mul_left _ (prod_le_prod fun j hj => ih j (mem_Iio.mp hj))
      _ = k ^ (2 ^ i.val) := by
        rw [prod_pow_eq_pow_sum, mul_comm, ← pow_succ, prefixPowers]

theorem one_expansions_finite_and_bounded :
    (∀ k : ℕ, Set.Finite (OneExpansions k) ∧
    F k ≤ k ^ (2 ^ k - 1)) ∧
  (∀ k : ℕ, ∀ n : Fin k → ℕ, IsOneExpansion n →
    ∀ i : Fin k, n i ≤ k ^ (2 ^ i.val)) := by
  refine ⟨?_, fun _ _ h => coordinateBound h⟩
  intro k
  let enc : OneExpansions k → ((i : Fin k) → Fin (k ^ (2 ^ i.val))) :=
    fun n i => ⟨n.val i - 1, by
      have h : IsOneExpansion n.val := n.property
      have := h.1 i
      have := coordinateBound h i
      omega⟩
  have inj : Function.Injective enc := by
    intro n m e
    apply Subtype.ext
    funext i
    have a : IsOneExpansion n.val := n.property
    have b : IsOneExpansion m.val := m.property
    have hn := a.1 i
    have hm := b.1 i
    have he : n.val i - 1 = m.val i - 1 := congrArg Fin.val (congrFun e i)
    omega
  refine ⟨Set.finite_coe_iff.mp (Finite.of_injective enc inj), ?_⟩
  unfold F
  rw [← Nat.card_coe_set_eq]
  refine (Nat.card_le_card_of_injective enc inj).trans_eq ?_
  rw [Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun a => 2 ^ a),
    Nat.geomSum_eq (le_refl 2)]
  simp
```

### SwitchChain.lean:163-164

```lean uncompiled_source
namespace Connectivity

open Finset
open scoped Classical
variable {n : Nat} {d : Fin n → Nat}

private theorem pairs {a b c e : Fin n}
    (ab : a ≠ b) (ac : a ≠ c) (ae : a ≠ e) (bc : b ≠ c) (be : b ≠ e) (ce : c ≠ e) :
    ∃ M : SimpleGraph (Fin n), IsPerfectMatchingOn {a,b,c,e} M ∧
      ∀ u w, M.Adj u w ↔
        u = a ∧ w = b ∨ u = b ∧ w = a ∨ u = c ∧ w = e ∨ u = e ∧ w = c := by
  let M : SimpleGraph (Fin n) :=
    { Adj := fun u w =>
        u = a ∧ w = b ∨ u = b ∧ w = a ∨ u = c ∧ w = e ∨ u = e ∧ w = c
      symm := by
        constructor
        intro u w h
        rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp
      loopless := by
        constructor
        intro u h
        rcases h with (⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩)
        · exact ab h
        · exact ab h.symm
        · exact ce h
        · exact ce h.symm }
  refine ⟨M, ?_, fun _ _ => Iff.rfl⟩
  intro u
  constructor
  · intro hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with (rfl|rfl|rfl|rfl) <;>
      simp [M, ab, ac, ae, bc, be, ce, ab.symm, ac.symm, ae.symm, bc.symm, be.symm, ce.symm]
  · intro hu w
    simp only [mem_insert, mem_singleton, not_or] at hu
    simp [M, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2]

private def row (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) :=
  univ.filter (G.Adj v)

@[simp] private theorem in_row {G : SimpleGraph (Fin n)} {v w : Fin n} :
    w ∈ row G v ↔ G.Adj v w := by
  simp [row]

private theorem matching_count {S : Finset (Fin n)} (M : SimpleGraph (Fin n))
    (h : IsPerfectMatchingOn S M) (v : Fin n) :
    (row M v).card = if v ∈ S then 1 else 0 := by
  split
  next hv =>
    obtain ⟨w,hw,uniq⟩ := (h v).1 hv
    apply card_eq_one.mpr
    refine ⟨w, ?_⟩
    ext u
    rw [in_row, mem_singleton]
    exact ⟨uniq u, fun he => he.symm ▸ hw⟩
  next hv =>
    apply card_eq_zero.mpr
    ext u
    simp [(h v).2 hv u]

private theorem exchange (G : GraphState n d) (S : FourSet n)
    (M N : SimpleGraph (Fin n)) (hM : IsPerfectMatchingOn S.val M)
    (hN : IsPerfectMatchingOn S.val N) (hne : M ≠ N)
    (hm : ∀ ⦃i j⦄, M.Adj i j → G.val.Adj i j)
    (hn : ∀ ⦃i j⦄, N.Adj i j → ¬ G.val.Adj i j) :
    ∃ K : GraphState n d, SwitchStep n d G K ∧ SwitchStep n d K G ∧
      K.val = replaceEdges G.val M N := by
  let L := replaceEdges G.val M N
  have hL : Realizes n d L := by
    intro v
    have incl : row M v ⊆ row G.val v := by
      intro w hw
      exact in_row.mpr (hm (in_row.mp hw))
    have disj : Disjoint (row G.val v \ row M v) (row N v) := by
      rw [disjoint_left]
      intro w hw h
      exact hn (in_row.mp h) (in_row.mp (mem_sdiff.mp hw).1)
    have eq : row L v = (row G.val v \ row M v) ∪ row N v := by
      ext w
      simp only [in_row, mem_union, mem_sdiff]
      rfl
    change (row L v).card = d v
    rw [eq,card_union_of_disjoint disj,matching_count N hN,← matching_count M hM,
      card_sdiff_add_card_eq_card incl]
    exact G.property v
  let K : GraphState n d := ⟨L,hL⟩
  let A : PerfectMatching S := ⟨M,hM⟩
  let B : PerfectMatching S := ⟨N,hN⟩
  have ne : A ≠ B := fun h => hne (congrArg Subtype.val h)
  refine ⟨K, ?_, ?_, rfl⟩
  · let p : SwitchProposal n := ⟨S,⟨(A,B),ne⟩⟩
    have hp : validSwitch G.val p := ⟨hm, hn⟩
    refine ⟨p,hp,?_⟩
    rw [proposalResult, ite_eq_left hp]
    rfl
  · let q : SwitchProposal n := ⟨S,⟨(B,A),ne.symm⟩⟩
    have hq : validSwitch K.val q := by
      constructor
      · exact fun _ _ h => Or.inr h
      · intro i j h hj
        rcases hj with hj|hj
        · exact hj.2 h
        · exact hn hj (hm h)
    refine ⟨q,hq,?_⟩
    rw [proposalResult, ite_eq_left hq]
    change replaceEdges L N M = G.val
    apply SimpleGraph.ext
    funext i j
    apply propext
    change (((G.val.Adj i j ∧ ¬M.Adj i j) ∨ N.Adj i j) ∧ ¬ N.Adj i j ∨ M.Adj i j) ↔ _
    specialize hm (i := i) (j := j)
    specialize hn (i := i) (j := j)
    tauto

private def FixedOutside (s : Finset (Fin n)) (G H : GraphState n d) : Prop :=
  ∀ i, i ∉ s → ∀ j, G.val.Adj i j ↔ H.val.Adj i j

private theorem fixed_symm {s : Finset (Fin n)} {G H : GraphState n d}
    (h : FixedOutside s G H) : FixedOutside s H G :=
  fun i hi j => (h i hi j).symm

private def active (G : GraphState n d) (s : Finset (Fin n)) (i : Fin n) :=
  row G.val i ∩ s

@[simp] private theorem in_active {s : Finset (Fin n)} {G : GraphState n d} {i j : Fin n} :
    j ∈ active G s i ↔ G.val.Adj i j ∧ j ∈ s := by
  simp [active]

private theorem active_card {s : Finset (Fin n)} {G H : GraphState n d}
    (h : FixedOutside s G H) (i : Fin n) :
    (active G s i).card = (active H s i).card := by
  have he : row G.val i \ s = row H.val i \ s := by
    ext j
    simp only [mem_sdiff, in_row]
    exact ⟨fun ⟨e,m⟩ => ⟨((h j m i).mp e.symm).symm,m⟩,
      fun ⟨e,m⟩ => ⟨((h j m i).mpr e.symm).symm,m⟩⟩
  have hc (K : GraphState n d) :
      (row K.val i \ s).card + (active K s i).card = d i := by
    rw [active, card_sdiff_add_card_inter]
    exact K.property i
  have hG := hc G
  rw [he] at hG
  exact Nat.add_left_cancel (hG.trans (hc H).symm)

private theorem other_side {s t : Finset (Fin n)} {i : Fin n}
    (le : s.card ≤ t.card) (hi : i ∈ s) (ho : i ∉ t) :
    ∃ j, j ∈ t ∧ j ∉ s := by
  by_contra hx
  have sub : t ⊆ s := fun j hj => by_contra fun h => hx ⟨j,hj,h⟩
  exact ho ((eq_of_subset_of_card_le sub le).symm ▸ hi)

private theorem witness {s : Finset (Fin n)} {v x y : Fin n} {G : GraphState n d}
    (hv : v ∈ s) (hx : x ∈ s) (hy : y ∈ s) (vy : v ≠ y)
    (e : G.val.Adj v x) (f : ¬ G.val.Adj v y)
    (le : (active G s x).card ≤ (active G s y).card) :
    ∃ z ∈ s, v ≠ z ∧ x ≠ z ∧ G.val.Adj y z ∧ ¬G.val.Adj x z := by
  have cmp : ((active G s x).erase y).card ≤ ((active G s y).erase x).card := by
    by_cases hxy : G.val.Adj x y
    · rw [card_erase_of_mem (in_active.mpr ⟨hxy,hy⟩),
        card_erase_of_mem (in_active.mpr ⟨hxy.symm,hx⟩)]
      exact Nat.sub_le_sub_right le 1
    · have hyx : ¬ G.val.Adj y x := fun h => hxy h.symm
      simpa [erase_eq_of_notMem, hxy, hyx] using le
  have h1 : v ∈ (active G s x).erase y := mem_erase.mpr ⟨vy,in_active.mpr ⟨e.symm,hv⟩⟩
  have h2 : v ∉ (active G s y).erase x := by
    intro hv'
    exact f (in_active.mp (mem_erase.mp hv').2).1.symm
  obtain ⟨z,hz,hz'⟩ := other_side cmp h1 h2
  obtain ⟨zx,zmem⟩ := mem_erase.mp hz
  obtain ⟨yz,zs⟩ := in_active.mp zmem
  refine ⟨z,zs,?_,zx.symm,yz,?_⟩
  · rintro rfl
    exact f yz.symm
  · intro xz
    exact hz' (mem_erase.mpr ⟨yz.ne.symm,in_active.mpr ⟨xz,zs⟩⟩)

private def bad (v : Fin n) (G H : GraphState n d) :=
  univ.filter (fun w => ¬(G.val.Adj v w ↔ H.val.Adj v w))

@[simp] private theorem in_bad {v w : Fin n} {G H : GraphState n d} :
    w ∈ bad v G H ↔ ¬(G.val.Adj v w ↔ H.val.Adj v w) := by
  simp [bad]

private theorem bad_symm (v : Fin n) (G H : GraphState n d) : bad v G H = bad v H G := by
  ext w
  rw [in_bad, in_bad]
  exact not_congr iff_comm

private theorem improve {s : Finset (Fin n)} {v x y : Fin n} {G H : GraphState n d}
    (h : FixedOutside s G H) (hv : v ∈ s)
    (hx : x ∈ active G s v) (hx' : x ∉ active H s v)
    (hy : y ∈ active H s v) (hy' : y ∉ active G s v)
    (le : (active G s x).card ≤ (active G s y).card) :
    ∃ K : GraphState n d, SwitchStep n d G K ∧ SwitchStep n d K G ∧
      FixedOutside s K H ∧ (bad v K H).card < (bad v G H).card := by
  have xy : x ≠ y := by rintro rfl; exact hy' hx
  obtain ⟨vx,xs⟩ := in_active.mp hx
  obtain ⟨vy,ys⟩ := in_active.mp hy
  have nx : ¬H.val.Adj v x := fun e => hx' (in_active.mpr ⟨e,xs⟩)
  have ny : ¬G.val.Adj v y := fun e => hy' (in_active.mpr ⟨e,ys⟩)
  obtain ⟨z,zs,vz,xz,yz,nxz⟩ := witness hv xs ys vy.ne vx ny le
  obtain ⟨M,hm,m⟩ := pairs vx.ne vy.ne vz xy xz yz.ne
  obtain ⟨N,hn,r⟩ := pairs vy.ne vx.ne vz xy.symm yz.ne xz
  let S : FourSet n := ⟨{v,x,y,z}, by simp [vx.ne,vy.ne,vz,xy,xz,yz.ne]⟩
  have hN : IsPerfectMatchingOn S.val N := by
    change IsPerfectMatchingOn {v,x,y,z} N
    rwa [insert_comm x y]
  have mn : M ≠ N := by
    intro eq
    have b : M.Adj v x := (m v x).mpr (Or.inl ⟨rfl,rfl⟩)
    rw [eq, r] at b
    simp [vx.ne,vy.ne,vz,xy] at b
  have incl : ∀ ⦃i j⦄, M.Adj i j → G.val.Adj i j := by
    intro i j hij
    rcases (m i j).mp hij with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact vx
    · exact vx.symm
    · exact yz
    · exact yz.symm
  have excl : ∀ ⦃i j⦄, N.Adj i j → ¬ G.val.Adj i j := by
    intro i j hij
    rcases (r i j).mp hij with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ny
    · exact fun e => ny e.symm
    · exact nxz
    · exact fun e => nxz e.symm
  obtain ⟨K,forward,backward,eq⟩ := exchange G S M N hm hN mn incl excl
  refine ⟨K,forward,backward,?_,?_⟩
  · intro i hi j
    have iv : i ≠ v := by rintro rfl; exact hi hv
    have ix : i ≠ x := by rintro rfl; exact hi xs
    have iy : i ≠ y := by rintro rfl; exact hi ys
    have iz : i ≠ z := by rintro rfl; exact hi zs
    simpa [eq,replaceEdges,m,r,iv,ix,iy,iz] using h i hi j
  · have rowK (u : Fin n) : K.val.Adj v u ↔ (G.val.Adj v u ∧ u ≠ x) ∨ u = y := by
      simp [eq,replaceEdges,m,r,vx.ne,vy.ne,vz]
    apply card_lt_card
    constructor
    · intro u hu
      rw [in_bad,rowK] at hu
      rw [in_bad]
      by_cases ux : u = x
      · subst u
        simp [xy,nx] at hu
      by_cases uy : u = y
      · subst u
        simp [vy] at hu
      simpa [ux,uy] using hu
    · intro sub
      have b := sub (show x ∈ bad v G H by simp [vx,nx])
      simp [rowK,xy,nx] at b

private theorem connected (s : Finset (Fin n)) :
    ∀ G H : GraphState n d, FixedOutside s G H →
      Relation.ReflTransGen (SwitchStep n d) G H := by
  induction s using Finset.induction_on with
  | empty =>
    intro G H h
    have eq : G = H := by
      apply Subtype.ext
      apply SimpleGraph.ext
      funext i j
      exact propext (h i (notMem_empty _) j)
    rw [eq]
  | @insert v t _ smaller =>
    let s := insert v t
    have hv : v ∈ s := mem_insert_self v t
    intro G H h
    generalize count : (bad v G H).card = k
    induction k using Nat.strong_induction_on generalizing G H with
    | h k ih =>
      have eq := active_card h v
      by_cases sub : active G s v ⊆ active H s v
      · have matchRows := eq_of_subset_of_card_le sub eq.ge
        apply smaller
        intro i hi j
        by_cases iv : i = v
        · subst i
          by_cases hj : j ∈ s
          · have hr : j ∈ active G s v ↔ j ∈ active H s v := by rw [matchRows]
            simpa [hj] using hr
          · exact ⟨fun e => ((h j hj v).mp e.symm).symm,
              fun e => ((h j hj v).mpr e.symm).symm⟩
        · exact h i (by simp [iv,hi]) j
      · obtain ⟨x,hx,hx'⟩ := not_subset.mp sub
        obtain ⟨y,hy,hy'⟩ := other_side eq.le hx hx'
        rcases le_total (active G s x).card (active G s y).card with le|le
        · obtain ⟨K,gk,_,fixed,lt⟩ := improve h hv hx hx' hy hy' le
          exact Relation.ReflTransGen.head gk (ih _ (lt.trans_eq count) K H fixed rfl)
        · have cmp : (active H s y).card ≤ (active H s x).card := by
            rw [← active_card h, ← active_card h]
            exact le
          obtain ⟨K,_,kh,fixed,lt⟩ := improve (fixed_symm h) hv hy hy' hx hx' cmp
          rw [bad_symm v K G,bad_symm v H G] at lt
          exact (ih _ (lt.trans_eq count) G K (fixed_symm fixed) rfl).tail kh

end Connectivity

theorem switch_connectivity :
    ∀ (n : Nat) (d : Fin n → Nat), 4 ≤ n → (∀ v, d v ≤ n - 1) → Graphical n d → ∀ G H : GraphState n d, Relation.ReflTransGen (SwitchStep n d) G H := by
  intro n d _ _ _ G H
  apply Connectivity.connected Finset.univ G H
  exact fun i hi => (hi (Finset.mem_univ i)).elim
```

### Nagata.lean:174-181

```lean uncompiled_source
open MvPolynomial

private theorem homogeneousOfPrincipal (p : TernaryPolynomial)
    (hh : (Ideal.span {p}).IsHomogeneous (homogeneousSubmodule (Fin 3) ℂ)) :
    p.IsHomogeneous p.totalDegree := by
  have hp : p ∈ Ideal.span {p} := Ideal.mem_span_singleton.mpr dvd_rfl
  intro d hd
  rw [Pi.one_def, ← Finsupp.degree_eq_weight_one]
  refine le_antisymm (le_totalDegree (mem_support_iff.mpr hd)) ?_
  have hv : p ∣ homogeneousComponent d.degree p :=
    Ideal.mem_span_singleton.mp (homogeneousComponent_mem_of_mem hh hp d.degree)
  have hn : homogeneousComponent d.degree p ≠ 0 := by
    intro h
    apply hd
    simpa [coeff_homogeneousComponent] using congrArg (fun f : TernaryPolynomial => f.coeff d) h
  exact (totalDegree_le_of_dvd_of_isDomain hv hn).trans
    (homogeneousComponent_isHomogeneous _ _).totalDegree_le

private theorem cyclePower (p : TernaryPolynomial) (hp : Prime p) (m : ℕ) :
    equationIdealCycle (p ^ m) = Finsupp.single (Ideal.span {p}) m := by
  have h : Prime (Associates.mk p) := Associates.prime_mk.mpr hp
  unfold equationIdealCycle equationMultiplicity
  rw [Associates.mk_pow, factorization_pow, factorization,
    normalizedFactors_irreducible h.irreducible, normalize_eq,
    Multiset.toFinsupp_singleton, Finsupp.smul_single, Nat.smul_one_eq_cast,
    Nat.cast_id, Finsupp.mapDomain_single]
  rfl

private theorem cycleProduct (p q : TernaryPolynomial) (hp : p ≠ 0) (hq : q ≠ 0) :
    equationIdealCycle (p * q) = equationIdealCycle p + equationIdealCycle q := by
  unfold equationIdealCycle equationMultiplicity
  rw [← Associates.mk_mul_mk, factorization_mul (Associates.mk_ne_zero.mpr hp)
    (Associates.mk_ne_zero.mpr hq), Finsupp.mapDomain_add]

private theorem cycleForm (c : Ideal TernaryPolynomial →₀ ℕ)
    (hc : ∀ I ∈ c.support, I.IsPrime ∧ I ≠ ⊥ ∧ I.IsPrincipal ∧
      I.IsHomogeneous (homogeneousSubmodule (Fin 3) ℂ)) :
    ∃ p : TernaryPolynomial, p ≠ 0 ∧ p.IsHomogeneous p.totalDegree ∧
      equationIdealCycle p = c := by
  induction c using Finsupp.induction with
  | zero =>
    refine ⟨1, one_ne_zero, ?_, ?_⟩
    · rw [totalDegree_one]
      exact isHomogeneous_one _ _
    · simp [equationIdealCycle, equationMultiplicity]
  | single_add I m c hI hm ih =>
    rw [Finsupp.support_single_add hI hm] at hc
    obtain ⟨q, hq, hhom, hcycle⟩ :=
      ih fun J hJ => hc J (Finset.mem_cons.mpr (Or.inr hJ))
    obtain ⟨hprime, hbot, ⟨p, heq⟩, hgraded⟩ := hc I (Finset.mem_cons_self _ _)
    change I = Ideal.span {p} at heq
    subst I
    have hp : p ≠ 0 := mt Ideal.span_singleton_eq_bot.mpr hbot
    have hmp := pow_ne_zero m hp
    refine ⟨p ^ m * q, mul_ne_zero hmp hq, ?_, ?_⟩
    · have h := ((homogeneousOfPrincipal p hgraded).pow m).mul hhom
      rw [h.totalDegree (mul_ne_zero hmp hq)]
      exact h
    · rw [cycleProduct _ _ hmp hq, cyclePower p ((Ideal.span_singleton_prime hp).mp hprime),
        hcycle]

theorem exists_positive_degree_equation_of_homogeneous_cycle
    (cycle : Ideal TernaryPolynomial →₀ ℕ) (nonzero : cycle ≠ 0)
    (homogeneous : ∀ ideal ∈ cycle.support,
      ideal.IsPrime ∧ ideal ≠ ⊥ ∧ ideal.IsPrincipal ∧
        ideal.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ)) :
    ∃ polynomial : TernaryPolynomial,
      polynomial ≠ 0 ∧ polynomial.IsHomogeneous polynomial.totalDegree ∧
        0 < polynomial.totalDegree ∧ equationIdealCycle polynomial = cycle := by
  obtain ⟨p, hp, hh, he⟩ := cycleForm cycle homogeneous
  refine ⟨p, hp, hh, Nat.pos_of_ne_zero ?_, he⟩
  intro hzero
  have hc := totalDegree_eq_zero_iff_eq_C.mp hzero
  have ha : p.coeff 0 ≠ 0 := by
    intro h
    exact hp (hc.trans (by rw [h, map_zero]))
  have hu : IsUnit p := hc.symm ▸ (isUnit_iff_ne_zero.mpr ha).map C
  apply nonzero
  rw [← he, equationIdealCycle, equationMultiplicity, Associates.mk_eq_one.mpr hu,
    factorization_one, Finsupp.mapDomain_zero]
```
