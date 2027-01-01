# Erdős Problem 23: exact certificates

For a finite graph $G$ on $N$ vertices let $D_2(G)$ be the least number of edges whose removal makes $G$ bipartite.
The conjecture is that triangle-free graphs satisfy $D_2\le N^2/25$. It remains open, and nothing here settles it.

**Historical context.** Erdős (1986, "Two problems in extremal graph theory", Graphs Combin. 2:189-190) conjectured more generally that a graph of odd girth at least $2k+1$ satisfies $D_2(G)\le N^2/(2k+1)^2$. This is Conjecture 14.12 in Füredi and Simonovits (2013, arXiv:1306.5167) (reference [75], p. 84), and is also posed at erdosproblems.com/23.

The case $k=2$ is the triangle-free conjecture above. Theorem A resolves the case $k=3$ (odd girth at least 7, bound $N^2/49$). Excluding triangles and 5-cycles is the same as requiring odd girth at least 7. Cases $k\ge4$ remain open.

## 1. Results

| | Statement | Origin |
|---|---|---|
| **Theorem A** | If $G$ has no triangle and no 5-cycle, then $D_2(G)\le N^2/49$, at every density. Sharp when $7\mid N$. | Round 2, new here |
| **Theorem B** | If $G$ is triangle-free with at most $N^5/60000$ five-cycles, then $D_2(G)\le N^2/25$. | Round 2, new here |
| Theorem 1 | Odd girth at least 7 and $2m/N^2\ge 2/7$ imply $D_2\le N^2/49$. | Round 1, now a case of A |
| Theorem 2 | Odd girth at least 7 implies $D_2\le N^2/44$. | Round 1, now weaker than A |
| Theorem 3 | Triangle-free with closed 5-walk density $T\le(7/500)^3$ implies $D_2\le N^2/25$. | Round 1, now weaker than B |
| Obstruction | An exact pseudo-distribution blocks the order-six row system at $f=93/2000$. | Round 1, rechecked |

Theorem A closes the Round 1 interval $[1/49,1/44]$: the odd-girth-7 supremum is exactly $1/49$. Theorem B raises the five-cycle threshold from $(7/500)^3=1/364431.4\ldots$ to $1/6000$, a factor above 60. "New" means new relative to Round 1.

A literature scan covered 104 works citing Füredi and Simonovits (found through OpenAlex), arXiv:1306.5167 itself, erdosproblems.com/23, Erdős, Faudree, Pach and Spencer (1988) and Balogh, Clemen and Lidický (2021). It found no proof for odd girth at least 7 or for the five-cycle threshold. A scan can miss things, so this is an absence of known prior work, not a priority claim.

## 2. Setup

Put probability weights $\mu$ on the vertices, delete zero-weight vertices, and count an edge $uv$ with mass $\mu_u\mu_v$. Let $F$ be the least monochromatic edge mass over all two-colourings. Uniform weights give $F=D_2/N^2$. Let $T$ be the probability that five independent $\mu$-samples $v_1,\dots,v_5$ form a closed walk $v_1v_2v_3v_4v_5v_1$.

In a triangle-free graph such a walk is a genuine 5-cycle, since a repeated vertex would force a triangle. Hence $T=10\,\#C_5/N^5$ for uniform weights, and $T\le1/6000$ means $\#C_5\le N^5/60000$.

**Colours.** Give every ordered pair $(x,y)$, including $x=y$, a colour: 1 if $xy$ is an edge,
2 if it is a non-edge and $x,y$ have a common neighbour, and 0 otherwise.
In a triangle-free graph these triples never occur on three samples, repeated or not:

* $\{1,1,1\}$, a triangle.
* $\{0,1,1\}$, since two edges at a common vertex give the remaining pair a common neighbour.

If there is also no 5-cycle, then $\{1,2,2\}$ never occurs: it would give a closed walk of length 5, hence an odd cycle of length at most 5.

**Admissible colourings.** Sample five vertices independently. The induced colouring of $K_5$ avoids the forbidden triples.
Up to relabelling there are 127 such colourings with all three rules and 279 with the first two. The verifier generates them by one-point extension.

**Cut rows.** Fix a colouring $t$ of three roots and a state $s_p\in\{0,1,2\}$ for every colour pattern $p$ of a vertex towards the roots. Given roots of type $t$, put each vertex of pattern $p$ on side one independently with probability $s_p/2$. An edge between patterns $p,q$ is monochromatic with probability $(s_ps_q+(2-s_p)(2-s_q))/4$. The expected cost is at least $F$.

Let $r_0,r_1,r_2,x,y$ be the samples, let $p,q$ be the patterns of $x,y$, and define, for $\kappa=49$ or $25$, $$R_{t,s}=\mathbf 1[\text{roots have type }t]\,\bigl(\kappa\,\mathbf 1[xy\text{ edge}]\,(s_ps_q+(2-s_p)(2-s_q))-8\bigr).$$ Ordered sampling counts each edge twice, so $$\mathbb E R_{t,s}\ge 8\,\Pr[\text{type }t]\,(\kappa F-1).\tag{1}$$

**Square rows.** Conditionally on the roots, $x$ and $y$ are independent and identically distributed.
So for positive semidefinite $P$, $\mathbb E[\mathbf 1[\text{type }t]\,P_{pq}]\ge0$.
The same holds with one root $r$ and two independent pairs $(a,b),(c,d)$, each classified by its unordered colours to $r$ and its internal colour.

## 3. Theorem A (Round 2)

**Certificate.** Seven cut rows with positive integer multipliers $\lambda_c$, and six positive semidefinite integer matrices: five with three roots, of ranks 20, 12, 16, 14, 4, and one with one root, of rank 11. They are `CUTS49` and `BLOCKS49` in `verify_erdos23.py`. Let $\Phi$ be the sum of $\lambda_cR_c$ and all square rows. Symmetrize over the 120 orderings of the samples.

Exact integer arithmetic gives $$\Phi_{\rm sym}(g)\le 0\quad\text{for each of the 127 admissible colourings } g.\tag{2}$$

**Proof.** Suppose $F>1/49$. Then $G$ has an edge. Delete isolated vertices and renormalize, which can only increase $F$. By (2), $\mathbb E\Phi\le0$. The square rows have nonnegative expectation, so $\sum_c\lambda_c\mathbb E R_c\le0$. By (1) every term of this sum is nonnegative. One of the cuts has root type $(2,2,2)$.

That type has probability at least $\sum_v\mu_v^3>0$, because three equal samples have it when no vertex is isolated. Its term is therefore strictly positive, a contradiction. $\square$

**Sharpness.** In the balanced blowup of $C_7$, pick one vertex from each part at random.
Every two-colouring of a 7-cycle has a monochromatic edge, so the monochromatic edges number at least $(N/7)^2$. Deleting one join attains this.

**Consistency check.** Equality holds in (2) on exactly the 32 colourings that occur in the blowup of $C_7$, and (2) is strict on the other 95.

**Theorems 1 and 2** are immediate consequences. The Bernstein and residual arithmetic of their original proofs is rechecked by the verifier; those proofs are not reproduced here.

## 4. Theorem B (Round 2)

**Certificate.** Cut rows with $\kappa=25$ and nonnegative multipliers, nine positive definite integer matrices, and a positive multiplier for
$$R_T=\tfrac1{6000}-\mathbf 1[v_1v_2v_3v_4v_5v_1\text{ is a closed walk}],\qquad \mathbb E R_T=\tfrac1{6000}-T.$$
The symmetrized sum $\Phi$ is **strictly negative** on each of the 279 admissible colourings.

**Proof.** Suppose $F>1/25$ and $T\le1/6000$. Every cut row has nonnegative expectation by (1), and so do the square rows and $R_T$.
Hence $\mathbb E\Phi\ge0$. But $\Phi_{\rm sym}<0$ on every admissible colouring gives $\mathbb E\Phi<0$, a contradiction. $\square$

No sharpness is claimed for $1/6000$. The conjectured extremal graph, the balanced blowup of $C_5$, has $T=2/625$, so the open range is $T>1/6000$.

## 5. Theorem 3 (Round 1), with a proof independent of the flag certificates for $w>0$

Theorem B implies this result. The Round 1 argument below gives a bound that varies with $T$, so it is kept. For $w>0$ it does not use the flag certificates; the case $w=0$ does (see the qualification).

**Statement.** For triangle-free weighted graphs and $w=T^{1/3}$, where $T$ and $w$ are evaluated at the weights that maximize $F-w$, $F\le m_0+w$ with $m_0=13/500$. In particular $w\le7/500$ gives $F\le1/25$.

**Qualification.** The argument is independent of the flag certificates only for $w>0$ at the maximizing weights. The case $w=0$ (no closed 5-walks, hence no 5-cycles) invokes Theorem A, so that case depends on the Theorem A certificate. A direct note for $w=0$: such a graph has odd girth at least 7 and Theorem A gives $F\le1/49<m_0$. No certificate-free argument for $w=0$ is offered here.

**Proof.** On a fixed graph let the weights maximize $M=F-w$, and suppose $M>m_0$. If $w=0$ then Theorem A gives $F\le1/49<m_0$, so let $w>0$.

*Degrees.* Remove mass $\epsilon$ at a vertex of weighted degree $d$ and renormalize. For small $\epsilon$ only old optimal cuts matter, and each has monochromatic degree at most $d/2$ there. So $F$ has right derivative at least $2F-d/2$, while $w$ has right derivative at most $5w/3$. Maximality gives $d\ge4F-10w/3\ge z:=4m_0$.

Averaging the cuts that isolate a neighbourhood gives $F\le x/2-\mathbb E d^2\le x/2-x^2\le1/16$, where $x=\mathbb E d$. So $\tau:=3w/2<z$.

*Fractional layers.* Pick a random root $v$ and let $D=N(v)$, of mass $d$. Let $C_{vj}$ be the common neighbour mass. Assign the fraction $p_{vj}=\min(1,C_{vj}/\tau)$ of vertex $j$ to $A$, and the rest of the complement of $D$ to $R$. Let $a,r$ be the masses. Splitting a vertex into twins does not change $F$. Triangle-freeness gives $p=0$ on $D$. Since $\tau\le d$, $a\ge\sum_j\mu_jC_{vj}/d\ge z$.

The function $p$ is symmetric, so the expected degree sum over $A$ is $\mathbb E[da]$. Over $D$ it is $\mathbb E[d^2]$. Write $e_S$ and $e_{ST}$ for edge masses inside and between layers.

*Error terms.* From $C(1-C/\tau)\le\tau/4$ we get $\mathbb E e_{DR}\le(1-z)\tau/4$. Expanding $p_jp_k\le C_{vj}C_{vk}/\tau^2$ over edges gives $\mathbb E e_A\le T/(2\tau^2)$. Let $J$ be the least error inside $R$ and $T_R$ its unnormalized closed 5-walk mass. Maximality gives $J\le Mr^2+(rT_R)^{1/3}$. A closed walk survives in $R$ only if its first vertex avoids $D$, so $\mathbb E T_R\le(1-z)T$.

With $r\le1-2z$ and concavity of the cube root, $\mathbb E J\le M\,\mathbb E r^2+\rho w$ for $\rho=9/10$, because $(1-2z)(1-z)<\rho^3$.

*Two cuts.* Isolating $A$ costs $e_A+e_R+e_{DR}$. Putting $A$ and $D$ on opposite sides, with an optimal cut of $R$ in random orientation, costs $e_A+(e_{AR}+e_{DR})/2+J$. The degree sums give $$F\le\mathbb E[d/2-da+2e_A],\qquad 2F\le\mathbb E[da-d^2+2e_{DR}+2J].$$ Add $c=17/20$ times the first to the second. The error terms are absorbed, since $(1-z)\tfrac34+\tfrac{4c}9<2+c-2\rho$.

As $2r^2<2+c$, $M$ may be replaced by $m_0$, leaving $$0\le\mathbb E\bigl[(1-c)da-d^2+cd/2+2m_0r^2-(2+c)m_0\bigr],\qquad r=1-d-a.$$ The bracket is convex in $a$, so it is largest at $a=z$ or $a=1-d$.

Maximizing over real $d$, the terms before $-(2+c)m_0$ are at most $$\frac{((1-c)z+c/2-4m_0(1-z))^2}{4(1-2m_0)}+2m_0(1-z)^2\quad\text{or}\quad\frac{(1-c/2)^2}{4(2-c)}.$$ Both are strictly below $(2+c)m_0$, a contradiction. $\square$

## 6. Order-six obstruction (Round 1, rechecked)

**Statement.** The 38 positive integer weights `samples` on six-vertex triangle-free graphs, normalized and randomly relabelled, have these properties:

* All moment matrices with 0, 2 or 4 roots and two disjoint extensions of equal size are positive definite on the flags that occur.
* Every conditional degree given five vertices is at least $1825023597/6493376905>4\cdot93/2000$.
* Every four-root recolouring ratio is at least $3728561333/80150983996>93/2000$.

So no nonnegative combination of those rows can prove $F\le93/2000$. In particular they cannot prove $1/25$.

**Proof.** The first two items are finite exact computations. For the third, the ratio is a cost divided by a flip budget. The verifier enumerates every active set $S$ of patterns. The budget is maximized by the half-integral recursion described below: either all weights are one half, or some loopless pattern has weight one and its neighbours have weight zero, and the rest is handled the same way.

The recolouring cost is minimized over every split of $S$, with the pattern carrying a loop tried on either side or as a fair coin. $\square$

**Standalone definitions (the implemented family).** Fix a four-root flag $k$ (one orbit representative of a labelled 4-vertex graph).

Its extensions by one vertex are the *patterns* $a=1,\dots,n$, with weights $m_a\ge0$ (total weight of samples whose fifth vertex has pattern $a$) and a symmetric matrix $W_{ab}$ (total weight of samples whose fifth and sixth vertices have patterns $a,b$ and are adjacent). Pattern $a$ is *loopless* if $W_{aa}=0$, and $a\sim b$ means $a,b$ share no root neighbour.

* *Admissible recolouring row.* For an active set $S$ of patterns, $E(S)=\sum_{a,b\in S}W_{ab}$ (ordered pairs), and the cost of a split $S=A\sqcup(H\setminus A)\sqcup(S\setminus H)$ is $2(E(A)+E(H\setminus A))+E(S)-E(H)$, where $H=S$, or $H=S$ minus the loop-carrying root pattern, or the coin case $H=\emptyset$ with cost $E(S)$.

  The row's numerator is $\mathrm{ext}(S)+\min$ over splits, where $\mathrm{ext}(S)$ is the edge weight between $S$ and its complement.

  (The verifier also uses $W_{11}$ for the loop pattern, but only to skip sets $S$ that cannot lower the running minimum; it is not part of the numerator.)

* *Flip budget.* $B(S)=2\max\sum_{a\in S}m_ax_a$ over $x\in[0,1]^S$ with $x_a+x_b\le1$ whenever $a\sim b$ in $S$, where a looped pattern has $2x_a\le1$. The factor 2 is included in $B(S)$, which is the quantity `B[S]` in the code.

  The ratio is numerator$/(4B(S))$.

* *Half-integrality.* The constraints define the fractional stable-set polytope, whose vertices are half-integral with values in $\{0,\tfrac12,1\}$ (Nemhauser and Trotter). Since every $m_a\ge0$, the maximum is attained at a maximal vertex, where every pattern at value 0 has a neighbour at value 1.

  Such a vertex is fixed by its set $I$ of weight-one patterns, which is independent and contains no looped pattern; the patterns outside $I$ and its neighbours sit at $\tfrac12$. Half-integrality does not propagate along a whole component: a looped pattern next to a loopless one can take values $(\tfrac12,0)$.

  The recursion in the verifier picks a weight-one pattern, deletes it and its neighbours, and recurses, ending with all remaining patterns at $\tfrac12$. This enumerates every such vertex.

The script `verify_erdos23.py` validates this implemented family: it checks the ratio bound for every $S$ and every split in it, for every orbit of four-root flags. It does not prove that this family equals the full row system of the original solver, and the claim is limited accordingly.

This is a statement about one row system, not about graphs. It does not conflict with Theorems A or B, which use the common-neighbour colour or an extra hypothesis.
The row definitions are taken from Round 1. This round reran the exact check but did not rederive every row from the original solver source.

## 7. Audit notes

* **Unsound solver option.** In the search code used to find the certificates, one cut state bounds the residual part by $\tfrac2{21}(h^2/2-2e_H)$. That bound is tangent to the seven-cycle case. For triangle-free graphs it is false, as the balanced blowup of $C_5$ shows ($2/210<1/25$). Outputs that use this state with its default constant prove nothing for triangle-free graphs.

  The Theorem B certificate contains only the genuine cuts of Section 2.

* **Kernel directions.** Rounding Theorem A first failed because three matrices have forced null vectors beyond those visible on $C_7$. Projecting them out exactly gave the present certificate.

* **Round 1 proofs.** The proof of Theorem 3 was rechecked line by line and no gap was found.

  Theorems 1 and 2 no longer rely on their original proofs.

## 8. Scope and boundaries

| Item | Exact Python | Lean 4 | Written proof |
|---|---|---|---|
| Theorem A, matrices positive semidefinite | yes | yes, for all integer vectors | n/a |
| Theorem A, inequality (2) on the 127 listed colourings | yes | yes | n/a |
| Theorem A, the list of 127 is complete | yes | not needed: `enumA_ok` and `enumB_ok` cover all admissible 5-point colourings directly, without the 127-entry list | n/a |
| Theorem A, from (2) to graphs | n/a | yes (`Erdos23EndToEnd.lean`) | Sections 2 and 3 |
| Every two-colouring of $C_7$ has a monochromatic edge; blow-up sharpness | yes | yes | n/a |
| Theorem B, graph statement | yes | yes (`Erdos23EndToEnd.lean`) | Sections 2 and 4 |
| Theorem 3 numerical comparisons | yes | yes | Section 5 |
| Round 1 curve polynomials (Bernstein signs) | yes | signs yes; match to original curve expressions **no** | not included |
| Order-six obstruction | yes | **no** | Section 6 |

**Lean files.** Two files are provided.

`Erdos23EndToEnd.lean` (310,890 bytes) has zero imports, no `sorry`, no `axiom` and no `native_decide`. Its axioms are `propext`, `Classical.choice`, `Quot.sound` only, on Lean 4.36.0 and 4.37.1. For arbitrary finite simple graphs `(N : Nat) (adj : Fin N -> Fin N -> Bool)` it proves:

* `erdos_odd_girth_7_bipartization` (Theorem A): triangle-free and 5-cycle-free implies a 2-colouring `S` with `49 * monoEdges N adj S <= N * N`.

* `c7_blowup_sharp`: the balanced $C_7$ blow-up on $7m$ vertices is simple and free of triangles and 5-cycles, every 2-colouring leaves at least $m^2$ monochromatic edges, and some 2-colouring leaves exactly $m^2$.

* `erdos23_low_c5_bipartization` (Theorem B), with `erdos23_low_c5_bipartization_ordered`, `orderedC5_eq` and `orderedMonoPairs_eq`: triangle-free and `60000 * countC5 N adj <= N ^ 5` implies a 2-colouring with `25 * monoEdges N adj S <= N * N`.

Here `countC5` counts 5-cycle subgraphs once each, and `orderedC5 = 10 * countC5`, so this is ordered closed-walk density at most $1/6000$.

`Erdos23Bounds.lean` holds auxiliary Gram, Bernstein and curve arithmetic (Round 1 curve polynomials and the Theorem 3 numerical comparisons).

**Outside Lean.** (i) The correspondence between the supplied Bernstein coefficient lists and the original curve expressions is not formalized. (ii) The order-six obstruction (Section 6) is checked only by the Python verifier. (iii) Theorem 3 is formalized only as numerical comparisons, not as a graph statement.

Numerical observations only, not theorems:

* With the 20 cuts found, the order-five method stops working between $T=1/6000$ and $T=1/5400$. More cuts might move this.
* An order-six triangle-free search at $1/23.5$ ended with a negative margin, about $-0.0028$, and certifies nothing.

Open: triangle-free graphs with $T>1/6000$, that is, the conjecture itself. No unconditional triangle-free constant is claimed here.

## 9. Verification receipts

| Command | Result |
|---|---|
| `python3 -I -B verify_erdos23.py` | exit 0, `ALL EXACT CHECKS PASSED` |
| `python3 -I -O -B verify_erdos23.py` | exit 0, byte-identical output |
| `python3 -I -B -W error verify_erdos23.py` | exit 0, byte-identical output |
| Lean 4.36.0 on `Erdos23Bounds.lean` | exit 0, 0 errors, 0 warnings |
| Lean 4.37.1 on `Erdos23Bounds.lean` | exit 0, 0 errors, 0 warnings |
| Lean 4.36.0 and 4.37.1 on `Erdos23EndToEnd.lean` | clean, standard axioms only |

* The verifier uses the standard library, integers and `Fraction` only. It has no floats and no `assert` statements, and raises `RuntimeError` on failure.

* Three tampering tests (a changed multiplier, changed matrix entries, a threshold of 1/4000) were all rejected.

* The Lean file has no imports, no `sorry` and no `native_decide`. Kernel evaluation is used for the finite checks.

  `#print axioms` shows at most `propext`, `Classical.choice` and `Quot.sound`. The printed lists differ slightly between the two versions, so no `#guard_msgs` is used.
