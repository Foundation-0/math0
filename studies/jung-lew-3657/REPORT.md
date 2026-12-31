# Generic $d$-rigidity of complete multipartite graphs: classification for $2\le d\le 8$ and exact obstructions in dimensions 9 to 13

All certificates in this study use exact integer and rational arithmetic. Every shipped script contains zero floating-point literals and zero bare `assert` statements. The question is issue #3657 on solved-conjectures, posed by Jung and Lew, who record the case $k\ge3$ as open.

## 1. Summary of results

**Status: resolved for every $2\le d\le 8$, every $k$ and all part sizes (Theorem B). The reduced dimension-9 window is completely classified (Section 5.1). The general criterion for $d\ge10$ is unresolved.**

- **Theorem B ($2\le d\le8$, computer-assisted).** After coning away singleton parts, $K$ is $d$-rigid iff the Maxwell count holds, every pair condition holds, and $(d',t)\neq(8,\{10,6,4\})$.

- All $91{,}977$ window tuples are decided by exact certificates: $91{,}648$ rigid, $329$ flexible.

- **Unique reduced exception.** $K_{10,6,4}$ at $d=8$ is Maxwell-tight and passes every pair condition, yet its exact rational rank is $123$ against the target $124$. It is the only such exception for $d\le8$.

- **Dimension 9.** The reduced window has exactly four exceptions to Maxwell plus pairs: $K_{12,6,5}$, $K_{13,6,5}$, $K_{14,7,4}$, $K_{15,7,4}$ (Section 5.1).

- With singleton parts allowed, $K_{10,6,4,1}$ is a smaller inherited example, exact rank $143$ against $144$.

- **Dimensions 10 to 12.** $K_{15,7,5}$, $K_{13,7,7}$, $K_{21,8,6}$ and $K_{15,6,6,2}$ pass Maxwell and every pair condition yet are flexible (Section 5.2), so the $d\le8$ formula does not extend verbatim.

- **Dimension 13.** $K_{17,7,4,4}$ passes every pair condition, admits no overlap obstruction and is not Maxwell-tight, yet its exact rational rank is $324$ against $325$ (Section 5.3).

- The pairwise, overlap and tight-split conditions are jointly insufficient as written.

- **Scope.** The study leaves the general $d\ge10$ criterion unresolved. It does not claim that every remaining window tuple is open: individual instances admit other tests, the reduced $d=9$ window is settled completely, and the $d=13$ instance $K_{17,7,4,4}$ is settled here.

- **Receipts.** `verify_jung_lew_3657.py`: 1348 checks, 0 failures. `independent_recheck.py` (zero shared code): 3803 checks, 0 problems, 76 primal witnesses.

- `verify_extensions.py`: 74 checks, 0 failures. `mutate_jung_lew_3657.py`: 30/30 mutants killed. 3-mode parity: 12/12 runs exit 0 with empty stderr and byte-identical stdout (Section 8).

- **Novelty tags.** The Gale/stress identity, the realisation lemma, the reduction rules R0-R3, Raymond merging, and the split-stress mechanism of Lemma Q are standard (N0).

- The split stress is Bolker-Roth Theorem 1 (Section 4.6). Provisional credit (N1_provisional) is kept only for the multipartite formulations of Lemmas P, O and Q, the finite window reduction, the explicit exception lists, the $2\le d\le8$ and $d=9$ classifications, and the $d=13$ obstruction (Section 7).

## 2. Setting and notation

- A *framework* is a pair $(G,p)$ with $p:V\to\mathbb R^d$ and $N=|V|$.

- The rigidity matrix $R_G(p)$ has, in the row for edge $uv$, the entries $p_u-p_v$ in the $u$-block and $p_v-p_u$ in the $v$-block.

- **Hypotheses used throughout.** If $N\ge d+1$ and $p$ affinely spans $\mathbb R^d$, then $\operatorname{rank}R_G(p)\le dN-\binom{d+1}2$.

- Equality holds at some, equivalently at a generic, $p$ exactly when $G$ is *$d$-rigid* (Asimow-Roth, quoted as Theorems 4.1-4.2 in Sun-Ye, arXiv:1011.3208).

- If $N\le d+1$, generic points are affinely independent and $G$ is $d$-rigid iff it is complete.

- $K=K_{n_1,\dots,n_k}$ has parts $V_1,\dots,V_k$ with $|V_i|=n_i\ge1$ and edges exactly between different parts.

- Put $c:=\sum_i\binom{n_i}2$ (same-part pairs, the non-edges), so $|E|=\binom N2-c$, and $m:=N-d-1$ for $N\ge d+1$.

- **Maxwell count:** $|E|\ge dN-\binom{d+1}2 \iff c\le\binom{m+1}2$.

- $h(d):=\binom{d+2}2$ for $d\ge3$, and $h(2):=7$.

- **Window:** $W_d:=\{$multisets $t$ with all parts $\ge2$, Maxwell for $d$, $d+2\le N<h(d)\}$.

## 3. Prior art and attribution

All references below are public. The Whiteley 1984 and Raymond 1984 full texts were **not** checked locally; their statements are taken from Jung-Lew, from Sun-Ye and from the issue text, and only the directions proved here are used.

| Source | Content used |
|---|---|
| Jung-Lew, arXiv:2504.01181, Thm 1.3 and §7 | For $n,m\ge2$, $K_{n,m}$ is $d$-rigid iff $n,m\ge d+1$ and $n+m\ge\binom{d+2}2$ (crediting Whiteley and, independently, Raymond, following Bolker-Roth). §7 records the $k\ge3$ problem as open. |
| Bolker-Roth (1980), Thm 1 and Thm 10 | Theorem 1: the zero-row-sum and zero-column-sum stress construction on a complete bipartite subgraph, extended by zero. Theorem 10: the stress-space dimension of $K_{A,B}$ via tensor squares; its $Q(C)$ consists of quadrics on the affine span of the original points. |
| Sun-Ye, arXiv:1011.3208, Thms 4.1-4.2, 6.1, Prop 5.3 | Asimow-Roth criteria; coning (Connelly-Whiteley); the balanced-join quadric rigidity matrix of Proposition 5.3. |
| Raymond, Structural Topology 10 (1984), Thm 5 | The sufficient whole-part bipartition and its spanning-subgraph proof (one-way result). Full text not checked locally. |
| Whiteley, Pacific J. Math. 110 (1984), Thm 1 | Geometric infinitesimal-motion criteria for sides at least 2 and $d>1$. Full text not checked locally; the generic numerical iff is taken from Jung-Lew Thm 1.3. |
| Connelly-Gortler-Theran, arXiv:2105.01389 | Global rigidity of $K_{m,n}$; §4 uses two separate side Gale duals and a lifted Veronese configuration, a different construction from a single joint Gale configuration. |
| Jordan, EGRES QP 22-02 (2022) | Global iff for $K_{m,n}$ on at least three vertices; strictly stronger than rigidity. |
| Carlini-Catalisano-Geramita, arXiv:0909.3802 | Generic degree-two dimension of unions of linear spaces (Thms 3.2, 4.2); supports the overlap bound but does not furnish the off-diagonal classification. |
| Krivelevich-Lew-Michaeli, arXiv:2311.14451 | Sufficient rigid-partition theorem; no competing multipartite classification. |
| Garamvolgyi-Jackson-Jordan-Villanyi, arXiv:2511.00298 | Discusses the complete tripartite graphs $K_{m,m,d-2}$ and $K_{m,m,d-1}$ for related matroids and explicitly connects completability to bar-joint rigidity. These examples do not give a competing bar-joint classification of $K_{n_1,\dots,n_k}$. |

## 4. Proofs

### 4.1 Proposition 1 (Gale/stress identity), tag N0

Let $N\ge d+1$ and let $p$ affinely span $\mathbb R^d$. Let $\hat P=[\,p\mid\mathbf 1\,]$ (rank $d+1$).

Let $K\in\mathbb R^{N\times m}$ have columns forming a basis of $\ker\hat P^{\mathsf T}$; its rows $k_u\in\mathbb R^m$ are the **Gale vectors**.

Let $\operatorname{Gale}(p)$ be the $c\times\binom{m+1}2$ matrix whose row for a same-part pair $\{u,v\}$ is the coordinate vector of $S\mapsto k_u^{\mathsf T}Sk_v$ on symmetric $m\times m$ matrices. Then:

$$\operatorname{rank}R_K(p)=dN-\tbinom{d+1}2-c+\operatorname{rank}\operatorname{Gale}(p).$$

*Proof.* (1) A stress $\omega$ of $(K_N,p)$ corresponds bijectively to the symmetric $\Omega$ with $\Omega_{uv}=-\omega_{uv}$ off-diagonal and $\Omega_{uu}=\sum_v\omega_{uv}$; the stress condition is $\Omega\hat P=0$.

(2) Such $\Omega$ are exactly $KSK^{\mathsf T}$ with $S$ symmetric, uniquely, since $K$ has full column rank.

(3) A stress of $(K,p)$ vanishes on non-edges, i.e. $k_u^{\mathsf T}Sk_v=0$ on same-part pairs, so $\dim\operatorname{Stress}(K,p)=\binom{m+1}2-\operatorname{rank}\operatorname{Gale}(p)$.

(4) Stresses form the left kernel of $R_K(p)$. (5) $\binom N2-\binom{m+1}2=dN-\binom{d+1}2$. ∎

A change of basis $K\to Kg$ acts by the invertible map $S\mapsto gSg^{\mathsf T}$, so $\operatorname{rank}\operatorname{Gale}(p)$ is basis-free.

**Corollary:** $(K,p)$ is infinitesimally rigid iff $\operatorname{Gale}(p)$ has full row rank $c$, which forces $c\le\binom{m+1}2$ (Maxwell).

*Attribution note.* Bolker-Roth's $Q(C)$ (their Theorem 10) counts quadrics on the affine span of the **original** points.

Proposition 1 imposes bilinear conditions on **Gale rows**; even vanishing on each individual Gale vector is not required in general. These are different spaces, and this report does not identify them. The identity itself is the standard Gale-dual stress description.

*Machine check [G]:* the identity holds exactly over $\mathbb Q$ on 8 sample frameworks, for example $K_{2,2,2}$ in $d=3$ (rank 12) and $K_{5,2,2}$ in $d=3$ (rank 21).

### 4.2 Lemma G (projective realisation + modular lift), tag N0

Let $N\ge d+2$, $m=N-d-1$, and let $X_0\in\mathbb Z^{N\times m}$ be arbitrary (it need not satisfy $\sum_u k_u=0$).

If the integer matrix $M(X_0)$ of rows $\mathrm{sym}(x_u,x_v)$ over same-part pairs has rank $c$ modulo the prime $\ell=2^{61}-1$, then $K$ is $d$-rigid.

*Proof.* (1) Some $c\times c$ minor is nonzero mod $\ell$, hence nonzero in $\mathbb Z$, so the polynomial $F(X)$ satisfies $F(X_0)\ne0$.

(2) The conditions $F(X)\ne0$ and $\operatorname{rank}X_{-u}=m$ for all $u$ are Zariski-open and nonempty (Vandermonde rows give the second), so some rational $X$ satisfies all of them.

(3) $W:=\ker X^{\mathsf T}$ has dimension $d+1$ and is contained in no coordinate hyperplane, so some $\lambda\in W$ has every $\lambda_u\ne0$.

(4) Rescaling rows by $\lambda_u$ gives $\mathbf 1^{\mathsf T}X'=0$ and $\mathbf 1\in(\operatorname{col}X')^\perp$.

(5) A basis of that orthogonal complement supplies a spanning rational placement $p$ whose Gale matrix is $X'$.

(6) The rows of $\operatorname{Gale}(p)$ are nonzero multiples $\lambda_u\lambda_v$ of the rows of $M(X)$, so $\operatorname{rank}\operatorname{Gale}(p)=c$ and Proposition 1 gives rigidity at a rational $p$. ∎

$\ell$ is certified prime by deterministic Miller-Rabin with bases $\le41$, valid for $n<3.3\cdot10^{24}$.

*Independent oracle:* `independent_recheck.py` certifies the same rigid tuples by the **primal** matrix at an explicit integer $p$, with rank mod $q=2^{31}-1$ ($q$ prime by trial division) equal to $dN-\binom{d+1}2$; rank mod $q$ at the maximum gives rigidity.

### 4.3 Lemma R (reduction rules), valid for all $d$, tag N0

- **R0' ($d=1$):** 1-rigid iff connected iff $k\ge2$ or $N\le1$.

- **R0 ($N\le d+1$):** $d$-rigid iff complete iff all parts are singletons.

- **R1 (coning).** If $n_i=1$ and $d\ge2$, then $K=\operatorname{cone}(K-V_i)$, so $K$ is $d$-rigid iff $K-V_i$ is $(d-1)$-rigid (Connelly-Whiteley, Sun-Ye Thm 6.1).

- **R2 (Maxwell).** If $N\ge d+1$ and $c>\binom{N-d}2$, then $K$ is not $d$-rigid.

- **R3 (predecessors).** Assume no singletons, Maxwell, and $N\ge d+2$. Then $n_i\le N-d-1$ for all $i$ (a part $\ge N-d$ would consume the whole Maxwell allowance).

- (a) If deleting one vertex from $V_i$ leaves a $d$-rigid graph, so does $K$: the vertex returns with degree $N-n_i\ge d+1$ and 0-extension preserves rigidity.

- (b) If merging two parts gives a $d$-rigid graph, then $K$ is $d$-rigid, the merged graph being a spanning subgraph.

- **R4 (Raymond merging + Jung-Lew Thm 1.3).** If there are no singletons, Maxwell holds and $N\ge h(d)$, then $K$ is $d$-rigid.

*Proof of R4.* Choose $n_1=\max_i n_i$. If $n_1\ge d+1$, take $A=V_1$; its complement has size $\ge d+1$ by R3.

Otherwise every $n_i\le d$; accumulate whole parts into $A$ up to the first sum $\ge d+1$, which is at most $2d$, leaving $N-|A|\ge h(d)-2d\ge d+1$ (for $d\ge3$ the margin is $d(d-3)/2\ge0$; at $d=2$, $7-4=3$).

Then $K\supseteq K_{A,\bar A}$ spanning with both sides $\ge d+1$ and $N\ge\binom{d+2}2$, so $K_{A,\bar A}$ is $d$-rigid by Jung-Lew Thm 1.3, hence so is $K$. ∎

$h(2)=7$ because $K_{2,2,2}$ has $N=6$ but no valid bipartition; it is 2-rigid by a window certificate.

### 4.4 Lemma P (pair obstruction), all $d$, tag N1_provisional (elementary)

Let $i\ne j$, $r=N-n_i-n_j$, and $\delta:=d-r\ge2$. If $K$ is $d$-rigid, then $K_{n_i,n_j}$ is $\delta$-rigid.

Hence, with $n_i,n_j\ge2$, it is necessary that $n_i,n_j\ge\delta+1$ and $n_i+n_j\ge\binom{\delta+2}2$.

*Proof.* (1) For any graph $G$ and vertex $v$, $G\subseteq\operatorname{cone}_v(G-v)$ on the same vertex set, so if $G$ is $e$-rigid with $e\ge2$ then $G-v$ is $(e-1)$-rigid by coning.

(2) Delete the $r$ vertices outside $V_i\cup V_j$ one at a time; before each deletion the current dimension is at least $\delta+1\ge3$. The result is that $K_{n_i,n_j}$ is $\delta$-rigid.

(3) Apply Jung-Lew Thm 1.3. ∎

The case $\delta=1$ gives nothing, since $K_{a,b}$ is connected. Under Maxwell with no singletons the min-side condition $n_i\ge\delta+1$ is automatic, so only $n_i+n_j\ge\binom{\delta+2}2$ needs testing.

### 4.5 Lemma O (overlap certificate), all $d$, tag N1_provisional

Let $T$ be a set of at most 3 parts and $a_i:=\min(n_i,m)$. For an ordering $(i_1,\dots,i_t)$ of $T$ put:

$$UB=\sum_s\Big[\tbinom{a_{i_s}+1}2-g_s\Big],$$

where $g_s$ is the maximum of the pairwise terms $\binom{z_{sj}+1}2$ and the triple terms $\binom{z_{sj}+1}2+\binom{z_{sl}+1}2-\binom{t_{sjl}+1}2$ over $j,l<s$, with $z_{sj}=\max(0,a_{i_s}+a_{i_j}-m)$ and $t_{sjl}=\max(0,a_{i_s}+a_{i_j}+a_{i_l}-2m)$.

**Empty penalty sets contribute $g_s=0$** (the penalties are initialised to zero). Let $UB_T$ be the minimum of $\binom{m+1}2$ and of $UB$ over all orderings. If $\sum_{i\in T}\binom{n_i}2>UB_T$, then $K$ is not $d$-rigid.

*Proof.* (1) The row of a same-part pair $\{u,v\}\subseteq V_i$ is the symmetric tensor $k_u\odot k_v\in\operatorname{Sym}^2L_i$, where $L_i=\operatorname{span}\{k_u:u\in V_i\}$.

(2) Using $\operatorname{Sym}^2A\cap\operatorname{Sym}^2B=\operatorname{Sym}^2(A\cap B)$ and the dimension chain for a sum of subspaces, the intersection $\operatorname{Sym}^2L_{i_s}\cap\sum_{j<s}\operatorname{Sym}^2L_{i_j}$ contains the stated pair and triple squares, giving the upper bound with the *actual* intersection dimensions.

(3) **Openness (constant-rank chart argument).** On an affine-minor chart fix a rational Gale basis and maximal independent row subsets in each part; if $U_i$ has those basis vectors as columns, the triple intersection dimension equals the nullity of a fixed block matrix with columns $[U_i,-U_j,0;\ U_i,0,-U_l]$ (and $[U_i,-U_j]$ for pairs).

All column counts are fixed, the ordinary dimension lower bounds are attained by generic independent blocks chosen transverse to the previous intersections, and simultaneous attainment plus all row-deletion ranks hold on a finite intersection of nonempty open sets.

Row rescaling and common basis changes preserve these dimensions, so only the realisation steps of Lemma G are needed.

(4) On that set the $\sum_T\binom{n_i}2$ rows of $T$ span at most $UB_T$ dimensions, so $\operatorname{rank}\operatorname{Gale}(p)<c$.

(5) That open set meets the dense open set where $\operatorname{rank}R_K$ is maximal, so the generic rank is below $dN-\binom{d+1}2$. ∎

For at most three parts the bound simplifies to the ambient cap on $\sum_i D(a_i)-\sum_{i<j}D((a_i+a_j-m)_+)+D((a_1+a_2+a_3-2m)_+)$ with $D(r)=\binom{r+1}2$ and $x_+=\max(x,0)$, omitting the last term for fewer than three parts; this removes all order dependence.

**For $d\le8$, flexibility never rests on Lemma O alone:** every flexible window tuple is re-proved by Lemma P or Lemma Q in the recheck.

### 4.6 Lemma Q (split self-stress), all $d$: mechanism N0 (Bolker-Roth Thm 1), multipartite application N1_provisional

Let $N\ge d+2$ and $m=N-d-1$. Suppose the parts split into two groups $\mathcal G_1,\mathcal G_2$ with union sizes $A$ and $B_0$.

Choose nonzero affine dependencies $\alpha,\beta$ on opposite sides, padded by zeros. Regardless of the affine span, the symmetric matrix

$$\Omega=\alpha\beta^{\mathsf T}+\beta\alpha^{\mathsf T}$$

is nonzero, vanishes within each side, and kills $[\,p\ \mathbf 1\,]$.

So $-\alpha_u\beta_v$ on cross edges, zero elsewhere, gives an equilibrium stress at **every** placement, and tensor products of bases give at least

$$F=(A-d-1)(B_0-d-1)$$

independent stresses whenever both sides are at least $d+2$.

**This is exactly the zero-row-sum and zero-column-sum stress construction of Bolker-Roth Theorem 1**, applied to the complete bipartite subgraph on the two unions and extended by zero; the credit for the mechanism is theirs (N0).

With surplus $s=|E|-B$ where $B=dN-\binom{d+1}2$, the rank is at most $B-(F-s)$ at every affinely spanning placement, and generic flexibility follows by the generic rank criterion.

For spanning $p$, writing $\alpha=Z\ell_1$, $\beta=Z\ell_2$ recovers the Gale-space form: if $K$ is **Maxwell-tight** ($c=\binom{m+1}2$) and both group unions have size $\le m-1$, the reducible quadric $\ell_1\ell_2$ annihilates every same-part pair and forces rank $\le B-1$.

**Sun-Ye Proposition 5.3 (arXiv:1011.3208) detects the same obstruction by row count.** For a balanced join with sides $A,B_0\ge d+1$ their quadric rigidity matrix has $N+|E|-AB_0$ rows versus $\binom{d+2}2$ columns, and columns minus rows equals $F-s$.

For $K_{10,6,4}$ at $d=8$ that is **45 columns against 44 rows**, so the mechanism and the flexibility of this graph are immediate applications of older results. What still requires work is the Maxwell-plus-pairs comparison and the uniqueness of the exception.

**Exhaustive tight-split list (all parts at least 2).** For $3\le k\le4$, $2\le d\le12$, minimum part size **2**, the Maxwell-tight split tuples that pass *every* pair condition are exactly: none for $d\le7$; $(10,6,4)$ at $d=8$; $(12,6,5)$ at $d=9$; $(15,7,5)$ at $d=10$; $(13,7,7)$ at $d=11$; $(15,6,6,2)$ and $(21,8,6)$ at $d=12$.

The exhaustive search uses the separate bound $2N\le(d+2)^2-\binom{d+1}2$ that a tight split forces.

**With singleton parts allowed the list is not exhaustive**: it omits $(12,6,5,1)$ at $d=10$, $(15,7,5,1)$ at $d=11$, $(13,7,7,1)$ at $d=12$, and $(10,6,4,1)$ at $d=9$, each singleton-augmented from a listed tuple. None of the listed tuples has $N\ge h(d)$, consistent with R4.

### 4.7 Theorem A (all $d\ge2$): reduction to a finite window

Let $K$ be arbitrary and repeatedly cone away singleton parts (R1) while the dimension is $\ge2$, giving $(d',t)$ with $N'=\sum t$.

**The case $N'=0$ is discharged first**: the empty remainder is rigid by the vacuous convention, and no window reference is made for it.

- **(a) Necessary conditions** for $d'\ge2$, $t\neq\emptyset$: $N'\ge d'+2$ (R0); Maxwell (R2); every pair condition (Lemma P); no Lemma O or Lemma Q obstruction.

- **(b) Sufficient condition:** $t$ has no singletons, Maxwell holds and $N'\ge h(d')$ (R4).

- **(c) Finite reduction.** The $d$-rigidity of all complete multipartite graphs is determined by R0-R4 together with the finite sets $W_{d'}$, $d'\le d$.

$|W_d|$ for $d=2,\dots,8$: $2, 9, 78, 503, 2744, 14386, 74255$. Tags: (a) and (b) are N0 or elementary; (c) is N1_provisional (elementary).

### 4.8 Theorem B (complete classification for $2\le d\le 8$), tag N1_provisional, computer-assisted

Let $2\le d\le8$, let $K$ have $s$ singleton parts, $j=\min(s,d-1)$, $d'=d-j$, and let $t$ be the parts left after deleting $j$ singletons, with $N'=\sum t$ (the case $N'=0$ is rigid and discharged before any window reference).

- If $d'=1$: $K$ is $d$-rigid iff $t$ has $\ge2$ parts or $N'\le1$.

- If $d'\ge2$: $K$ is $d$-rigid iff all of the following hold: (i) $N'\ge d'+2$; (ii) $\sum_i\binom{t_i}2\le\binom{N'-d'}2$; (iii) for all $i\ne j$ with $\delta_{ij}:=d'+t_i+t_j-N'\ge1$: $t_i+t_j\ge\binom{\delta_{ij}+2}2$; (iv) $(d',t)\ne(8,\{10,6,4\})$.

*Proof.* The "not rigid" branches are sound for every $d$: R0, R2, Lemma P, and Lemma Q for $(8,\{10,6,4\})$.

For the "rigid" branch, $d'=1$ is R0'; $N'\ge h(d')$ is R4; otherwise $t\in W_{d'}$ with $d'\le8$, and `verify_jung_lew_3657.py` decides every window tuple in order of increasing $(N,k)$ by exactly one of PRED (R3), FLEX (Lemma O, re-proved by P or Q) or WIT (Lemma G), then checks the decided table equals (i)-(iv) on all of $W_{d'}$.

`independent_recheck.py` re-derives the same table by primal-rank witnesses and Lemma P/Q. Bookkeeping at $N'\le d'+1$ is a finite case analysis, machine-checked on all tuples with singletons included. ∎

**Certificate counts (verifier [W]):**

| $d$ | window | PRED | FLEX (2-part / 3-part) | WIT |
|---|---|---|---|---|
| 2 | 2 | 1 | 0 | 1 |
| 3 | 9 | 8 | 0 | 1 |
| 4 | 78 | 73 | 3 (3/0) | 2 |
| 5 | 503 | 486 | 12 (12/0) | 5 |
| 6 | 2744 | 2697 | 36 (36/0) | 11 |
| 7 | 14386 | 14279 | 87 (87/0) | 20 |
| 8 | 74255 | 74028 | 191 (190/1) | 36 |

Flexible window tuples with $k\ge3$: none for $d\le5$; $(8,6,2)$, $(7,7,2)$ at $d=6$; twelve tuples at $d=7$; 45 tuples at $d=8$ (listed verbatim in the verifier output), all explained by Lemma P except $(10,6,4)$.

Named consequences: $K_{2,2,2}$ is 2- and 3-rigid; $K_{4,4}$ is not 3-rigid; $K_{8,6,2}$ and $K_{7,7,2}$ are not 6-rigid; $K_{10,6,4}$ is not 8-rigid although it passes Maxwell and every pair condition.

### 4.9 Proposition S (scope guard), tag N1_provisional

For each $(d,t)\in\{(9,\{12,6,5\}),(10,\{15,7,5\}),(11,\{13,7,7\}),(12,\{21,8,6\}),(12,\{15,6,6,2\})\}$, conditions (i)-(iv) hold yet $K_t$ is not $d$-rigid.

The verifier's [S] loop checks all five tuples, including the four-part example whose 3-part certificate is the sub-triple $(15,6,6)$. No claim is made for $d\ge9$ beyond Theorem A, Lemmas P/O/Q and the settled instances of Section 5.

## 5. Higher-dimensional findings

### 5.1 The reduced dimension-9 window is completely classified

Every tuple at $d'=9$ was certified. Exactly four pass Maxwell and all pair conditions yet fail rigidity; each admits a split at the largest part, and each has a positive three-part overlap excess equal to its deficit.

Exact rational ranks are certified in `verify_extensions.py` [E1] at explicit integer frameworks, confirmed modulo two primes.

| Parts | $N$ | Edges | Target | Surplus $s$ | $F$ | Exact rank | Deficit |
|---|---:|---:|---:|---:|---:|---:|---:|
| 12,6,5 | 23 | 162 | 162 | 0 | 2 | 160 | 2 |
| 13,6,5 | 24 | 173 | 171 | 2 | 3 | 170 | 1 |
| 14,7,4 | 25 | 182 | 180 | 2 | 4 | 178 | 2 |
| 15,7,4 | 26 | 193 | 189 | 4 | 5 | 188 | 1 |

The first is the unique tight reduced example; the other three lie outside Lemma Q's tightness hypothesis and are caught by the split count $F$ exceeding the surplus.

For the raw dimension-9 question, **$K_{10,6,4,1}$ on 21 vertices** is smaller: its pair tests pass and its exact rank is $143$ against $144$, coning the dimension-8 failure (certified in [E2] together with $K_{10,6,4}$ at rank $123$ against $124$).

With two or more singleton removals the reduced dimension is at most 7, so there is no further inherited exception under the size and Maxwell guards.

### 5.2 Counterexamples in dimensions 10 to 12

All five named higher-dimensional examples are flexible, with exact rational ranks certified at explicit frameworks:

| $d$ | Parts | $N$ | Edges | Target | $F$ | Exact rank | Deficit |
|---:|---|---:|---:|---:|---:|---:|---:|
| 10 | 15,7,5 | 27 | 215 | 215 | 4 | 211 | 4 |
| 11 | 13,7,7 | 27 | 231 | 230 | 2 | 228 | 3 |
| 12 | 21,8,6 | 35 | 342 | 342 | 8 | 334 | 8 |
| 12 | 15,6,6,2 | 29 | 270 | 269 | 2 | 267 | 3 |

Each passes Maxwell and every pair condition, so the Theorem B formula says "rigid" for all of them. The four-part example $(15,6,6,2)$ is checked in the verifier's [S] loop and its flexibility is driven by the triple $(15,6,6)$ inside it.

### 5.3 $K_{17,7,4,4}$ at $d=13$: pairwise + overlap + tight-split are jointly insufficient

Take $d=13$ and $t=(17,7,4,4)$. Then $N=32<h(13)=105$, $m=18$, $c=169<171=\binom{m+1}2$ (not Maxwell-tight, so Lemma Q as stated does not apply), $|E|=327$ and $B=325$.

The pair $(17,7)$ has $\delta=5$ and sum $24\ge21$; each $(17,4)$ has $\delta=2$ and sum $21\ge6$; the other pairs are inactive.

For Lemma O the largest row count minus the bound for subsets of sizes 1, 2 and 3 is respectively $-4,-3,-1$ (triple excesses $-1,-13,-15$), so no permitted subset certifies dependence.

The $17+15$ split yields at least $F=(17-14)(15-14)=3$ independent stresses by the Bolker-Roth construction of Section 4.6, exceeding the surplus $s=2$. Thus the rank is at most $324$.

`verify_extensions.py` [E3] attains $324$ exactly over $\mathbb Q$ and modulo both primes (right nullity 92, left nullity 3), so the generic deficit is exactly one.

**The pairwise, overlap and tight-split conditions are therefore jointly insufficient as written.** An immediate strengthening of Lemma Q would reject whenever the product $F$ for any whole-part split with both sides at least $d+2$ exceeds the surplus; no sufficiency is claimed for that strengthened test.

## 6. Consistency with the literature

- **Bipartite case (Jung-Lew Thm 1.3).** For $t=(a,b)$ the Theorem B formula reads: Maxwell and $a+b\ge\binom{d+2}2$; conversely $a,b\ge d+1$ and $a+b\ge\binom{d+2}2$ imply Maxwell (with $x=a-d$, $y=b-d$, $xy\ge x+y-1\ge\binom d2$). So for $k=2$ the formula coincides with Thm 1.3 for every $d$.

- Machine checks: status equals the bipartite criterion for all $K_{a,b}$ with $a,b\ge2$ and $N\le h(d)+2$, $d=2..8$; rigid implies Maxwell on 2702 pairs; isostatic boundary graphs $K_{d+1,\binom{d+2}2-d-1}$ are rigid by primal rank for $d=2..6$.

- **Bolker-Roth and Sun-Ye.** The split stress of Lemma Q is Bolker-Roth Theorem 1 (Section 4.6), and Sun-Ye Proposition 5.3 detects the same obstruction by row count (45 columns vs 44 rows for $K_{10,6,4}$).

- Proposition 1 is the standard Gale-dual stress description; it is not identified with Bolker-Roth's $Q(C)$, which lives on the affine span of the original points.

- **Coning (Connelly-Whiteley, Sun-Ye Thm 6.1):** used in R1 and Lemma P, with no conflict.

- **Jordan and Connelly-Gortler-Theran:** these concern global rigidity of $K_{m,n}$, strictly stronger; every globally rigid $K_{m,n}$ in their lists is rigid here, with no conflict. Their Gale-dual constructions (two separate side duals, a lifted Veronese configuration) differ from the single joint Gale configuration used here.

- **Garamvolgyi-Jackson-Jordan-Villanyi (arXiv:2511.00298):** discusses $K_{m,m,d-2}$ and $K_{m,m,d-1}$ for related completion matroids and connects completability to bar-joint rigidity; those examples do not compete with the bar-joint classification here.

- **Krivelevich-Lew-Michaeli:** rigid partitions give sufficient conditions only; no conflict.

- **Carlini-Catalisano-Geramita:** their degree-two dimension theorem addresses the quantity Lemma O bounds elementarily; the same-part rows are off-diagonal products $k_u\odot k_v$ ($u\ne v$), spanning only a $\binom{n_i}2$-dimensional subspace of $\operatorname{Sym}^2L_i$ when $n_i\le m$, so $\operatorname{rank}\operatorname{Gale}$ is not simply $\dim\sum\operatorname{Sym}^2L_i$.

- **Jung-Lew §7 and the issue text:** consistent; they record the $k\ge3$ problem as open. The issue's Raymond sufficient condition and the rigidity of $K_{2,2,2}$ in $\mathbb R^3$ without a Raymond bipartition are both confirmed.

- The issue claimant's CCG-based criterion is unpublished and could not be checked; any correct criterion must declare $K_{10,6,4}$ (in $\mathbb R^8$) and $K_{12,6,5}$ (in $\mathbb R^9$) flexible.

## 7. Novelty and scope accounting

| Item | Tag | Scope |
|---|---|---|
| Prop. 1 Gale/stress identity; Lemma G; R0-R3; Raymond merging | N0 | all $d$ |
| Split-stress mechanism of Lemma Q (Bolker-Roth Thm 1; Sun-Ye Prop 5.3 row count) | N0 | all $d$, every placement |
| Lemma P pair obstruction (multipartite formulation) | N1_provisional (elementary) | all $d$ |
| Lemma O overlap certificate (multipartite formulation) | N1_provisional | all $d$ |
| Lemma Q multipartite application, tight-split list with the all-parts-at-least-2 hypothesis | N1_provisional | all $d$ |
| Theorem A(c) finite window reduction | N1_provisional (elementary) | all $d$ |
| Theorem B classification and the explicit exception lists | N1_provisional, computer-assisted | $2\le d\le8$ |
| Complete reduced $d=9$ classification (four exceptions + inherited $K_{10,6,4,1}$) | N1_provisional, computer-assisted | $d=9$ |
| $K_{17,7,4,4}$ at $d=13$: joint insufficiency of pairwise + overlap + tight-split | N1_provisional, computer-assisted | $d=13$ |
| General criterion for $d\ge10$ | not claimed (open) | none |

The tags are provisional because the Whiteley 1984 and Raymond 1984 full texts were not checked locally, the issue claimant's unpublished argument may overlap, and no literature search beyond the public sources of Section 3 was performed. Nothing here establishes global novelty or priority.

## 8. Verification and mutation receipt

Environment: CPython 3.14.8, standard library only, exact integer/rational arithmetic throughout.

### 8.1 Results

| Script | Key result |
|---|---|
| `verify_jung_lew_3657.py` | `checks: 1348 failures: 0`, `RESULT: PASS`; classification-table sha256 `29d85b318fe870486abf336b8829177c7d3967f50f12c9dea004d4602fd83703` |
| `independent_recheck.py` | `total primal witnesses: 76 checks: 3803 problems: 0`, `RECHECK: PASS`; window/flexible counts agree with the verifier |
| `verify_extensions.py` | `checks: 74 failures: 0`, `RESULT: PASS`; exact ranks 160, 170, 178, 188 ($d=9$), 123 and 143 (inherited), 324 ($d=13$) |
| `mutate_jung_lew_3657.py` | `mutants: 30 killed: 30 survived: 0 crashed/other: 0`, `MUTATION: PASS (100% kill)` |

The two classification scripts share zero code: no imports between them, different primes, enumeration, certificate types and closed-formula implementations. AST scan of all four scripts: 0 `assert` nodes, 0 float literals; every true division acts on `Fraction` operands. `python3 -I -B verify_jung_lew_3657.py --dmax 2` exits 0 (the $d=3$ named examples are guarded by `dmax >= 3`).

### 8.2 The 30 mutants

Each mutant is a single textual change run in a private temporary directory with `python3 -I -B`; a kill requires exit status 1 plus the FAIL verdict line.

Coverage: prime made composite (V01, R01); degenerate witnesses (V02, R02); rank targets off by one (V03, R07, R11); Lemma O bound weakened or strengthened (V04, V05); merge predecessors removed (V06); Maxwell made strict (V07, R08); window shrunk (V08); wrong coning dimension (V09).

Expected counts and digest altered (V10, V11, R06); Gale identity off by one (V12); asymmetric sym-product (V13); pair inequality strict (V14); bipartite threshold strict or weak (V15, R05); exception dropped or altered (V16, R04, V19); pair-only certificates (V17); small-graph rule broken (V18); antisymmetric quadric form (R03); group cap $m-1\to m$ (R09); annihilator sign (R10).

### 8.3 3-mode parity (receipt: `R4_PARITY.json`)

All 12 runs (4 scripts x 3 modes `-I -B`, `-I -O -B`, `-I -B -W error`): exit 0, 0 stderr bytes, stdout byte-identical across the three modes of each script.

| Script | Script sha256 | Stdout sha256 (all 3 modes) |
|---|---|---|
| `verify_jung_lew_3657.py` | `e325b7a7ce22deef781e022fe68d1eb67419817bbbf254f085cbacca350d329c` | `9fc7f2cae782ebba7b12037de255889548a7dd42328809908ef80ca85ba73bd6` |
| `independent_recheck.py` | `fa5ca696d3642cff2fa6a870f5067e2766ade22fd97765b688c4913eb6f033af` | `edf48501cc2b00307853ef7817498a2dc663f8d43bebe88de3ef30f8981c64bf` |
| `verify_extensions.py` | `0add241a00ab6016a2a7c7202ab79e463ce029916f3d10bc8e5452c2af449fde` | `a08be4d99cecda8a74ec66e615363d3ab38e5445f48fe59dd4cd7b0620de0072` |
| `mutate_jung_lew_3657.py` | `95f26bd914ab71c83d5193e8ce7f8732f89903d7e9d62c96e5a7b9ac99550422` | `5a2ba6f9eb39c391c6697e2a6653d914962116f348ce057233d92d37c8afa6e2` |

### 8.4 Reproduction (run from this directory)

```sh
python3 -I -B verify_jung_lew_3657.py            # RESULT: PASS   (optional: --dmax D)
python3 -I -B independent_recheck.py             # RECHECK: PASS  (optional: --dmax D)
python3 -I -B verify_extensions.py               # RESULT: PASS
python3 -I -B mutate_jung_lew_3657.py            # MUTATION: PASS (100% kill)
python3 -I -B verify_jung_lew_3657.py --dmax 2   # RESULT: PASS
sha256sum -c SHA256SUMS.txt                      # all OK, RC=0
```

## 9. Limitations and threats to validity

- Theorem B and the Section 5 classifications depend on correct code for the finite computations. This is mitigated by two zero-shared-code oracles with different certificate types for both directions, a third standalone script for the higher-dimensional ranks, 30/30 mutation kills, and exact integer/rational arithmetic only.

- The modular witnesses are proofs, not heuristics, and one-sided: rank mod a prime is at most rank over $\mathbb Q$, which is at most the maximum. No flexibility conclusion relies on rank loss at a sample; flexibility always comes from a structural argument (R2, Lemma P, O or the Bolker-Roth split count).

- Lemma O's genericity step (Section 4.5) is the most delicate hand argument. For $d\le8$ it is redundant, since every Lemma O verdict is re-proved by Lemma P or Q; the $d=9$ deficits are additionally witnessed by exact ranks in `verify_extensions.py`.

- The exact ranks of Section 5 are generic ranks: the structural upper bound (split count minus surplus, or overlap excess) matches the rank attained at an explicit rational framework, which pins the generic value exactly.

- Nothing is claimed for $d\ge10$ beyond Theorem A, Lemmas P/O/Q, the counterexamples of Section 5.2 and the settled instance $K_{17,7,4,4}$.
