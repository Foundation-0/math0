# The sharp Brouwer gap of non-split graphs at k = 2

## Abstract

For a simple graph $G$ with $m(G)$ edges and Laplacian eigenvalues $\mu_1\ge\mu_2\ge\dots$, put $S_2(G)=\mu_1(G)+\mu_2(G)$ and $\mathrm{gap}_2(G)=m(G)+3-S_2(G)$. We prove that $\mathrm{gap}_2(G)>2-\sqrt2$ for every non-split graph $G$.

The constant is best possible and is never attained: it is the limit of the gap along the graphs formed by attaching $p$ pendant vertices to one vertex of a 4-cycle. The proof is computer-assisted. Analytic arguments, given here in full, bound the three largest degrees of a counterexample.

An exhaustive search, in which every decision is certified by exact integer arithmetic, excludes the graphs that remain. The algebraic inequality behind the extremal family is also checked in Lean 4.

## 1. Statement and context

### 1.1 Main theorem

All graphs are finite and simple. A graph is *split* if its vertex set is the union of a clique and an independent set. Write $c_0=2-\sqrt2=0.585786\ldots$ and $\kappa=\sqrt2-1$, so $c_0=1-\kappa$ and $\kappa^2+2\kappa=1$. Let $Q_{p,0}$ be the 4-cycle with $p$ pendant vertices attached to one of its vertices.

**Theorem 1.** Every non-split graph $G$ satisfies

$$\mathrm{gap}_2(G)=m(G)+3-S_2(G)>2-\sqrt2 .$$

Moreover $\inf\{\mathrm{gap}_2(G): G\text{ non-split}\}=2-\sqrt2$. The infimum is not attained, and $\mathrm{gap}_2(Q_{p,0})\to2-\sqrt2$ as $p\to\infty$.

### 1.2 Prior work and scope

Brouwer's conjecture (see [1]) states that $\mathrm{gap}_k(G)=m(G)+\binom{k+1}{2}-S_k(G)\ge0$ for all $k$, where $S_k$ is the sum of the $k$ largest Laplacian eigenvalues. The present result concerns a different question, namely how far from zero the gap must be when $G$ is not split.

- **The ordinary inequality.** Haemers, Mohammadian and Tayfeh-Rezaie [6] proved the case $k=2$. Kothari and Tudose [8] (June 2026) settled the inequality for all graphs and all $k$. We claim no part of that result. The only input we take from this line of work is the case $k=2$ from [6].

- **Joins.** Cooper [2] gives the spectrum of a cone and the resulting invariance. If $H$ has $h$ vertices then $\mathrm{gap}_k(K_1\vee H)=\mathrm{gap}_{k-1}(H)$ for $1\le k\le h$, with $\mathrm{gap}_0(H)=m(H)$. At the endpoint $k=h+1$ the value is $\mathrm{gap}_h(H)+1$.

- **The extremal family.** Zheng, Chang and Li [12, Lemma 3.3] computed the characteristic polynomial of $Q_{p,0}$, including the cubic in (2.3) below. The limit $2-\sqrt2$ follows from their cubic, so the upper bound on the infimum is a direct consequence of known work.

- **The signless problem.** Yuan and Zhang [11, Remark 4.9] (September 2026) report a positive absolute gap for non-split graphs in the signless Laplacian version. This concerns a different spectrum and does not give the constant here.

The new content is the lower bound: a size-independent constant for the ordinary Laplacian at $k=2$, with its exact value. A bounded literature search found no earlier statement of it. That is a report on the search and not a proof of priority. We do not treat $k\ge3$. Joining $K_{k-2}$ to $Q_{p,0}$ shows only that the corresponding infimum is at most $2-\sqrt2$.

### 1.3 What is proved by hand, by Lean and by computation

| Part | Form of proof |
|---|---|
| Steps 0, 1, 2, 3, 4, 5 | Written proof below, using the published theorem (P3) |
| One finite lemma in Step 3 (81 cases) | Exact rational arithmetic, program printed in Appendix A |
| Root inequality for $Q_{p,0}$ and join arithmetic | Also formalised in `BrouwerSharpBounds.lean` |
| Step 6 | Exact integer computation, `work/bfs_exact.cpp`, output `work/cert_exact.txt` |

The Lean file has zero imports and zero `sorry`. It does not formalise Theorem 1: graph spectra, Ky Fan's principle, (P3) and the search lie outside it. Step 2 states exactly what it covers.

## 2. Standard facts

Let $L(G)$ be the Laplacian. For an edge $e=ij$ let $L_e=(e_i-e_j)(e_i-e_j)^{T}$, so $L(G)=\sum_e L_e$. Symmetric matrices are compared in the Loewner order. A subgraph is regarded as having the same vertex set as $G$, since isolated vertices add only zero eigenvalues.

- **(P1) Monotonicity.** If $H\subseteq G$ then $L(H)\preceq L(G)$, so $\mu_i(H)\le\mu_i(G)$ for all $i$ by Courant-Fischer.

- **(P2) Ky Fan** [3]**.** $S_2(G)=\max\operatorname{tr}(PL(G))$ over orthogonal projections $P$ of rank 2. Hence $S_2(G)\le S_2(H)+S_2(F)$ whenever $E(G)$ is the disjoint union of $E(H)$ and $E(F)$.

- **(P3) The case $k=2$ of Brouwer's inequality** [6]. $S_2(F)\le m(F)+3$ for every graph $F$.

- **(P4)** If $G$ has $n$ vertices then $\mu_1(G)\le n$, because $L(G)+L(\overline G)=nI-J$. If $G$ has maximum degree $\Delta\ge1$ then $\mu_1(G)\ge\mu_1(K_{1,\Delta})=\Delta+1$.

- **(P5)** Let $s_i$ be the mean degree of the neighbours of $i$. Then $\mu_1(G)\le\max_i(d_i+s_i)$ over non-isolated $i$ [10]. Indeed $\mu_1$ is at most the spectral radius of $|L|$, and $d_i+s_i$ is the $i$-th row sum of $D^{-1}|L|D$ with $D=\operatorname{diag}(d_i)$.

- **(P6)** If $G$ is connected with degrees $d_1\ge d_2\ge\dots$ and $d_2\ge3$, then $\mu_2(G)\ge d_2$. This is a case of a theorem of Li and Pan [9]. A short proof follows.

*Proof of (P6).* Let $u,v$ have degrees $d_u=d_1$ and $d_v=d_2=d$. If they are not adjacent, the principal submatrix of $L(G)$ on $\{u,v\}$ is $\operatorname{diag}(d_1,d_2)$ and Cauchy interlacing gives the claim. Suppose they are adjacent. By (P1) we may keep only the edges meeting $\{u,v\}$. Let $u$ have $a$ private neighbours, let $v$ have $c$, and let there be $t$ common neighbours.

Then $d_u=a+t+1$, $d=c+t+1$ and $a\ge c$. All other vertices have degree at most $2<d$. Taking the Schur complement of $dI-L$ onto $\{u,v\}$, the number of Laplacian eigenvalues that are at least $d$ equals the number of non-positive eigenvalues of

$$T=\begin{pmatrix} d-d_u-\frac{a}{d-1}-\frac{t}{d-2} & 1-\frac{t}{d-2}\\[2pt] 1-\frac{t}{d-2} & -\frac{c}{d-1}-\frac{t}{d-2}\end{pmatrix}.$$

Put $\alpha=\frac{c}{d-1}+\frac{t}{d-2}$ and $\beta=1-\frac{t}{d-2}$. Since $d_u\ge d$ and $a\ge c$, we have $T\preceq\begin{pmatrix}-\alpha&\beta\\ \beta&-\alpha\end{pmatrix}$, and it suffices that $\alpha\ge|\beta|$. If $t\le d-2$, use $\frac{c}{d-1}=1-\frac{t}{d-1}$.

The condition becomes $\frac{2t}{d-2}\ge\frac{t}{d-1}$, which holds. If $t=d-1$ then $c=0$, $\alpha=\frac{d-1}{d-2}$ and $|\beta|=\frac1{d-2}$. $\square$

**Lemma 2 (heredity).** If $H$ is a subgraph of $G$ then $\mathrm{gap}_2(G)\ge m(H)-S_2(H)$.

*Proof.* Let $F=G-E(H)$. By (P2) and then (P3),

$$\mathrm{gap}_2(G)=m(H)+m(F)+3-S_2(G)\ge \bigl[m(H)-S_2(H)\bigr]+\bigl[m(F)+3-S_2(F)\bigr]\ge m(H)-S_2(H).\qquad\square$$

## 3. Step 0: split and non-split graphs

By the theorem of Földes and Hammer [4], a graph is split if and only if it has no induced $2K_2$, $C_4$ or $C_5$. We also use the degree criterion of Hammer and Simeone [7]. Order the degrees as $d_1\ge\dots\ge d_n$ and let $w=\max\{i:d_i\ge i-1\}$. Then $G$ is split if and only if

$$\sum_{i\le w}d_i=w(w-1)+\sum_{i>w}d_i. \tag{0.1}$$

The three minimal non-split graphs have gaps

$$\mathrm{gap}_2(2K_2)=2+3-4=1,\qquad \mathrm{gap}_2(C_4)=4+3-6=1,\qquad \mathrm{gap}_2(C_5)=5+3-(5+\sqrt5)=3-\sqrt5 .$$

All exceed $c_0$. This does not prove the theorem, because the gap can decrease when edges are added. The family $Q_{p,0}$ shows this: $\mathrm{gap}_2(C_4)=1$, while the gaps of $Q_{p,0}$ approach $c_0$. The rest of the proof controls all extensions.

## 4. Step 1: reduction to connected graphs without a universal vertex

**Isolated vertices.** Removing one changes neither $m$ nor $S_2$, and does not change whether the graph is split. We assume there are none.

**Disconnected graphs.** Suppose $G$ has at least two components, each with an edge. If $\mu_1$ and $\mu_2$ come from one component $C$, then (P3) and $m(C)\le m(G)-1$ give $S_2(G)\le m(C)+3\le m(G)+2$. If they come from different components $C,C'$, then (P4) gives $S_2(G)\le|C|+|C'|\le m(C)+1+m(C')+1\le m(G)+2$. In both cases $\mathrm{gap}_2(G)\ge1>c_0$.

**Apex peeling.** Suppose $G$ is connected and has a universal vertex, so $G=K_1\vee H$. If $H$ were split then $G$ would be split. Hence $H$ is non-split, and it has $h\ge4$ vertices. The spectrum of $G$ consists of $h+1$, of $\mu_i(H)+1$ for $1\le i\le h-1$, and of $0$. Therefore $S_2(G)=h+2+\mu_1(H)$ and

$$\mathrm{gap}_2(G)=m(H)+h+3-h-2-\mu_1(H)=m(H)+1-\mu_1(H)=\mathrm{gap}_1(H).$$

**Lemma 3.** If $H$ is non-split then $\mathrm{gap}_1(H)\ge1$, that is, $\mu_1(H)\le m(H)$.

*Proof.* Let $C$ be a component with $\mu_1(C)=\mu_1(H)\le|C|$. If another component has an edge, then $m(H)\ge m(C)+1\ge|C|$. If $C$ contains a cycle, then $m(H)\ge|C|$. Otherwise $C$ is a non-split tree on $n$ vertices. A tree with a vertex of degree at least $n-2$ is a star or a double star, and both are split. So $\Delta\le n-3$ and $n\ge5$.

For a vertex $i$ of degree $d$, the degrees of its neighbours sum to at most $n-1$. If $d=1$ then $d+s_i\le1+(n-3)<n-1$. If $2\le d\le n-3$ then $d+s_i\le d+\frac{n-1}{d}$, which is convex in $d$. Its values at $d=2$ and $d=n-3$ are at most $n-1$ because $n\ge5$. By (P5), $\mu_1(C)\le n-1=m(C)$. $\square$

Thus $\mathrm{gap}_2(G)\ge1$ whenever $G$ has a universal vertex. From here on $G$ is connected and non-split with $d_1<n-1$. Later steps remain valid without the last condition, and the search in Step 6 does not use it.

## 5. Step 2: the two-hub graphs, including $Q_{p,0}$

**Proposition 4.** Let $G$ be connected and non-split, and suppose every edge meets $\{u,v\}$ for two vertices $u,v$. Then $\mathrm{gap}_2(G)>c_0$.

If $uv$ is an edge, then $\{u,v\}$ is a clique and the other vertices are independent, so $G$ is split. Hence $uv$ is not an edge. Let $u$ and $v$ have $a$ and $c$ pendant neighbours respectively, and let them have $t$ common neighbours. Assume $a\ge c$. Connectedness gives $t\ge1$. If $c=0$ and $t=1$ then $G$ is a star or a double star, hence split. Two cases remain.

In both, $m=a+c+2t$, and differences of twin vertices give the eigenvalue $1$ on pendants and $2$ on common neighbours.

### 5.1 The case $c=0$, $t\ge2$

If $a=0$ then $G=K_{2,t}$ has two largest eigenvalues $t+2$ and $t$, so $\mathrm{gap}_2=1$. Let $a\ge1$. Eliminating the pendant and common classes from the eigenvalue equations, and removing the factor for the eigenvalue $0$, leaves the cubic

$$s(s-1-a)(s-2)-t(s-1)\bigl(2(s-1)-a\bigr)+t^2(s-1)=0. \tag{2.1}$$

The twin eigenvalues contribute $(a-1)+2(t-1)$ to the trace $2m=2a+4t$. So the roots $r_1\ge r_2\ge r_3$ sum to $a+2t+3=m+3$.

With $s=1-y$, equation (2.1) becomes

$$f(y)=(1-y^2)(a+y)-ty(a+t+2y)=0. \tag{2.2}$$

Here $f(0)=a>0$ and $f(1)=-t(a+t+2)<0$, which gives a root in $(0,1)$. Also $f(-1)=t(a+t-2)>0$ and $f\to+\infty$ as $y\to-\infty$, so the number of roots below $-1$ is even. The root for $\mu_1\ge a+t+1\ge4$ lies there. So there are exactly two roots below $-1$, that is, $r_1\ge r_2>2$ and $0<r_3<1$. The two largest eigenvalues of $G$ are therefore $r_1,r_2$, and

$$\mathrm{gap}_2(G)=m+3-r_1-r_2=r_3=1-y,\qquad y\in(0,1).$$

Suppose $y\ge\kappa$. Then $1-y^2\le1-\kappa^2=2\kappa\le2y$, and so

$$(1-y^2)(a+y)\le2y(a+y)<ty(a+t+2y),$$

which contradicts (2.2). Hence $y<\kappa$ and $\mathrm{gap}_2(G)>1-\kappa=c_0$.

**Sharpness.** For $t=2$ and $a=p$ we have $G=Q_{p,0}$. With $n=p+4$, (2.1) is the cubic of [12]:

$$x^3-(n+3)x^2+(4n-2)x-2n=0. \tag{2.3}$$

Dividing (2.2) by $p$, the root $y_p\in(0,\kappa)$ satisfies $1-y_p^2-2y_p=O(1/p)$. Hence $y_p\to\kappa$ and $\mathrm{gap}_2(Q_{p,0})\to2-\sqrt2$. Expanding once more gives $\mathrm{gap}_2(Q_{p,0})=2-\sqrt2+\frac{1}{\sqrt2\,p}+O(p^{-2})$. This proves the upper bound in Theorem 1. Non-attainment follows from the strict lower bound.

### 5.2 The case $a\ge c\ge1$, $t\ge1$

The same elimination leaves four nonzero roots $\nu_1\ge\nu_2\ge\nu_3\ge\nu_4$. The trace shows that they sum to $2m-(a+c-2)-2(t-1)=m+4$. With $s=1-y$ they are the roots of

$$h(y)=(1-y^2)(a+y)(c+y)-ty^2(a+c+t+2y). \tag{2.4}$$

We have $h(0)=ac>0$, $h(1)<0$ and $h(-1)=-t(a+c+t-2)<0$, and $h\to-\infty$ at both ends. So $(0,1)$ and $(-1,0)$ each contain an odd number of roots, and $(-\infty,-1)$ contains an even number. The last number is not zero, because $\mu_1\ge a+t+1\ge3$ is a root $s$ of the quotient and not a twin eigenvalue.

The counts are therefore $1,1,2$. Thus $\nu_1,\nu_2>2$ are the two largest eigenvalues of $G$, and

$$\nu_4=1-y,\quad \nu_3=1+z,\quad y,z\in(0,1),\qquad \mathrm{gap}_2(G)=\nu_3+\nu_4-1=1+z-y.$$

We must show $z>w$, where $w=y-\kappa$. This is clear if $w\le0$. Let $0<w<1-\kappa=c_0$.

*Case $a\ge2$.* Since $h(-1)<0$ and $-z$ is the only root in $(-1,0)$, it is enough to show $h(-w)>0$. From $h(y)=0$,

$$t(a+c+t-2w)<t(a+c+t+2y)=\frac{(1-y^2)(a+y)(c+y)}{y^2}.$$

Hence

$$h(-w)>(1-w^2)(a-w)(c-w)-\frac{w^2}{y^2}(1-y^2)(a+y)(c+y).$$

The ratio $\frac{(a+y)(c+y)}{(a-w)(c-w)}$ decreases in $a$ and in $c$, so its largest value is at $(a,c)=(2,1)$. It therefore suffices that $A(w)\le B(w)$ on $(0,c_0)$, where $y=w+\kappa$ and

$$A(w)=\frac{w^2}{y^2}(1+y)^2(2+y)(1-y),\qquad B(w)=(1-w)^2(1+w)(2-w).$$

On an interval $[w_0,w_1]$ put $y_i=w_i+\kappa$. The factors $w/y$, $1+y$ and $2+y$ increase and $1-y$ decreases. The function $B$ decreases, since its logarithmic derivative $-\frac2{1-w}+\frac1{1+w}-\frac1{2-w}$ is negative. So $A\le\frac{w_1^2}{y_1^2}(1+y_1)^2(2+y_1)(1-y_0)$ and $B\ge B(w_1)$ throughout the interval. The table gives these bounds, rounded up for $A$ and down for $B$.

| Interval for $w$ | Upper bound for $A$ | Lower bound for $B$ |
|---|---|---|
| $[0,\,0.3]$ | 0.825 | 1.082 |
| $[0.3,\,0.4]$ | 0.639 | 0.806 |
| $[0.4,\,0.45]$ | 0.502 | 0.679 |
| $[0.45,\,0.5]$ | 0.434 | 0.562 |
| $[0.5,\,c_0]$ | 0.354 | 0.384 |

*Case $a=c=1$.* The symmetry exchanging $u$ and $v$ splits the quotient. The antisymmetric part gives $s^2-(t+2)s+t=0$ and the symmetric part gives $s^2-(t+4)s+(t+4)=0$. The smaller root of the first lies in $(0,1)$ and that of the second in $(1,2)$, as the signs at $0,1,2$ show. Hence

$$\nu_3+\nu_4=t+3-\tfrac12\bigl(\sqrt{t^2+4}+\sqrt{t^2+4t}\bigr).$$

For $t=1$ this is $4-\sqrt5>1+c_0$. For $t\ge2$ we have $\sqrt{t^2+4t}<t+2$. Since $\sqrt{t^2+4}-t$ decreases in $t$, also $\sqrt{t^2+4}\le t+2\sqrt2-2$. So $\nu_3+\nu_4>3-\sqrt2=1+c_0$. In both subcases $\mathrm{gap}_2(G)>c_0$, which proves Proposition 4. $\square$

### 5.3 The Lean component

`BrouwerSharpBounds.lean` compiles under Lean 4.37.1 with zero imports and zero `sorry`. Its theorems depend on no axiom other than `propext`. The relevant statements are as follows.

- `two_hub_neg` and `two_hub_root_lt`: for $\kappa>0$ with $\kappa^2+2\kappa=1$, $a\ge0$ and $t\ge2$, every root $y$ of (2.2) satisfies $y<\kappa$. `Q_root_lt` is the case $t=2$, that is, $Q_{p,0}$ for every $p\ge0$.

- `S_cone`, `cone_gap`, `cone_gap_endpoint`: the join arithmetic of Section 1.2, including the shift by one at $k=h+1$, for a spectrum given as a sequence.

- `P3_middle_row`: one row of an eigenvector identity for the path on three vertices.

- `d2_threshold`: for $1\le d\le5$, an integer form of $(12-d)^2>4(1+\sqrt2)d$, which is the threshold used in Section 6.2.

The ordered-ring theorems assume, as an explicit hypothesis class, that multiplication by a non-negative element preserves $\le$. This holds in $\mathbb R$. The identification of $\mathrm{gap}_2$ with $1-y$ is proved in Section 5.1 and not in Lean. The values for $2K_2$, $C_4$ and $C_5$, and the case $a\ge c\ge1$, are likewise proved only in this text.

## 6. Step 3: the degree cutoffs

**Proposition 5.** Let $G$ be connected and non-split with $\mathrm{gap}_2(G)\le c_0$. Then $d_1\le29$, $d_2\le11$ and $d_3\le5$.

### 6.1 $d_3\le5$

Suppose three vertices, called hubs, have degree at least $6$. Each has at most two neighbours among the other hubs, so each has at least four neighbours outside the hubs. Keep exactly four such edges at each hub. The resulting subgraph $H$ is bipartite with $12$ edges.

Up to isomorphism $H$ is determined by the numbers $t_S$ of outside vertices whose set of adjacent hubs is $S$, for non-empty $S\subseteq\{1,2,3\}$. Each hub has degree $4$, so the counts with $|S|\ge2$ determine those with $|S|=1$. There are $81$ admissible count vectors with labelled hubs. For $\mu>3$ the outside block of $\mu I-L(H)$ is positive definite.

By the Schur complement and Haynsworth's inertia formula [5], the number of eigenvalues of $L(H)$ that are at least $\mu$ equals the number of non-positive eigenvalues of the $3\times3$ matrix

$$T(\mu)=(\mu-4)I-\sum_S\frac{t_S}{\mu-|S|}\,\mathbf 1_S\mathbf 1_S^{T}. \tag{3.1}$$

If $T(p_1)$ has three positive eigenvalues then $\mu_1(H)<p_1$. If $T(p_2)$ has at least two then $\mu_2(H)<p_2$. For rational $\mu$ these counts are found exactly by Descartes' rule, since the characteristic polynomial of $T(\mu)$ is real-rooted. The program in Appendix A finds, for each of the $81$ vectors, rationals with $p_1+p_2\le11.27$.

Hence $m(H)-S_2(H)>12-11.27=0.73$. By Lemma 2, $\mathrm{gap}_2(G)>0.73>c_0$, a contradiction.

### 6.2 $d_2\le11$

Suppose $d_2\ge12$, and by Section 6.1 that $d_3\le5$. Let $u,v$ be the vertices of degrees $d_1,d_2$ and let $W$ be the set of remaining vertices. Let $F$ be the set of edges with both ends in $W$, and let $r=|F|$. If $r=0$ then Proposition 4 applies. Let $r\ge1$ and $G_0=G-F$.

Let $P$ be the orthogonal projection onto the span of orthonormal eigenvectors $x^{(1)},x^{(2)}$ for $\mu_1,\mu_2$. For $i\in W$ with neighbourhood $N(i)$, the eigenvalue equation is

$$(\mu_\ell-d_i)\,x^{(\ell)}_i=-\sum_{j\in N(i)}x^{(\ell)}_j=-\mathbf 1_{N(i)}^{T}x^{(\ell)} .$$

By (P6), $\mu_\ell\ge\mu_2\ge d_2\ge12$. Also $d_i\le5$. Since $P$ is a projection,

$$P_{ii}=\sum_{\ell=1}^{2}\bigl(x_i^{(\ell)}\bigr)^2\le\frac{\mathbf 1_{N(i)}^{T}P\,\mathbf 1_{N(i)}}{(d_2-d_i)^2}\le\frac{d_i}{(d_2-d_i)^2}\le\frac5{49}.$$

For an edge $e=ij$ in $F$ this gives $\operatorname{tr}(PL_e)=\sum_\ell(x^{(\ell)}_i-x^{(\ell)}_j)^2\le2(P_{ii}+P_{jj})\le\frac{20}{49}$. Therefore

$$S_2(G)=\operatorname{tr}(PL(G_0))+\sum_{e\in F}\operatorname{tr}(PL_e)\le S_2(G_0)+\tfrac{20}{49}r .$$

Since $m(G)=m(G_0)+r$, and since $\mathrm{gap}_2(G_0)\ge0$ by (P3),

$$\mathrm{gap}_2(G)\ge\mathrm{gap}_2(G_0)+\tfrac{29}{49}r\ge\tfrac{29}{49}>0.591>c_0 ,$$

a contradiction.

### 6.3 $d_1\le29$

Suppose $d:=d_1\ge30$, with $d_2\le11$ and $d_3\le5$. Let $v$ have degree $d$. Put $B=G-v$, let $b$ be the number of edges of $B$, let $D$ be the diagonal indicator matrix of $N(v)$, and set

$$M=L(B)+D,\qquad \theta=\lambda_{\max}(M).$$

So $m(G)=d+b$, and $M$ is the principal submatrix of $L(G)$ obtained by deleting $v$.

**Bound on $\theta$.** The spectral radius of $M$ is at most that of $|M|$, which is at most $\max_i(|M|x)_i/x_i$ for any positive vector $x$. Take $x_i=d_i$, the degree in $G$. The ratio is at most $d_i+\frac1{d_i}\sum_{j}d_j$, summed over the neighbours $j\ne v$ of $i$. At most one vertex other than $v$ has degree above $5$, and its degree is at most $11$.

If $i$ is that vertex, the ratio is at most $11+5=16$. Otherwise $d_i\le5$ and the ratio is at most $d_i+5+\frac6{d_i}\le12$. Hence $\theta\le16$.

**Bounds on $\mu_1$ and $\mu_2$.** Interlacing gives $\mu_2(G)\le\theta$. By (P4), $\mu:=\mu_1(G)\ge d+1>\theta$. The Schur complement at $v$, with $q=\mathbf 1_{N(v)}$, gives $\mu=d+q^{T}(\mu I-M)^{-1}q$. For $0\le x\le\theta$,

$$\frac1{\mu-x}=\frac1\mu+\frac{x}{\mu(\mu-x)}\le\frac1\mu+\frac{x}{\mu(\mu-\theta)} .$$

Moreover $q^{T}q=d$, $q^{T}Dq=d$, and $q^{T}L(B)q\le b$ because it counts the edges of $B$ leaving $N(v)$. As $M\succeq0$ and $\mu>d$,

$$\mu_1(G)\le d+\frac d\mu+\frac{d+b}{\mu(\mu-\theta)}<d+1+\varepsilon,\qquad \varepsilon=\frac{d+b}{d(d-\theta)} .$$

Consequently

$$\mathrm{gap}_2(G)>V-\varepsilon,\qquad V=b+2-\theta. \tag{3.2}$$

For fixed $b$ and $\theta$, $\varepsilon$ decreases in $d$, so $\varepsilon\le\frac{30+b}{30(30-\theta)}$.

**Large $b$.** If $b\ge17$ then $V\ge b-14$ and $\varepsilon\le\frac{30+b}{420}$. So $V-\varepsilon\ge3-\frac{47}{420}>c_0$, because $b-14-\frac{30+b}{420}$ increases in $b$.

**Small $b$.** Let $b\le16$. Then $\varepsilon\le\frac{46}{420}<0.1096$. We classify $B$, recalling that $G$ is connected and so every component of $B$ meets $N(v)$. A component $C$ contributes at most $\mu_1(C)+1$ to $\theta$. An isolated vertex of $B$ contributes $1$.

A component with an edge has a vertex of degree at least $1$ in $B$, hence a diagonal entry of $M$ at least $1$, and contributes at least $1$. So isolated vertices of $B$ never determine $\theta$ when $b\ge1$.

1. *$b=0$.* Then $G$ is a star, which is split.

2. *Two components of $B$ contain edges.* For the component $C$ that attains $\theta$ we have $\theta\le|C|+1\le m(C)+2\le b+1$. So $V\ge1$ and $V-\varepsilon>0.89$.

3. *Exactly one component $C$ has edges, and it contains a cycle.* Then $\theta\le|C|+1\le b+1$, with the same conclusion.

4. *Exactly one component has edges, and it is a tree $T$ on $q=b+1$ vertices that is not a star.* Here $q\ge4$ and $\Delta(T)\le q-2$. As in Lemma 3, $\mu_1(T)$ is at most the maximum of $q-1$, $2+\frac{q-1}2$ and $q-2+\frac{q-1}{q-2}$. Also $V=q+1-\theta\ge q-\mu_1(T)$, so

   $$V\ge\min\Bigl\{1,\ \frac{q-3}2,\ 1-\frac1{q-2}\Bigr\}.$$

   - If $q\ge6$ then $V\ge\frac34$ and $V-\varepsilon>0.64$.

   - If $q=5$ then $V\ge\frac23$, so $\theta\le\frac{16}3$ and $\varepsilon\le\frac{34}{30(30-16/3)}<0.046$. Hence $V-\varepsilon>0.62$.

   - If $q=4$ then $T=P_4$. If all four vertices of $P_4$ are adjacent to $v$, then $G$ is split: the two inner vertices and $v$ form a clique, and the other vertices are independent. Otherwise $D$ vanishes at some vertex of $P_4$. By monotonicity in $D$ and symmetry, $M$ restricted to $P_4$ is dominated by the tridiagonal matrix with off-diagonal entries $-1$ and diagonal $(1,3,3,2)$ or $(2,2,3,2)$.

     For $\theta_0=4.363$ the successive pivots of $\theta_0I-M$ are, to three decimals, $3.363,\,1.065,\,0.424,\,0.007$ in the first case and $2.363,\,1.939,\,0.847,\,1.183$ in the second, rounded down. All are positive. So $\theta<4.363$, $V>0.637$ and $\varepsilon\le\frac{33}{30(30-4.363)}<0.043$. Hence $V-\varepsilon>0.594>c_0$.

5. *Exactly one component has edges, and it is a star with $\ell=b$ leaves.* If a vertex that can serve as the centre is adjacent to $v$, then that vertex and $v$ form a clique and all other vertices are independent, so $G$ is split. For $\ell=1$ either end can serve as the centre and one of them is adjacent to $v$. So $\ell\ge2$ and the centre is not adjacent to $v$.

   - If $\ell\ge3$, monotonicity in $D$ lets us bound $\theta$ by the case where all leaves are adjacent to $v$. Then $(\theta-\ell)(\theta-2)=\ell$, which gives $V\ge\frac12\bigl(\ell+2-\sqrt{\ell^2+4}\bigr)$. This increases in $\ell$, so $V\ge\frac{5-\sqrt{13}}2>0.6972$ and $V-\varepsilon>0.6972-0.1096=0.5876>c_0$.

   - If $\ell=2$ and both leaves are adjacent to $v$, then $G$ is $Q_{p,0}$ with $p=d-2$, and Section 5.1 applies.

   - If $\ell=2$ and exactly one leaf is adjacent to $v$, order the leaves first and the centre last. The pivots of $\frac{13}4I-M$ are $\frac54$, $\frac94$ and $\frac54-\frac45-\frac49=\frac1{180}>0$. So $\theta<\frac{13}4$, $V>\frac34$ and $\varepsilon\le\frac{32}{30\cdot26.75}<0.04$. Hence $V-\varepsilon>0.71$.

Every case gives $\mathrm{gap}_2(G)>c_0$ or a split graph, which is a contradiction. This proves Proposition 5. $\square$

### 6.4 The edge count and the smallest graphs

The degree bounds alone do not bound the number of edges; long paths satisfy all three. The parameter $m\le80$ is a safety cap on the length of the run in Step 6 and is not a hypothesis on $G$. If any graph were left at $m=80$, the program would report non-termination and certify nothing. In fact the search ends at $m=43$, so the cap is never reached.

The bound $m\le42$ on any remaining candidate, and hence $m\le80$, is an output of the search.

No small case is omitted. The search starts at the one connected graph with $m=1$, namely $K_2$, for which $m-S_2=-1$. It is split. A connected non-split graph has at least four edges, and all connected graphs with $m\ge2$ that meet the degree bounds are generated or excluded by Step 5, however small their degrees. The classification in Section 6.3 likewise covers every $b\ge0$, including the small values $b\le4$.

## 7. Step 4: the twin-class quotient

Let $H$ be a graph. Two vertices are *twins* if they have the same open neighbourhood; twins are then non-adjacent. Let the twin classes be $V_1,\dots,V_c$ with $m_i=|V_i|$. Between two classes there are either all edges or none. Write $i\sim j$ in the first case, let $A_Q$ be the $0/1$ adjacency matrix of $\sim$, and let $d_i=\sum_{j\sim i}m_j$ be the common degree in $V_i$. Define

$$R_{ii}=d_i,\qquad R_{ij}=-m_j\ \text{ if } i\sim j,\qquad R_{ij}=0\ \text{ otherwise}.$$

**Lemma 6.** The spectrum of $L(H)$ consists of $d_i$ with multiplicity $m_i-1$ for each $i$, together with the $c$ eigenvalues of $R$.

*Proof.* A vector supported on $V_i$ with zero sum is an eigenvector for $d_i$. These vectors span a space of dimension $\sum_i(m_i-1)$. Its orthogonal complement is the space of vectors constant on each class, which has dimension $c$ and is invariant under $L(H)$.

If $x$ takes the value $\xi_i$ on $V_i$, then $L(H)x$ takes the value $d_i\xi_i-\sum_{j\sim i}m_j\xi_j=(R\xi)_i$ on $V_i$. So $L(H)$ acts on this space as $R$. $\square$

Let $D_m=\operatorname{diag}(m_1,\dots,m_c)$ and

$$K=D_mR=\operatorname{diag}(m_id_i)-D_mA_QD_m .$$

This matrix is symmetric with integer entries: $K_{ij}=-m_im_j$ for $i\sim j$. Also $\widetilde R=D_m^{1/2}RD_m^{-1/2}=D_m^{-1/2}KD_m^{-1/2}$ is symmetric and similar to $R$. In particular $R$ has real spectrum.

**Lemma 7.** Let $p,r$ be integers with $r>0$, and let $n_{\mathrm{neg}}$ and $n_{\mathrm{zero}}$ count negative and zero eigenvalues. Then

$$n_{\mathrm{neg}}(pD_m-rK)=\#\{\text{eigenvalues of }R\text{ greater than }p/r\},$$

and $n_{\mathrm{zero}}(pD_m-rK)$ is the multiplicity of $p/r$ as an eigenvalue of $R$.

*Proof.* We have $pD_m-rK=D_m^{1/2}(pI-r\widetilde R)D_m^{1/2}$. By Sylvester's law of inertia this congruence preserves the numbers of negative and zero eigenvalues. The eigenvalues of $pI-r\widetilde R$ are $p-r\lambda$ with $\lambda$ an eigenvalue of $R$, and $p-r\lambda<0$ exactly when $\lambda>p/r$. $\square$

So eigenvalue comparisons with rational numbers become inertia computations on integer symmetric matrices of order $c$. In the search a retained graph has at most $12$ classes and a generated child at most $14$. The program allows $32$.

## 8. Step 5: why pruning is sound

Call a graph $H$ *prunable* if $m(H)-S_2(H)>c_0$.

**Proposition 8.** If $H$ is prunable and $G$ is any graph containing $H$, then $\mathrm{gap}_2(G)>c_0$. Consequently, no graph with $\mathrm{gap}_2\le c_0$ is a descendant of a prunable graph under edge addition.

*Proof.* This is Lemma 2. Since the search depends on it, we write out the accounting. Let $F=G-E(H)$, so that $L(G)=L(H)+L(F)$ after adding isolated vertices. By (P1) the eigenvalues can only grow as edges are added. Monotonicity alone gives no upper bound on $S_2(G)$, so we use (P2):

$$S_2(G)=\operatorname{tr}(PL(H))+\operatorname{tr}(PL(F))\le S_2(H)+S_2(F),$$

where $P$ projects onto two leading eigenvectors of $L(G)$. The constant $3$ occurs once in $\mathrm{gap}_2(G)=m(H)+m(F)+3-S_2(G)$. It is used once, to pay for $F$ through $S_2(F)\le m(F)+3$. What remains is

$$\mathrm{gap}_2(G)\ge m(H)-S_2(H)>c_0 .$$

If $F$ is empty then $\mathrm{gap}_2(G)=m(H)-S_2(H)+3$ and the conclusion holds with room to spare. $\square$

The pruning quantity is therefore $m(H)-S_2(H)$ *without* the $+3$. Pruning on $\mathrm{gap}_2(H)>c_0$ would be unsound, because the gap can fall when edges are added.

**Proposition 9 (completeness).** Let $G$ be connected with $m(G)\ge1$, $d_1\le29$, $d_2\le11$, $d_3\le5$ and $\mathrm{gap}_2(G)\le c_0$. Then $G$ is retained by the following procedure at level $m(G)$. Start with $K_2$. At each level add one edge to each retained graph in every way that keeps the graph connected, either to a new pendant vertex or between two non-adjacent vertices.

Discard graphs that violate the degree bounds or are proved prunable, and retain all others.

*Proof.* Order the edges of $G$ so that every initial segment forms a connected graph; a graph search from any edge gives such an order. This yields a chain $K_2=H_1\subset H_2\subset\dots\subset H_{m(G)}=G$ of connected graphs. Each $H_{j+1}$ arises from $H_j$ by adding a pendant edge or an edge between existing non-adjacent vertices.

Vertex degrees in $H_j$ are at most those in $G$, so the ordered degrees satisfy the same three bounds. By Proposition 8, no $H_j$ is prunable. By induction every $H_j$ is retained. $\square$

A retained graph need not have a small gap. Retention without proof only enlarges the search.

## 9. Step 6: the exact certificate

### 9.1 The program

`work/bfs_exact.cpp` carries out the procedure of Proposition 9 with arguments `29 11 5 80`. It stores graphs as twin-class quotients.

**Generation.** For each class it adds a pendant edge at one vertex of the class. For each pair of classes that are not joined, including a class of size at least two paired with itself, it adds an edge between one vertex of each. Vertices in one class are interchangeable, so these are all one-edge extensions up to isomorphism. The classes are then recomputed.

**Identification of isomorphic graphs.** Each graph is stored under a key that lists class sizes and class adjacencies in a canonical order. The key determines the graph. Two graphs with equal keys are therefore isomorphic, and merging them loses nothing. A defect in the canonical ordering could only produce duplicates.

**Floating-point hint.** A Jacobi iteration in double precision proposes approximations to the two largest eigenvalues of $R$. These serve only to choose integers $p_1,p_2$ and a denominator $Q\in\{10,10^2,\dots,10^9\}$. No conclusion depends on their accuracy. A poor hint can cause a graph to be kept, or the run to abort, but it cannot cause a graph to be pruned.

**Exact inertia.** The inertia of the integer matrix $pD_m-QK$ is computed by symmetric $LDL^{T}$ elimination in fraction-free (Bareiss) form over multiprecision integers. The sign of the $k$-th diagonal entry of $D$ is the product of the signs of consecutive leading minors. A zero pivot is handled by a symmetric interchange.

If the remaining diagonal vanishes but some entry $b$ does not, adding one row and column to another gives the pivot $2b$. If the whole remaining block is zero, its order is added to $n_{\mathrm{zero}}$. All these operations are congruences. Every division is checked to be exact, and an inexact division or a capacity overflow aborts the run.

**Upper bound for $S_2$.** By Lemma 7 the program proves

$$n_{\mathrm{neg}}+n_{\mathrm{zero}}\le1\ \text{ at } p_2/Q,\qquad n_{\mathrm{neg}}+n_{\mathrm{zero}}=0\ \text{ at } p_1/Q,$$

so $\lambda_2(R)<p_2/Q$ and $\lambda_1(R)<p_1/Q$. By Lemma 6, $S_2(H)$ is at most the sum $U/Q$ of the two largest elements of the multiset formed by $p_1/Q$, $p_2/Q$ and each $d_i$ repeated $\min(m_i-1,2)$ times.

**The decision.** The graph $H$ is pruned only if $m-U/Q>2-\sqrt2$, that is, $x/Q<\sqrt2$ with $x=(2-m)Q+U$. This is decided by integers: it holds if and only if $x\le0$ or $x^2<2Q^2$. Equality cannot occur for $x\neq0$ because $\sqrt2$ is irrational. No floating-point number enters the test.

**Retained graphs.** Each retained graph is tested for being split by (0.1). For every retained non-split graph the program must prove $\mathrm{gap}_2\ge m+3-U/Q>2-\sqrt2$ in the same way with $Q=10^9$; if it cannot, it aborts. It also attempts to prove $m-S_2<2-\sqrt2$ by a matching lower bound. This classification is informative only.

If neither side of the threshold is proved, the graph is listed as *undecided* and retained.

### 9.2 Zero margin: the cycle $C_8$

No finite precision can prune a graph with $m-S_2$ exactly equal to $2-\sqrt2$, and none should be pruned, since the test is strict. This does happen. The eigenvalues of $C_8$ are $2-2\cos(\pi j/4)$, so the largest is $4$ and the next is $2+\sqrt2$ with multiplicity two. Hence

$$8-S_2(C_8)=8-(6+\sqrt2)=2-\sqrt2 .$$

The certificate lists it as the only undecided graph at $m=8$, with key `080101010101010101c500180a`. It is retained and its extensions are explored. As a graph in its own right it is harmless, as $\mathrm{gap}_2(C_8)=5-\sqrt2$.

In total $421$ graphs are undecided. All $421$ are retained and extended, whatever the true sign of their margin, so the proof makes no claim about that sign. Each non-split graph among them has passed the separate check $\mathrm{gap}_2>2-\sqrt2$, which has a margin of about $3$.

### 9.3 Certified output

The file `work/cert_exact.txt` records for each level the number of graphs, the counts below, the undecided keys, the pruned graph nearest to the threshold, and a SHA-256 digest of the retained list. Its final totals are as follows.

| Quantity | Value |
|---|---|
| Children generated within the degree bounds | 30,188,988 |
| Children pruned with an exact certificate | 21,558,288 |
| Children pruned without a certificate | 0 |
| Children retained, before merging | 8,630,700 |
| Distinct retained graphs, including $K_2$ | 887,428 |
| Retained non-split graphs | 845,569 |
| Retained non-split graphs without a certificate | 0 |
| Undecided graphs, all retained | 421 |
| Level at which no graph remains | $m=43$ |
| Certified lower bound for $\mathrm{gap}_2$ over retained non-split graphs | 610054130/1000000000 |

At $m=43$ all $214{,}158$ children are pruned. The denominators at which the pruning certificates were obtained are distributed as follows, and the counts sum to $21{,}558{,}288$.

| $Q$ | $10$ | $10^2$ | $10^3$ | $10^4$ | $10^5$ | $10^6$ |
|---|---|---|---|---|---|---|
| Certificates | 19,281,653 | 2,193,878 | 74,514 | 7,380 | 811 | 52 |

The minimum in the first table is reported with key `041b0102010d`. This is $Q_{27,0}$, the largest member of the extremal family with $d_1\le29$. The minimum is over retained graphs. For graphs descending from pruned ones the proof gives $\mathrm{gap}_2>2-\sqrt2$ and no more.

### 9.4 Reproduction

From the directory containing this manuscript:

```
g++ -O3 -std=c++20 -Wall -Wextra -Werror -pthread -o bfs_exact work/bfs_exact.cpp
./bfs_exact 29 11 5 80 > cert_new.txt
cmp cert_new.txt work/cert_exact.txt
lean BrouwerSharpBounds.lean
```

The integer type used by the program guards its assignment operator against assigning a value to itself, which the standard library copy requires, and the program builds without warnings and runs clean under the address and undefined behaviour sanitizers on a small cap.

The search output is deterministic and does not depend on the number of threads. A successful run ends with the line `CERTIFIED` and exit status zero. The SHA-256 digests of the files described here are:

```
1fce99d68c2c14f2616ebf20b1b8b6107bc69dda9ef8188cf04ff9baaed1f198  work/bfs_exact.cpp
291f9cbd850b0e0ddabcc4ef2cc7fbe459a19a70977e9067560fe7b34843ef40  work/cert_exact.txt
9b622bf5daf75a5c63b960245d3719be66dbcfb8a6548dd58e29fc73ede861a8  BrouwerSharpBounds.lean
```

The certificate file is a record of the run. It does not contain the $21{,}558{,}288$ individual inertia computations, so checking Step 6 means reviewing the source and running it again. The trusted base is the source code, the compiler and the hardware. The program itself is not formally verified.

## 10. Conclusion of the proof

Suppose $G$ is non-split and $\mathrm{gap}_2(G)\le2-\sqrt2$. By Step 1 we may take $G$ to be connected. By Proposition 5, $d_1\le29$, $d_2\le11$ and $d_3\le5$. By Proposition 9, $G$ is one of the graphs retained in the search at level $m(G)$. No graph is retained at $m=43$, hence none at any later level, so $m(G)\le42$.

Every retained non-split graph has been certified to satisfy $\mathrm{gap}_2>2-\sqrt2$, which is a contradiction. This proves the strict lower bound. With the limit in Section 5.1, the infimum equals $2-\sqrt2$ and is not attained. $\blacksquare$

## Appendix A. The 81 patterns of Section 6.1

The program uses only integers and fractions. For each count vector it finds the least $p_1,p_2\in\frac1{100}\mathbb Z$ above $4$ at which $T(p_1)$ has three positive eigenvalues and $T(p_2)$ has at least two. It prints `81 1127`: there are $81$ vectors, and the largest value of $100(p_1+p_2)$ is $1127$.

```python
from fractions import Fraction as Q
from itertools import product
TYPES = ((0,), (1,), (2,), (0,1), (0,2), (1,2), (0,1,2))
def positives(mu, count):
    T = [[(mu-4)*(i == j) - sum(Q(c, mu-len(s)) for s, c in zip(TYPES, count)
          if i in s and j in s) for j in range(3)] for i in range(3)]
    minor = lambda i, j: T[i][i]*T[j][j] - T[i][j]*T[j][i]
    e1 = T[0][0] + T[1][1] + T[2][2]
    e2 = minor(0,1) + minor(0,2) + minor(1,2)
    e3 = (T[0][0]*minor(1,2) - T[0][1]*(T[1][0]*T[2][2]-T[1][2]*T[2][0])
          + T[0][2]*(T[1][0]*T[2][1]-T[1][1]*T[2][0]))
    signs = [x > 0 for x in (1, -e1, e2, -e3) if x != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))
def least(k, count):
    n = 401
    while positives(Q(n, 100), count) < k: n += 1
    return n
patterns = worst = 0
for x, y, z, w in product(range(5), repeat=4):
    solo = (4-x-y-w, 4-x-z-w, 4-y-z-w)
    if min(solo) < 0: continue
    count = solo + (x, y, z, w)
    patterns += 1
    worst = max(worst, least(3, count) + least(2, count))
print(patterns, worst)
```

## References

1. A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012.

2. J. N. Cooper, Constraints on Brouwer's Laplacian spectrum conjecture, *Linear Algebra Appl.* (2021), doi:10.1016/j.laa.2020.12.028, arXiv:2003.03447.

3. K. Fan, On a theorem of Weyl concerning eigenvalues of linear transformations I, *Proc. Nat. Acad. Sci. USA* 35 (1949), 652-655.

4. S. Földes and P. L. Hammer, Split graphs, *Proc. 8th Southeastern Conf. on Combinatorics, Graph Theory and Computing* (1977), 311-315.

5. E. V. Haynsworth, Determination of the inertia of a partitioned Hermitian matrix, *Linear Algebra Appl.* 1 (1968), 73-81.

6. W. H. Haemers, A. Mohammadian and B. Tayfeh-Rezaie, On the sum of Laplacian eigenvalues of graphs, *Linear Algebra Appl.* (2010), doi:10.1016/j.laa.2009.03.038.

7. P. L. Hammer and B. Simeone, The splittance of a graph, *Combinatorica* 1 (1981), 275-284.

8. Kothari and Tudose, On Brouwer's Laplacian conjecture, arXiv:2606.12197v1 (June 2026).

9. J.-S. Li and Y.-L. Pan, A note on the second largest eigenvalue of the Laplacian matrix of a graph, *Linear Multilinear Algebra* 48 (2000), 117-121.

10. R. Merris, A note on Laplacian graph eigenvalues, *Linear Algebra Appl.* 285 (1998), 33-35.

11. Yuan and Zhang, On the Brouwer-type conjecture for signless Laplacian eigenvalues of graphs, arXiv:2609.31355 (September 2026).

12. Y. Zheng, A. Chang and J. Li, On the sum of the two largest Laplacian eigenvalues of unicyclic graphs, *J. Inequal. Appl.* (2015), doi:10.1186/s13660-015-0794-1.
