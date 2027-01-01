# Equilibrium stress rank and global rigidity of complete multipartite graphs

**Abstract.** Three strict integer inequalities, together with the vertex cut bound, decide generic global rigidity of a complete multipartite graph in any positive dimension. We determine the maximum rank even for flexible graphs. Apart from zero and full rank, the possibilities are twice the excess of the minimum degree over $d+1$, or a multiple of four determined by three parts.

We also identify exactly which rigid graphs have an edge belonging to no stress. This gives a classification of the counterexamples to Hendrickson's proposed converse. The proof counts parameters in a generic stress of prescribed rank. Its equality cases determine both rank and edge support. Section 7 treats the analogous counts for four symmetric cubes.

**Scope and attribution.** For $k\ge3$ and every $d\ge1$ the proposed contributions are the global rigidity test, the closed formula for maximum stress rank on rigid and flexible graphs, and the coloop and Hendrickson classifications. These are claims for review. The Gale setup and local scores follow [the earlier local study](https://github.com/Foundation-0/math0/pull/625), which also states the same generic rigidity-rank deficiency formula $\delta=\max(0,\mu,\sigma,\theta)$ in all dimensions and for any number of parts. We derive the dimension bound here as well, without a claim of priority between the studies.

For $k=2$ the global criterion is known from [Connelly, Gortler and Theran (2021)](https://arxiv.org/abs/2105.01389) and [Jordán (2022)](https://egres.elte.hu/qp/egresqp-22-02.pdf). Section 5 recovers the bipartite boundary. The stress criterion and parity argument come from Connelly and [Gortler, Healy and Thurston](https://arxiv.org/abs/0710.0926). Section 7 specialises Derksen's Hilbert count.

## 1. Exact statements

Let $G=K_{n_1,\ldots,n_k}$, $k\ge2$, $n_1\ge\cdots\ge n_k\ge1$, and $d\ge1$. Write

$$
 N=\sum_i n_i,\qquad m=N-d-1,\qquad
 T(u)=\binom{\max(u,0)+1}{2},\qquad H=\sum_i\binom{n_i}{2}.
$$

A placement in $\mathbb R^d$ is generic if its coordinates are algebraically independent over $\mathbb Q$. Equivalent placements have the same lengths on the labelled edges. Global rigidity means that every equivalent placement in $\mathbb R^d$ is congruent to the given one. Local rigidity imposes that requirement in a neighbourhood. Redundant rigidity means rigidity after deletion of each individual edge.

Let $s$ be the dimension of the equilibrium stress space and $\rho$ the largest matrix rank among its members at a generic placement. All stresses here are unrestricted real stresses. No condition on the signs of eigenvalues is imposed.

**Theorem 1.** The following formulas hold in every dimension.

* If $N\le d+1$, then $s=\rho=0$. Local and global rigidity are each equivalent to completeness.
* If $N\ge d+2$ and $n_1>m$, then $s=\rho=0$. Global rigidity fails. Local rigidity holds exactly when the other parts are $d$ singletons.
* Suppose $N\ge d+2$ and $n_1\le m$. Put $b=m-n_1$, $z_{ij}=n_i+n_j-m$, and define

$$
\begin{aligned}
 \mu&=H-T(m),\\
 \sigma&=-n_1+\sum_{j=2}^k\max\{0,T(n_j-b)-n_j\},\\
 t&=2m-n_1-n_2-n_3,\\
 \theta&=T(z_{12})+T(z_{13})+T(z_{23})-T(-t)-n_1-n_2-n_3,\\
 \delta&=\max\{0,\mu,\sigma,\theta\}.
\end{aligned}
$$

Omit $t,\theta$ and any branch requiring them if $k=2$. Then

$$
 s=\delta-\mu,\qquad
 \operatorname{rank}R_d(G)=dN-\binom{d+1}{2}-\delta .
$$

The maximum matrix rank is given by the first applicable line

$$
\boxed{\displaystyle
 \rho=
 \begin{cases}
 0 & \delta=\mu,\\
 m & \max(\mu,\sigma,\theta)<0,\\
 4\lfloor t/2\rfloor & \theta=\delta\ \text{and}\ n_2+n_3\ge m,\\
 2b & \text{otherwise}.
 \end{cases}}
\tag{1}
$$

In the third line $2\le t\le b$. The last two lines give positive rank strictly less than $m$. A generic member of the stress space attains the stated maximum. In particular, **the triangle line takes precedence in a tie with the star**, including when $n_2+n_3=m$.

At $b=0$, Section 5 gives $\theta\le\sigma=\mu$ when a triple exists, and $\sigma=\mu$ otherwise. Thus the last line has $b\ge1$. Counting the two small or cut regimes separately and splitting the triangle line by parity gives seven disjoint cases. For $n_2+n_3=m$ one has $t=b$, so the triangle rank equals $2b$ for even $t$ and $2b-2$ for odd $t$.

**Corollary 1 (global and local rigidity).** For $N\ge d+2$,

$$
 \boxed{\quad G\text{ is generically globally rigid in }\mathbb R^d
 \iff n_1\le m,\quad \mu<0,\quad \sigma<0,\quad \theta<0.\quad}
$$

Within $n_1\le m$, local rigidity replaces the three strict inequalities by weak ones. For a tripartite graph the third score uses the sole triple. Any number of further parts requires only the same three scores. After sorting, the test uses a linear number of arithmetic operations in $k$.

**Corollary 2 (Hendrickson).** For $N\ge d+2$ the connectivity is $N-n_1$. The graph is $(d+1)$-connected and redundantly $d$-rigid exactly when

$$
 n_1\le m,\qquad \mu<0,\qquad \sigma\le0,\qquad\theta\le0
 \tag{2}
$$

and the following exception does **not** hold

$$
 k\ge3,\qquad b=1,\qquad \sigma=0,\qquad n_3\ge3.
 \tag{3}
$$

Thus **all Hendrickson counterexamples** in this class are exactly (2) with $\max(\sigma,\theta)=0$, excluding (3). In (3) under (2), the unstressed edges are precisely those between two different parts of size at least three other than part 1. There are no counterexamples for $d\le2$, and there are examples for every $d\ge3$.

## 2. Gale coordinates and elementary bounds

Write $P$ for the placement matrix with points as rows and $\widehat P=[P\ \mathbf1]$. The rigidity matrix $R$ has one row per edge $uv$, with $p_u-p_v$ and $p_v-p_u$ in the corresponding blocks. A stress is a row dependence $\omega$.

Set $\Omega_{uv}=-\omega_{uv}$ on edges, set other off-diagonals to zero, and choose the diagonal to give zero row sums. Then $\Omega\widehat P=0$ is precisely equilibrium, and $s=|E|-\operatorname{rank}R$.

For $N\le d+1$, the points are affinely independent, and the incident edge directions at each vertex are linearly independent. Thus there are no stresses. The Gram matrix of differences from one vertex is positive definite and depends invertibly and linearly on the list of squared pair distances.

Varying one missing distance slightly gives nearby noncongruent realisations, for instance by Cholesky factorisation in the original span. Complete distances determine congruence.

For $N\ge d+2$, put $F=dN-\binom{d+1}{2}$. At a generic point the edge-length-squared map has locally constant rank, since a maximal minor is nonzero. The constant rank theorem makes its local fibre a manifold of dimension $dN-\operatorname{rank}R$.

Congruences form an embedded orbit of dimension $\binom{d+1}{2}$ since the points affinely span. Indeed an isometry is recovered continuously from its action on an affine basis. Hence rigidity is equivalent to rank $F$.

If $n_1>m$, there are $q=N-n_1\le d$ neighbours at each vertex of part 1. Their independent directions force all incident stresses to vanish. The remaining $q$ points admit no stress. With $x=d-q$,

$$
 F-|E|=n_1x-T(x)+\sum_{j>1}\binom{n_j}{2}.
$$

As $n_1\ge x+2$, this vanishes exactly as stated. Even in that case reflecting a single vertex of part 1 across the hyperplane through its $d$ neighbours changes a missing distance generically. This proves the first two regimes.

Now let $1\le n_i\le m$. Take an $N\times m$ matrix $V$ with columns a basis of $\ker\widehat P^T$, and rows $v_u^T$. A symmetric $\Omega$ annihilating $\widehat P$ has a unique representation

$$
 \Omega=VMV^T,\qquad M=M^T,\qquad
 \operatorname{rank}\Omega=\operatorname{rank}M.
$$

Indeed, for a left inverse $Y$ of $V$, use $M=Y\Omega Y^T$ and the inclusion of the columns of $\Omega$ in $\operatorname{im}V$. The constraints are exactly

$$
 v_u^TMv_v=0 \quad (u\ne v\text{ in the same part}).
 \tag{4}
$$

The diagonal remains free in (4). Equilibrium already imposes the required diagonal in $\Omega$.

**Free rows.** We may first take every entry of $V$ algebraically independent. All assertions used about (4) are invariant under invertible column transformations and nonzero individual row scalings, with the corresponding congruence on the space of forms. Here is a justification in both directions.

On the open set of maximal constraint rank, elimination gives a rational basis of the kernel. A rank bound for a general linear combination is tested by the coefficients of its minors. Forced zeros are tested by augmenting the constraint matrix.

Thus the generic values, including common-kernel dimensions, hold on nonempty open sets, and the property of having those values is invariant under these transformations. The left kernel of a generic free $V$ contains a vector $c$ with all entries nonzero. Deleting any row leaves column rank $m$, so no coordinate vanishes identically on this kernel, and finitely many proper subspaces cannot cover it.

Scale by $\operatorname{diag}(c)$ and complete $\mathbf1$ to a basis of the new left kernel. This realises the generic values at a placement. Gale bases vary rationally on minor charts of full-span placements. The invariant open conditions therefore hold on a nonempty open set of placements, hence generically.

Equivalently, a condition open on the maximal constraint-rank locus can be transferred there after first transferring that rank. All charts are defined over $\mathbb Q$. Real and complex generic ranks agree by polynomial nonvanishing.

Let $D$ denote the dimension of the dependencies among the $H$ functionals (4). Identifying these with symmetric products in $\operatorname{Sym}^2\mathbb R^m$ gives

$$
 s=T(m)-H+D=D-\mu,\qquad \operatorname{rank}R=F-D.
 \tag{5}
$$

In particular $D\ge\max(0,\mu)$.

For a subset $I$ of parts let $L_i=\langle v_u:u\text{ in part }i\rangle$, and let $W_I$ be the kernel of addition from $\bigoplus_{i\in I}\operatorname{Sym}^2 L_i$ to $\operatorname{Sym}^2\mathbb R^m$. Each $L_i$ has its indicated row basis. In these bases project a relation to its $\sum_{i\in I} n_i$ coefficients of squares. The kernel of this projection has dimension at most $D$ by (4). Consequently

$$
 D\ge\dim W_I-\sum_{i\in I}n_i.
 \tag{6}
$$

If a subspace of $W_I$ already has dimension $D+\sum_{i\in I}n_i$, its diagonal projection is onto. Each square in $I$ then belongs to the span of (4), so **every** stress form vanishes identically on each $L_i$ in $I$.

For a centre $c$ and chosen leaves $j$, the relations obtained by transferring a tensor in $\operatorname{Sym}^2(L_c\cap L_j)$ from $c$ to $j$ are independent across leaves, by the leaf slots. Their total dimension is $\sum_j T(z_{cj})$. For three parts $i,j,\ell$ transfer along all three pairs.

The kernel of this transfer map consists of one common tensor with the cyclic signs. Its dimension is $T(n_i+n_j+n_\ell-2m)$. Indeed, symmetric squares of two subspaces intersect in the square of their intersection, by extending a common basis, and the intersection dimensions of generic subspaces follow by stacking their defining equations.

Define $\sigma_c$ and $\theta_{ij\ell}$ by the displayed score formulas with the indicated indices. Taking all leaves with $T(z_{cj})\ge n_j$, and separately each triple, proves

$$
 D\ge\max(0,\mu,\max_c\sigma_c,\max_{i<j<\ell}\theta_{ij\ell}).
 \tag{7}
$$

When a star or triangle score equals $D$, all its parts have forced zero diagonals by (6). **Zero-profit leaves must be included** in this assertion.

**Reduction to leading scores.** A star with no positive leaf has negative score. Otherwise increasing its centre size by $u\ge0$ by exchanging with a larger part gains at least $u$ on a positive leaf.

For an unchanged leaf this follows from $T(z+u)-T(z)=uz+T(u)$ for $z>0$. If the positive leaf is the new centre, reversing that edge gains $u$ by the smaller leaf cost. All other profits are nondecreasing. The gain therefore covers the increase in the centre cost.

A triangle with one nonpositive overlap is bounded by the star at the opposite vertex. If all overlaps are positive, replacing one size by a larger one, up by $u$, gains at least $u$ on one incident term. The other incident gain covers the increase of the subtracted triple term, because $T$ is discretely convex and the triple argument is at most either incident argument.

Thus no positive-overlap triangle decreases on passage to the largest three. This proves that the right side of (7) is $\delta$. It also shows that if any star or triangle reaches $D\ge0$, a leading one does.

## 3. A rank-sensitive upper bound

We work with free rows. If $s=0$, (5) and (7) already give $D=\mu=\delta$. Suppose henceforth $s>0$. Choose the free entries of $M$ in a rational kernel chart of (4) algebraically independent over the rows. Then $\operatorname{rank}M=\rho>0$ and

$$
 \operatorname{trdeg}_{\mathbb Q}\mathbb Q(V,M)=Nm+s.
 \tag{8}
$$

Indeed the rows contribute $Nm$ independent coordinates and the free entries of $M$ contribute $s$. A polynomial in the latter with coefficients in $\mathbb Q(V)$ vanishes at this choice only if it vanishes on the entire stress space. We count parameters using additivity of transcendence degree, adjoining a transcendence basis at each step. Algebraic extensions for changes of coordinates cost no parameters.

Let $J$ be the parts on which every diagonal entry of every stress vanishes. This is an all-or-none property in each part. Vanishing of one specified diagonal on the whole kernel is an identity of generic matrix ranks, invariant under relabelling the free variables within a part.

Thus every row outside $J$ has **nonzero** norm for our $M$. Inside $J$, (4) makes each $L_i$ totally isotropic, meaning that the bilinear form vanishes on all pairs from $L_i$.

Write $h=\lceil\rho/2\rceil$. A symmetric form of rank $\rho$ uses at most $T(m)-T(m-\rho)$ parameters. There is an invertible principal block of size $\rho$, since a subset of the coordinate vectors induces a basis modulo the radical. The remaining square block is given by the vanishing Schur complement. We now condition on the form.

* In a part of size $a$ outside $J$, each new row is orthogonal to the preceding rows in that part. Those linear equations are independent by orthogonality and nonzero norms. This costs at least $\binom a2$ of the $ma$ parameters.

* In a part of size $a$ inside $J$, project modulo the radical to the nondegenerate space of dimension $\rho$. Let $p$ be the dimension of the projected span. Then $p\le\min(a,\lfloor\rho/2\rfloor)$ and $a\le m-\rho+p\le m-h$. To choose $p$ independent isotropic rows that are mutually orthogonal costs at least $T(p)$ parameters out of $p\rho$.

  After $j<p$ rows, their orthogonal complement has dimension $\rho-j$. The norm is a nonzero polynomial there since the induced nondegenerate quotient has dimension $\rho-2j>0$. So one loses $j+1$ parameters at this step. The other $a-p$ projected rows use at most $p(a-p)$ parameters. Radical lifts use at most $(m-\rho)a$. The total cost is at least

$$
 C_a(p)=(a-p)(\rho-p)+T(p).
$$

For $p<\min(a,\lfloor\rho/2\rfloor)$,
$C_a(p)-C_a(p+1)=a+\rho-3p-2\ge1$.
The minimum, by substitution for either parity of $\rho$, is

$$
 \gamma_h(a)=T(a)-T(a-h).
$$

Equality in this cost bound forces $p=\min(a,\lfloor\rho/2\rfloor)$.

The counts hold in **any** order of the parts, conditioned on previously chosen rows. Comparing their sum with (8) and using (5) gives the key bound

$$
 \boxed{\quad D\le\sum_{i\in J}\bigl(T(n_i-h)-n_i\bigr)-T(m-\rho).\quad}
 \tag{9}
$$

If $J=\varnothing$, this gives $D=0$, $\rho=m$, and $\mu<0$. Neither remaining leading score can be zero, by the equality assertion after (6). Conversely a nonempty $J$ will force a score to be tight.

### 3.1. The discrete maximisation

Suppose $J\ne\varnothing$. Sort its sizes as $a_1\ge\cdots\ge a_l$. For this subsection let $B=m-a_1$, $L=\min(B,\lfloor m/2\rfloor)$, and

$$
 \Psi(x)=\sum_{i=1}^l\bigl(T(a_i-x)-a_i\bigr)-T(m-2x).
$$

We have $h\le B$. If $2h\ge m$, then all $a_i\le m-h\le h$, contradicting $D\ge0$ in (9). Hence $2h<m$ and

$$
 D\le\Psi(h)-\mathbf1_{\rho\ \mathrm{odd}}(m-2h+1),
 \qquad \Psi(0)=\sum_i\binom{a_i}{2}-T(m)\le\mu<D .
 \tag{10}
$$

Maximize $\Psi$ over the integers $0\le x\le L$. Every maximiser is positive and has value at least $D$.

**Right endpoint.** If $a_1\le m/2$, the endpoint $\lfloor m/2\rfloor$ gives a negative value. Otherwise $L=B$ and $T(a_1-B)=T(m-2B)$. Thus

$$
 \Psi(B)=-a_1+\sum_{i>1}(T(a_i-B)-a_i)
      \le \sigma_c\le\delta
$$

for the corresponding centre $c$ in $G$. At equality with $D$, every other part of $J$ has nonnegative leaf profit and no positive leaf is missing.

**Interior.** Write $y_+=\max(0,y)$ and

$$
 \Delta(x)=\Psi(x+1)-\Psi(x)
 =2m-4x-1-\sum_i(a_i-x)_+,\qquad 0\le x<L.
$$

At an interior maximiser, $\Delta(x-1)\ge0\ge\Delta(x)$. If at least four $a_i>x$, then $\Delta(0),\ldots,\Delta(x)$ is nondecreasing, since
$\Delta(y+1)-\Delta(y)=\#\{i:a_i>y\}-4$.
All these differences would be nonpositive, contradicting $\Psi(x)>\Psi(0)$. With at most two $a_i>x$, each positive summand is at most $m-2x-1$ since $x<B$. This gives $\Delta(x)\ge1$, also impossible.

Exactly three $a_i>x$ remain. Put $u=2m-a_1-a_2-a_3$. Then

$$
 \Delta(x)=u-x-1,\qquad \Delta(x-1)\le u-x,
 \qquad x\in\{u-1,u\},\quad 1\le u\le B.
$$

The inequality allows extra sizes equal to $x$. If $x=u-1$ then $\Delta(x)=0$, so in both cases $\Psi(x)=\Psi(u)$. We have $a_2+a_3\ge m$, $a_3\ge u$, and $2u\le m$. For the last inequality, $u\le B$ suffices if $a_1\ge m/2$, which follows from $a_2+a_3\ge m$. Put $e_{ij}=a_i+a_j-m$ on these three indices. Then $a_i-u=e_{ij}+e_{i\ell}$ and $m-2u=e_{12}+e_{13}+e_{23}$. Expanding $T$ gives

$$
 \Psi(x)=\sum_{1\le i<j\le3}T(e_{ij})-\sum_{i=1}^l a_i
        =\theta_{\text{these three}}-\sum_{i>3}a_i\le\delta.
$$

Equality with $D$ requires $l=3$.

Both cases give $\max\Psi\le\delta$. By (7) and (10),

$$
 D=\delta=\Psi(h),\qquad \rho=2h.
 \tag{11}
$$

All counts in (9) are equalities. In particular the actual $h$ is a maximiser, and **every part in $J$ has size greater than $h$**, by either the nonnegative leaf profits at the endpoint or the three active sizes in the interior. Its projected span has dimension $h$ by equality in $C_a$.

### 3.2. Identifying the rank

We have proved that $J\ne\varnothing$ forces a star or triangle to attain $D$. The leading-score reduction and (6) show that $1\in J$, so $B=b$. Moreover $J$ is exactly the union of the supports of all attaining stars (including their zero-profit leaves) and all attaining triples.

One inclusion is (6). For the other, the endpoint realises an attaining star containing $J$, and the interior realises the whole of $J$ as an attaining triple.

We use a short fact about three totally isotropic subspaces $A_1,A_2,A_3$ of dimensions $a_1,a_2,a_3$ in dimension $m$, each pair spanning the ambient space. The intersection of any pair lies in the radical by pairing against the sum of the two spaces. If the triple intersection is zero, the three pair intersections form a direct sum $U$.

Indeed a relation among three vectors from those intersections puts each in the third space. With $u=2m-\sum a_i$, the quotient by $U$ has dimension $2u$ and the images have dimension $u$ and are pairwise complementary.

For example, $A_1\cap U$ is exactly the sum of its two incident intersections. On the quotient take two images as axes and the third as the graph of the identity, by identifying the axes. The descended form has matrix

$$
 \begin{pmatrix}0&C\\ C^T&0\end{pmatrix},\qquad C^T=-C .
 \tag{12}
$$

Thus its rank is $2\operatorname{rank}C$, a multiple of four at most $4\lfloor u/2\rfloor$. The even rank of an alternating form follows by splitting off nondegenerate two-dimensional blocks until it vanishes.

If the original spaces are generic and $u\le0$, the intersections of $A_1$ with the other two already span $A_1$, since their dimensions sum to $a_1-u$ and their common dimension is $-u$. The form is then zero because $A_1$ is radical and $A_1+A_2$ is the whole space.

If the actual $h<b$, we are in the interior case with exactly three forced parts. They have pairwise sums at least $m$. Their triangle score is $D$. Replacing by the largest three cannot decrease that score even if one overlap is zero.

To see this directly, the increment of $T(z)$ at $z\ge0$ over a positive integer step $v$ is at least $T(v)\ge v$, and the other increment covers the triple term as in Section 2. Hence the top triple is tight and is contained in $J$, so it is exactly $J$. We obtain $h\in\{t-1,t\}$. By (12) $h$ is even, giving $\rho=4\lfloor t/2\rfloor$.

If $h=b$, the rank is $2b$. Should the top triangle be tight with $n_2+n_3\ge m$, all three parts are forced and (12) gives
$2b\le4\lfloor t/2\rfloor\le2t\le2b$, with $t>0$ as just proved. This covers the tie. In every nonempty case $2h<m$, while $J=\varnothing$ gave full rank. This proves (1) and the stress and rigidity dimensions.

A useful arithmetic check on line three is that whenever $n_2+n_3\ge m$,

$$
 \mu-\theta=\sum_{j\ge4}\binom{n_j}{2}-\binom{\max(t,0)}{2}.
$$

Indeed all three overlaps are nonnegative. Expanding their triangular numbers gives the tail sum minus $t(t-1)/2$ plus $T(-t)$. Thus $t\le1$ would force $\mu\ge\theta$, so a maximising triangle would already trigger the zero case.

**A common kernel.** In every positive, deficient case there is a forced spanning pair with strictly positive overlap, since an attaining star or triangle has a positive pair term. Their intersection lies in the radical of every stress form.

Applying the surjection $V^T$ shows that the common kernel of the stress matrices strictly contains $\operatorname{im}\widehat P$. The same conclusion is immediate when $m>0$ and $s=0$. This observation permits a self-contained global argument in Section 6.

## 4. Edge support and the Hendrickson boundary

For $N\ge d+2$, deleting the complement of a largest part disconnects the graph if that part has size at least two. With fewer deletions at least two parts remain and the graph is connected. The complete graph has connectivity $N-1$. In all cases the connectivity is $N-n_1$.

An edge is a **coloop** of the rigidity matrix if its removal lowers the row rank. This happens exactly when its coefficient in every stress is zero. In a rigid graph, redundant rigidity therefore means no coloops. In particular it requires $s>0$. With $n_1\le m$, rigidity and $s>0$ together are exactly (2).

We first determine the coloops whenever $s>0$, allowing flexibility. All edges between two fixed parts have the same generic coloop status, by permutation of row variables. It is enough to decide if the bilinear pairing of the two row spans vanishes identically for the generic stress. A nonzero entry of a generic stress certifies the corresponding functional is nonzero on the stress space.

**An outside part.** The parameter count of Section 3 is exact, also when $J=\varnothing$ by (9). Given $M$, choose parts in either order, placing a part outside $J$ second. Its first row is unrestricted up to a nonzero norm condition and must use all $m$ parameters.

The first part has nonzero projected span, either by a nonzero norm or by the equality $p=h$ in Section 3. Forcing the new row orthogonal to this span would lose a parameter. Thus no such block vanishes.

**Two forced parts.** Modulo the radical their images are maximal totally isotropic $h$-planes in dimension $2h$, each its own orthogonal complement. Their pairing vanishes exactly when they coincide.

If $h\ge2$, fixing the first image and requiring the second to equal it would cost an additional $\binom h2>0$ parameters. Indeed the second group of $a$ projected rows would use at most $ah$ parameters in that fixed plane. The equality count in Section 3 requires

$$
 2ha-C_a(h)=ah+\binom h2.
$$

This rules out coincidence even if the variety of maximal isotropic planes has several components.

When $h=1$, the triangle rank is impossible by divisibility by four, so $b=1$ and the endpoint star is tight. All forced leaves have size at least three and every such leaf is forced, because $T(n_j-1)-n_j=n_j(n_j-3)/2$.

The centre is unique whenever two such leaves exist. Indeed if $n_1=n_2=m-1$ and $n_3\ge3$, subtraction gives

$$
 \mu-\sigma=-1+\sum_{j\ge3}\min\{\tbinom{n_j}{2},n_j\}\ge2.
$$

Here $t=2-n_3\le0$, so cancellation gives $\theta=\mu-\sum_{j\ge4}\binom{n_j}{2}$. Hence $s=0$, a contradiction.

The projected space is a nondegenerate plane with exactly two isotropic lines. In coordinates from one spanning pair the form is a nonzero multiple of $xy$. Each leaf spans the original space together with the centre, so all leaves project onto the line opposite the centre.

Precisely the leaf-to-leaf blocks vanish. Conversely if $b=1$ and $\sigma=D$ with $s>0$, a forced centre gives $1\le h\le b=1$. This proves (3) and the claimed coloop description. With Corollary 1 it proves Corollary 2.

**Independent deletion identity.** Let $G_{ij}$ merge parts $i,j$, removing all $n_i n_j$ edges of the block. The stresses of $G_{ij}$ are precisely those of $G$ vanishing on the block. Thus every edge there is a coloop exactly when $s(G_{ij})=s(G)$, using block symmetry.

Otherwise no edge there is a coloop. This yields an independent integer test for every single-edge deletion, including when $s=0$. A merger leaving a single part gives the edgeless graph with stress dimension zero.

## 5. Boundary checks and families

**Complete graphs and the cut.** For all singleton parts $H=0$ and (4) is empty, so $\rho=m$ when $m\ge1$. Completeness also settles the smaller cases. At $n_1=m$, one has $\sigma=\mu=\sum_{j>1}\binom{n_j}{2}-m$ and $\theta\le\mu$ by cancellation.

Thus a positive stress space here always has full rank available. At $n_1=m+1$ all stresses disappear. In particular, extending the three-score rule across this cut is invalid.

**Bipartite graphs.** Write the sides $a\ge c$, set $r=d+1$, $Q=\binom{d+2}{2}$, and suppose $N=a+c\ge d+2$. If $c<r$ the stress space is zero. Otherwise $z_{12}=r$ and

$$
 \sigma=\max(-a,Q-N),\qquad
 \mu=Q-N-(a-r)(c-r).
$$

Consequently

$$
 \delta=(Q-N)_+,\qquad s=(a-r)(c-r)+(N-Q)_+,\qquad
 \rho=\begin{cases}
 m & N>Q,\\
 2(c-r)&N\le Q .
 \end{cases}
$$

This includes zero rank at $c=r$ on the second line. For at least three vertices, global rigidity is exactly $c\ge d+1$ and $N\ge Q+1$. The exempt $K_{1,1}$ is globally rigid for all $d$.

This agrees with [Connelly-Gortler-Theran, Theorem 1.1 and §5](https://arxiv.org/pdf/2105.01389) and Jordán, Theorem 1.1. For both sides at least two the local boundary is $c\ge d+1,\ N\ge Q$.

The bipartite Hendrickson counterexamples are **exactly** $N=Q$ with both sides at least $d+2$, consistent with [Gortler-Healy-Thurston §3.4](https://arxiv.org/pdf/0710.0926#page=19). Such sides exist for every $d\ge3$ since $Q\ge2(d+2)$. In dimension two, $K_{3,3}$ is minimally rigid and $K_{3,4}$ has a one-dimensional stress space of maximum rank four.

In dimension three, $K_{5,5}$ has one stress up to scale, of rank two out of six, while $K_{6,4}$ at the same total has no stress. The graph $K_{d+1,d+1}$ is globally rigid for $d=1$, minimally rigid for $d=2$, and flexible and stress-free for $d\ge3$.

**Low dimensions.** Suppose $d\le2$, (2) holds and $b\ge1$. A positive leaf profit requires $z_{1j}\ge3$ since $n_j\ge z_{1j}+1$. But $z_{1j}=d+1-\sum_{i\ne1,j}n_i\le3$, so this requires a bipartite graph in dimension two. There $n_2=b+3\ge4$ and $6-N<0$. Otherwise $\sigma<0$ is immediate.

In a triple every $z_{ij}\le2$, hence $T(z_{ij})\le n_j$, with equality only for $z_{ij}=2,\ n_j=3$. Assign the three terms cyclically. Equality throughout would require three sizes 3 and all overlaps 2, impossible for $d\le2$. Thus $\theta<0$. The case $b=0$ was settled above, proving there are no low-dimensional counterexamples.

**Multipartite families with no singleton parts.**

* For an integer $l\ge4$, take one part of size $7l$ and $l$ parts of size 8 in dimension $8l-4$. Here $m=7l+3,\ b=3,\ (\mu,\sigma,\theta)=(-6,0,14-7l)$. Each leaf contributes $T(5)-8=7$. These graphs meet Hendrickson's conditions with $s=\rho=6$, arbitrarily far from full rank.

* For $z\ge4$, put $a=T(z)$, $m=z^2$, $t=z(z-3)/2$. Take three parts of size $a$ and $j$ further parts of size 2, with $0\le j<\binom t2$, in dimension $3a+2j-m-1$. All leading overlaps equal $z$, $b=z(z-1)/2$, and direct substitution gives $\theta=0,\ \sigma=-a,\ \mu=j-\binom t2$.

  Thus $s=\binom t2-j$ and $\rho=4\lfloor t/2\rfloor$. All satisfy Hendrickson and fail global rigidity. In particular $K_{10,10,10}$ in dimension 13 has a unique stress up to scale of rank four out of sixteen.

* Compare $K_{9,6,2}$ in dimension 6 and $K_{9,6,3}$ in dimension 7. Both have $m=10,\ b=1,\ \sigma=0,\ \rho=2$. The first is a Hendrickson counterexample. The second has 18 coloops, all between the parts of sizes 6 and 3. The zero-profit leaf changes the answer.

**Minimum order.** For $d\ge3$, adjoining $d-3$ singleton parts to $K_{5,5}$ gives a counterexample on $d+7$ vertices. Indeed $m=6$, $b=1$, $\mu=-1$, $\sigma=0$ and any leading triangle has score $-1$. Thus $s=1$ and $\rho=2$.

This order is minimal. If $m\le5$, the case $b=0$ is settled above. For $b\ge1$, positive profit requires a leaf of size at least four. This forces $m=5$, $b=1$ and two parts of size four. A third such part violates $\mu<0$, so the total profit is at most two and $\sigma<0$.

For a triple with $b\ge1$, assigning the pair terms cyclically gives $T(z_{ij})\le T(n_j-1)\le n_j$ for $n_j\le3$. If all sizes are at most three, equality requires three threes and $m=4$, when the subtracted triple term is positive.

If a four occurs, $m=5$. With two fours, $\mu<0$ forces $n_3\le2$ and the pair sum of triangular numbers is at most eight. With one four, $T(n_j-1)\le n_j$ on the other two and their mutual overlap is at most one. Thus $\theta<0$ throughout.

A separate parity boundary is $K_{12,9,6,2}$ in dimension 13. Here $m=15,\ b=t=3,\ \mu=-2,\ \sigma=\theta=0$. The two-dimensional stress space has maximum rank four. Taking $2b=6$ at this tie would give a false theorem.

The tie at $K_{16,12,9}$ in dimension 15 has $b=t=5$, scores $(\mu,\sigma,\theta)=(-9,1,1)$ and $(s,\rho)=(10,8)$. For $K_{16,12,9,5}$ the scores in dimension 19 are $(-21,-7,-10)$, giving $(21,22)$. In dimension 20 the scores are $(1,1,1)$, giving $(0,0)$.

At $K_{21,18,12}$ in dimension 20 one still has $n_2+n_3=m=30$ and $b=t=9$. But $T(3)-12=-6$, so the third part contributes nothing to the star. The scores are $(-36,6,0)$ and $(s,\rho)=(42,18)$. The triangle value 16 would miss the maximum.

## 6. Why the matrix criterion decides global rigidity here

Throughout this section assume $N\ge d+2$, so $m>0$. One may apply the [Connelly-Gortler-Healy-Thurston criterion](https://arxiv.org/pdf/0710.0926#page=3) directly to (1). For completeness we give the needed argument, adapting the tangent-space and parity method of [Gortler-Healy-Thurston §§2, 4](https://arxiv.org/pdf/0710.0926).

Our necessity proof uses the extra common kernel already established in Section 3.2. A rank deficit for individual matrices alone would not in general be a linear-algebra proof of an extra common kernel.

Let $f$ be the vector of squared edge lengths, so $df=2R$. We use one elementary fact about algebraic independence in characteristic zero. If quantities $y_1,\ldots,y_l$ are algebraically independent over a base field $K_0$ and belong to a finitely generated extension, the formal partial derivatives in these quantities extend to derivations of that extension.

Extend the list to a transcendence basis, differentiate rational functions keeping the additional variables fixed, and extend across each algebraic generator $\alpha$ with minimal polynomial $g$ by

$$
 D\alpha=-\frac{(Dg)(\alpha)}{g'(\alpha)},
$$

where $Dg$ differentiates coefficients. The denominator is nonzero by separability. This rule preserves the defining ideal $(g)$, so it defines a derivation on the extension. In particular a list of independent rational functions has independent Jacobian rows over the function field, by applying these derivations and the chain rule.

**Sufficiency.** Choose a maximal algebraically independent sublist $f_I$ over $\mathbb Q$. For each $j\notin I$ take a polynomial relation $g_j(f_I,f_j)=0$ by clearing denominators in the minimal polynomial of $f_j$ over $\mathbb Q(f_I)$. Its derivative in the $j$-th argument is nonzero at the generic value $y=f(P)$.

The gradients $\nabla g_j(y)$ in edge space are independent by their separate $j$-coordinates, and annihilate $df$ at **every** preimage of $y$. They span the stresses at $P$, because the rows for $I$ are independent by the preceding derivation argument and genericity.

Thus if $\rho=m$, every equivalent placement has its coordinate columns in the kernel of a full-rank stress, hence is affine in $P$, say $q_i=Ap_i+c$ in column notation. Put $S=A^TA-I_d$. Each edge direction $w$ satisfies $w^TSw=0$. The velocities $Sp_i$ form an infinitesimal motion.

By (1) and (5) we have local rank $F$, so infinitesimal motions are precisely translations and skew linear maps, which already supply the whole kernel dimension. Affine spanning forces $S$ skew and symmetric, hence zero. This is congruence.

**Necessity in the presence of an extra common kernel.** A flexible framework is already excluded. Suppose the generic placement is locally rigid, $m>0$, and

$$
 K=\bigcap_{\omega\text{ a stress at }P}\ker\Omega(\omega),\qquad
 \dim K>d+1.
$$

We prove there must be a second congruence class. For zero stresses this intersection is $\mathbb R^N$.

1. **A linear target.** Near $P$, the map $f$ is a submersion onto a local smooth image $S_0$ by the constant rank theorem. Let $\gamma$ send a point of $S_0$ to its tangent plane as a linear subspace of edge space.

   The map $\gamma$ has constant rank in a sufficiently small neighbourhood of $y$. Indeed $\gamma\circ f$ is the column space of $df$, rational on a nonzero minor chart. Its differential has maximal rank at the generic point, and $f$ is a submersion onto $S_0$.

   Put $T_0=T_yS_0$. The local fibre of $\gamma$ at $T_0$ is open in a **linear** subspace $A_0$ of edge space. To see this, along that fibre both $T_0$ and

   $$
    B_0=\operatorname{im}d\gamma\ \subset\
    \operatorname{Hom}(T_0,\mathbb R^E/T_0)
   $$

   are constant after shrinking the chart. The latter is the tangent space to the local constant-rank image at the fixed value $T_0$. At each point of the fibre, $d\gamma(u)v=d\gamma(v)u$ in the quotient, as follows by writing the submanifold locally as a graph over $T_0$ and differentiating twice. Consequently the fibre tangent is always
   $\ker d\gamma=\bigcap_{B\in B_0}\ker B=:A_0$.

   A connected small patch with this constant tangent is open in $y+A_0$, since projection to the quotient by $A_0$ has zero derivative there and projection onto $A_0$ has invertible derivative. Scaling the placement slightly scales the measurement vector and leaves the tangent plane unchanged, so $y\in A_0$.

   Near $P$, the preimage of this fibre consists exactly of placements with columns in $K$. Indeed $df$ has constant rank and its image equals $T_0$ precisely when every vector of $T_0^\perp$ is still a stress.

   Denote this linear space of placements by $K^d$. Thus $f(K^d)\subset A_0$ globally by the polynomial identity on a relative open set. Moreover $df_P$ restricted to $K^d$ surjects onto $A_0$, by the submersion preimage description.

2. **Quotienting congruences.** Let $W=K\cap\mathbf1^\perp$, $w=\dim W>d$, and centre the placements. Translation does not affect $f$ or its differential. Because of local rigidity the restricted differential on $W^d$ has kernel exactly the rotations, of dimension $d(d-1)/2$. Hence

   $$
    \dim A_0=\ell=dw-d(d-1)/2.
   $$

   Congruence classes of centred placements with columns in $W$ are their Gram matrices $X=QQ^T$, precisely positive semidefinite matrices on $W$ of rank at most $d$, extended by zero on $W^\perp$. Equal Gram matrices give an isometry of the spanned vectors extending to an orthogonal map. On this closed set the measurement map is linear,

   $$
     L(X)_{ij}=X_{ii}+X_{jj}-2X_{ij}.
   $$

   Its values lie in $A_0$. It is proper there, since bounded edge lengths bound all pair distances along paths in the connected graph, and centring then bounds every position and Gram entry.

   The rank-$j$ stratum has smooth rational charts of dimension $\ell_j=wj-j(j-1)/2$. In coordinates on $W$ use a positive definite principal $j$-block and the rectangular block, filling the remainder by Schur complement. The zero matrix is the rank-zero stratum.

   At the Gram matrix $X_0$ of the centred $P$, the differential on the rank-$d$ stratum is invertible since the composition with $Q\mapsto QQ^T$ already surjects and $\ell_d=\ell$. All lower strata have dimension at most $\ell-(w-d+1)\le\ell-2$.

3. **Parity.** Suppose $X_0$ were the only preimage of $y$ in this set. Take linear coordinates on $A_0$ whose first coordinate is the negative of one edge coordinate, possible because that edge has positive squared length at $y$. Consider the ray

   $$
    y+\lambda(1,\eta_2,\ldots,\eta_\ell),\qquad \lambda\ge0.
   $$

   Choose the slopes algebraically independent over the field generated over $\mathbb Q$ by the coefficients of the charts, $L$, coordinates and $y$. At any preimage with $\lambda>0$, the $\ell-1$ ratios
   $(L(X)_i-y_i)/(L(X)_1-y_1)$, $i>1$, equal those independent slopes. This excludes the lower strata by their parameter counts. In a top chart the Jacobian of these ratios has rank $\ell-1$ **at that point**.

   Indeed extend the formal partial derivatives in the slopes to the field generated by the chart parameters at that point. The chain rule applied to the ratio identities gives a right inverse to the Jacobian.

   At $\lambda=y_e$ (using $y_e$ for the original squared length), the condition $L(X)_e=0$ means $q_u=q_v$. This has codimension $d$ in the top stratum $\mathcal S_d^+$, since the edge difference is a nonzero functional on $W$ in each column and quotienting by rotations removes the same dimension. The same parameter count excludes hits for $d\ge2$.

   For $d=1$ a coincidence, including $q_u=q_v\ne0$, lies in the boundaryless interior of $\mathcal S_1^+$ as long as the placement has rank one. The denominator $L_1-y_1=y_e\ne0$ preserves the ratio Jacobian rank $\ell-1$. A fold in the ray parameter there creates no boundary point.

   The inverse image of the positive ray is therefore a smooth one-dimensional manifold. At the endpoint there is just one boundary point by local invertibility and the singleton assumption.

   The whole inverse image is compact by properness, since nonnegativity of the selected squared length bounds $\lambda$. This contradicts the even number of boundary points of a compact one-dimensional manifold, whose components are circles or closed intervals. The second congruence class follows.

This proves the required global criterion for the present graphs, using Section 3.2 for the common kernel and Section 2 for the exceptional sizes. It completes the proofs of Theorem 1 and both corollaries.

## 7. Theorem 2. Cubic relations for four subspaces

This section concerns the sum of full symmetric powers. Let $V$ have dimension $m$ over a field of characteristic zero. For $k$ subspaces $L_i$ of dimensions $a_i$, put $c_i=m-a_i$, $L_I=\bigcap_{i\in I}L_i$, $L_\varnothing=V$. Assume transversality, meaning

$$
 \dim L_I=h_I=\max\left(0,m-\sum_{i\in I}c_i\right)
$$

for every $I$. Generic subspaces satisfy this condition because every stack of their defining linear equations has the largest possible rank. Write $B_r(u)=\binom{u+r-1}{r}$ for $r>0,\ u\ge0$, and set

$$
 w_r=\dim\ker\left(\bigoplus_i\operatorname{Sym}^r L_i
                  \longrightarrow\operatorname{Sym}^r V\right).
$$

**Theorem.** For $r\ge k-1$, $k\ge2$, all relations are generated by putting the same tensor from $\operatorname{Sym}^r L_{ij}$ in two slots with opposite signs. Their dimension is

$$
 w_r=\sum_{|I|\ge2}(-1)^{|I|}B_r(h_I).
$$

In particular, for $k=4$ and $r=3$, write $b_I=B_3(h_I)$. Then

$$
 \boxed{w_3=\sum_{i<j}b_{ij}-\sum_{i<j<\ell}b_{ij\ell}+b_{1234}.}
$$

For $m\ge a_1\ge a_2\ge a_3\ge a_4\ge1$, define the proposed cubic bound by

$$
 M=\sum_i B_3(a_i)-B_3(m),\quad
 S_i=\sum_{j\ne i} b_{ij},\quad
 D_{ij\ell}=b_{ij}+b_{i\ell}+b_{j\ell}-b_{ij\ell},\quad
 W=\max(0,M,\max_i S_i,\max_{i<j<\ell}D_{ij\ell}).
$$

The complete criterion for strict excess is

$$
 \boxed{\quad w_3>W \iff
 a_1<m,\qquad \sum_i a_i\le 3m-3,\qquad
 a_1+a_4>m,\qquad a_2+a_3>m.\quad}
$$

The inclusion-exclusion count belongs to the Hilbert function theory of transversal subspace arrangements.

See [Derksen, *Hilbert Series of Subspace Arrangements*, Theorem 4.6 and Corollary 4.8](https://arxiv.org/pdf/math/0510584) and [Conca and Tsakiris, *A complex associated to a family of ideals and applications to subspace arrangements*](https://arxiv.org/abs/2610.13450). We prove the needed degree threshold and the criterion directly.

**Proof.** For $s\ge0$ use the complex

$$
 C^p(s)=\bigoplus_{|I|=p}\operatorname{Sym}^s(L_I^*),
 \qquad 0\le p\le k,
$$

omitting zero-dimensional intersections even when $s=0$. The map $d$ to a component indexed by $J=\{j_1<\cdots<j_{p+1}\}$ is the sum of restrictions from $J\setminus\{j_t\}$ with signs $(-1)^{t-1}$. Removing two indices in opposite orders gives $d^2=0$.

We prove exactness at $C^p(s)$ for $p\ge1,\ s\ge k-p$. At $p=k$ the last restriction is surjective whenever the last space is present. Thus the only required case with $s=0$ holds. If the defining equations of all the $L_i$ are jointly independent, they form disjoint blocks of coordinates after a basis change. For $s>0$ decompose by monomials.

A monomial occurs for all subsets of the blocks of variables it avoids. If it avoids no block, it occurs only at $p=0$. Otherwise the differential in that component of the complex is exterior multiplication by the sum of the basis vectors of the avoided blocks. Contraction with a coordinate functional taking value one on this sum satisfies $d\iota+\iota d=1$, proving exactness.

To pass to any transversal configuration with $\sum c_i>m$, embed $V$ into $\bigoplus_i V/L_i$ by the quotient maps. The common kernel is zero, and the $L_i$ are the sections of the zero-coordinate-block subspaces. Cut the larger ambient space down to $V$ one hyperplane at a time. At each step choose an equation $\lambda$ vanishing on $V$ but nonzero on every current positive-dimensional intersection.

This is possible because at current dimension $n>m$ each such intersection has dimension $n-\sum_{i\in I}c_i>h_I$, so none is contained in $V$. Finitely many proper linear subspaces cannot exhaust the permissible equations over an infinite field. The cut preserves transversality by reducing every positive dimension by one.

Denote the complex after a cut by $C'$. For $s\ge1$ there is a termwise exact sequence

$$
 0\longrightarrow C^\bullet(s-1)\xrightarrow{\ \lambda\ }
 C^\bullet(s)\longrightarrow C'^\bullet(s)\longrightarrow 0.
$$

Indeed, a polynomial restricting to zero on a hyperplane is divisible by its equation. For $1\le p<k,\ s\ge k-p$, lift a cocycle of $C'^p(s)$ to $x\in C^p(s)$. Then $dx=\lambda y$ for a cocycle $y$ at $(p+1,s-1)$, by injectivity.

Exactness before the cut gives $y=dz$ and then $x-\lambda z=du$, since both positions satisfy the degree bound. Restricting back gives the required boundary. This proves the claim by induction through the cuts.

For $r\ge k-1$ the complex is therefore exact at every $p\ge1$. Dualising gives the assertion on generators and taking alternating dimensions gives the formula. The uniform threshold is sharp. For $k\ge3$, take $k$ distinct lines in a two-dimensional space. Pair intersections vanish, yet their degree-$(k-2)$ powers belong to a space of dimension $k-1$.

It remains to characterise the strict inequalities in the cubic case. The dimension of the space of cubics vanishing on all four subspaces is

$$
 w_3-M=\sum_{I\subseteq[4]}(-1)^{|I|}b_I
       =[x^{m-1}]\prod_{i=1}^4\frac{1-x^{c_i}}{1-x},
$$

by $\sum_{u\ge1}B_3(u)x^{u-1}=(1-x)^{-4}$. This coefficient is positive precisely when every $c_i\ge1$ and $m-1\le\sum_i(c_i-1)$, since the product then counts sums of four integers in the intervals $[0,c_i-1]$. These are the first two conditions.

Assume them. The pair relations incident to $i$ span a space of dimension $S_i$, by projection to the other slots. They generate everything if no two other subspaces meet nontrivially. If $L_j\cap L_\ell\ne0$ for $j,\ell\ne i$, transversality and $c_i>0$ give $v\in L_j\cap L_\ell$ outside $L_i$.

The corresponding relation on $v^3$ lies outside the star span because its $j$-component does not belong to $\operatorname{Sym}^3 L_i$. A linear form vanishing on $L_i$ but nonzero at $v$ certifies this. Thus $w_3>\max_i S_i$ exactly when $a_2+a_3>m$, by considering the two largest sizes remaining after each deletion.

For a triple, the dimension of the relations supported on it is $D_{ij\ell}$ by the result for $k=3$. It is strictly smaller than $w_3$ precisely when the omitted index belongs to some nonzero pair intersection, by the pair generators. This holds for every omission exactly when $a_1+a_4>m$. Together these prove the criterion. $\square$

**Consequences and checks.** Four 3-spaces in dimension 5 give six independent pair relations, vanishing triple terms, and rank $40-6=34$. The excess over $W=5$ is one. For every $t\ge1$, four $4t$-spaces in dimension $7t$ give $w_3=6B_3(t)$ and $W=3B_3(t)$, since $4B_3(4t)-B_3(7t)<0$. Thus the excess is unbounded. The missing relations come from using all six pairs simultaneously.

The independent check in `verify_gale_duality.py` expands cubic products in the symmetric algebra and compares the dimension of the annihilator with the inclusion-exclusion count. The computations illustrate the formulas on finite samples. The proofs above use characteristic zero.

## 8. What the computations certify

The formal decision procedure takes a dimension and a descending list of positive part sizes. For two parts it sets the third size to zero and the triangle score to $-1$. This preserves the maximum with zero and all strict sign tests. The decision theorems concern the integer model. Sections 2 to 6 connect it to generic placements.

Each modular certificate gives matrices $B,C,D$ over the field of order $1\,000\,003$. Selected rows of $B$ form an identity matrix, $C=C^T$ and $CD=I_r$. Hence $BCB^T$ has rank at most $r$ and contains $C$ as an invertible principal submatrix. The checks also give $B^T\mathbf1=0$ and zero entries off the diagonal within each part.

Since $N-r\ge d+1$, we can extend $\mathbf1$ to $d+1$ independent vectors in $\ker B^T$. These columns give a placement of full affine span with this equilibrium stress. The certificate proves existence over the finite field. It does not require those placements to be generic.

The direct program obtains a basis implicitly by eliminating the transposed rigidity matrix. Each sampled stress gives a rank lower bound at that placement. If an edge weight stays zero, the program checks every free coordinate in turn. The second program solves the symmetric constraints (4) on different placements. Both compare attained ranks with the characteristic-zero predictions.
