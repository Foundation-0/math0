# Why the same bound appears four times

Let $G$ be a finite undirected simple $d$-regular graph with $n$ vertices and $m$ edges. Write $A$ for its adjacency matrix, $r=d-1$, and $\rho=2\sqrt r$. Assume $d\geq2$ until the forest case below. The word Ramanujan means the **closed** condition $|\lambda|\leq\rho$ on the nontrivial spectrum. An endpoint is allowed and is recorded explicitly.

## 1. What does a step on the universal cover remember?

Unfold a connected component at a vertex. A vertex of the unfolding is a nonbacktracking walk, joined to its one-step extensions. The root has $d$ choices. At every later step one edge returns to the parent, leaving $r$ children. This single excluded edge determines the recurrence.

In the orthonormal basis of normalised level indicators the first adjacency weight is $\sqrt d$ and every subsequent weight is $\sqrt r$. The determinant $P_k$ of $xI$ minus a length-$k$ tail of this Jacobi matrix satisfies

$$
P_0=1,\qquad P_1=x,\qquad P_{k+1}=xP_k-rP_{k-1},
\qquad P_k=r^{k/2}U_k(x/(2\sqrt r)).
$$

Indeed $U_k(\cos\theta)=\sin((k+1)\theta)/\sin\theta$. Substitution gives both the recursion and the orthogonality
$\int_{-1}^1 U_i(t)U_j(t)\sqrt{1-t^2}\,dt=(\pi/2)\delta_{ij}$.
The largest tail eigenvalue is $2\sqrt r\cos(\pi/(k+1))$. These finitely supported radial tests approach $\rho$ from below.

Why can the exceptional first edge or a nonradial test fail to increase the norm? Orient each edge of the infinite tree towards a fixed end. Each vertex now has one parent and $r$ children. On each edge,

$$
2|f_{\rm parent} f_{\rm child}|
\le r^{-1/2}|f_{\rm parent}|^2+r^{1/2}|f_{\rm child}|^2.
$$

Summing gives $|\langle Af,f\rangle|\le 2\sqrt r\|f\|^2$ for every finitely supported $f$. Thus the norm is exactly $\rho$.

The exceptional first weight does change the spectral **measure**. For the resolvent $(zI-A)^{-1}$ the forward subtree entry solves $h=1/(z-rh)$, with $h\sim1/z$ at infinity. The root entry is $1/(z-dh)$. Taking the negative imaginary boundary value divided by $\pi$ gives the Kesten–McKay density

$$
\frac{d\sqrt{4r-x^2}}{2\pi(d^2-x^2)}
\quad (|x|<2\sqrt r).
$$

The Chebyshev weight belongs to the homogeneous tail. Accounting for the root produces the denominator in this density. See also [Chebyshev polynomials and nonbacktracking walks](https://arxiv.org/abs/2406.05759).

## 2. Why does a real interval become a circle?

Let $S,T$ be the vertex-by-directed-edge tail and head incidence matrices, and $J$ the permutation reversing arcs. The Hashimoto operator $B=T^\top S-J$ continues a walk and forbids reversal. Use $J^2=I$, $ST^\top=A$, $SJT^\top=dI$ and the rectangular determinant identity $\det(I-XY)=\det(I-YX)$. Factoring $I+uJ$ first yields

$$
\begin{aligned}
\zeta_G(u)^{-1}=\det(I-uB)
 &= (1-u^2)^m\det\left(I-uS(I+uJ)^{-1}T^\top\right)\\
 &= (1-u^2)^{m-n}\det(I-uA+ru^2I).
\end{aligned}
$$

The first equality follows by expanding the formal logarithm using $\mathrm{tr}(B^k)$ and grouping cyclic nonbacktracking walks by their primitive cycles. The calculation in rational functions is a polynomial identity, including $u=\pm1$. [Rangarajan](https://arxiv.org/abs/1706.00851) gives a combinatorial proof.

For a monic factor $f$ of degree $h$ define

$$
D_f(u)=u^h f(u^{-1}+ru)=\prod_{f(\lambda)=0}(1-\lambda u+ru^2).
$$

Substitution is multiplicative. Remove the cycle factor and the contributions from $\lambda=d$ and $\lambda=-d$ with their actual multiplicities. These contributions are $(1-u)(1-ru)$ and $(1+u)(1+ru)$. This defines precisely which poles are called nontrivial, even when some factors coincide.

Each remaining quadratic has reciprocal roots in $z=\sqrt r\,u$. Its equation is $z+z^{-1}=\lambda/\sqrt r$, the same characteristic equation as the normalised Chebyshev recurrence. For a real quadratic $z^2-az+1$ the closed Jury conditions reduce to $2-a\geq0$ and $2+a\geq0$. One can see sufficiency directly from the discriminant and product of the roots. The product is one, so both roots in the closed unit disk must lie **on** its boundary. Equality gives a double root at $1$ or $-1$. A strict disk-stability test would reject these reciprocal factors.

To implement the paired inequalities without extracting any root, form the integer polynomial

$$
H(t)=(-1)^h f(\sqrt{t+4r})f(-\sqrt{t+4r})
     =\prod_\lambda(t+4r-\lambda^2).
$$

If each pair passes, every coefficient is nonnegative. Conversely nonnegative coefficients exclude a positive zero, so no real $\lambda$ can have $\lambda^2>4r$. Real-rootedness is essential. It follows here from symmetry, and is separately tested in the Python Jury routine. This integer test and Sturm counting must agree. The graph Riemann hypothesis in this convention is exactly the statement that all remaining poles have modulus $r^{-1/2}$.

## 3. How do the certificates handle multiplicity and equality?

The identities $x^\top(dI\mp A)x=\sum_{ij\in E}(x_i\mp x_j)^2$ determine the trivial eigenspaces. The multiplicity of $d$ is the number $c$ of connected components. The multiplicity of $-d$ is the number $b$ of bipartite components. Thus the exact quotient is

$$
f(x)=p_A(x)/[(x-d)^c(x+d)^b].
$$

In particular only one copy of each applicable linear factor is removed on a connected graph. The Python analysis also treats $d=0,1$ separately. Isolated vertices contribute a single zero each and isolated edges contribute $1,-1$. There is no residual spectrum, the inverse zeta polynomial is one, and no positive-branching circle is asserted.

For a signed or unsigned adjacency matrix $C$, Python uses the trace form of Faddeev–LeVerrier,

$$
c_0=1,\quad k c_k=-\sum_{j=1}^k c_{k-j}\operatorname{tr}(C^j),
\qquad p_C(x)=\sum_{k=0}^n c_k x^{n-k}.
$$

Every division must be exact. Walk counts are packed into integer rows with digit base greater than $2d^n$ for $d\geq1$. At step $k$ the absolute value of each entry is at most $d^k$. Adding half a base to each signed digit before extraction handles borrows. The packed sums are ordinary integer matrix operations.

For the graph certificate the quotient is written as $\prod_j f_j^j$ with squarefree, pairwise coprime monic blocks ordered by increasing multiplicity. This is a factorisation over $\mathbb Q$ by multiplicity. Irreducible factorisation is unnecessary. For a squarefree polynomial the Sturm chain starts at $f,f'$ and continues by negative remainders with positive rescalings. Variation counts ignore zero entries. At a simple root the count agrees with its right limit. Thus $V(-\infty)-V(-\rho)$ includes a root at $-\rho$, which must be subtracted for the open lower tail. The upper tail is $V(\rho)-V(+\infty)$.

Every evaluation at $\pm\rho$ has the form $a+b\sqrt{4r}$. When the terms disagree in sign, compare $a^2$ to $4rb^2$. This also detects exact cancellation when $4r$ is a square. Repeated roots are reduced to distinct roots before counting in Python. The C Euclidean chain takes the outside one-sided limits using derivatives to handle common zeros.

### An independent characteristic-polynomial proof

The C verifier multiplies each supplied block once, including each distinct trivial factor, to obtain $R$ of degree $s$. A coprime reduction of $R$ and $R'$ modulo the prime $1000000007$ proves that $R$ is squarefree over $\mathbb Q$. An unlucky prime can cause rejection. The verifier then checks $R(A)e_i=0$ on **every** standard basis vector. This confines all eigenvalues to the roots of $R$.

The first $s$ traces, beginning with $\operatorname{tr}(I)=n$, are compared with the power sums from the proposed factors and multiplicities. The matrix of this linear system is Vandermonde on $s$ distinct roots. Hence all multiplicities agree, including any that would have been zero for a spurious extra root. This also proves that every submitted block is real-rooted. The proof avoids expanding the full polynomial in fixed-width arithmetic.

For blocks above degree 14 the C verifier uses the successive derivatives as a Sturm chain. Real, simple roots imply strict interlacing by Rolle's theorem. At a zero of an intermediate derivative its neighbours have opposite signs. The derivative chain therefore has the required Sturm variation property. This choice keeps the two high-degree cubic counterexamples within the arithmetic range. Every checked overflow rejects the record.

## 4. Why does the tree bound survive averaging signings?

For an edge signing $s$, put $s_{ij}$ in each adjacent entry of $A_s$. Write $A=A_++A_-$ for the two unsigned edge sets. The lift adjacency

$$
\begin{pmatrix}A_+&A_-\\A_-&A_+\end{pmatrix}
$$

acts by $A$ on $(v,v)$ and by $A_s$ on $(v,-v)$. These two subspaces span over $\mathbb Q$, so the characteristic polynomial splits as $p_A p_{A_s}$.

In the Leibniz expansion of $\det(xI-A_s)$, each simple cycle of length at least three includes a sign to the first power. Independence and zero mean eliminate such terms. A transposition uses a sign twice, contributes $-1$, and consumes two vertices. Only matchings remain. Consequently

$$
2^{-m}\sum_s p_{A_s}(x)=\mu_G(x)=\sum_k(-1)^k m_k x^{n-2k}.
$$

The same parity argument makes every conditional average integral. Python computes the right side separately via
$\mu_G=x\mu_{G-v}-\sum_{w\sim v}\mu_{G-v-w}$.
C enumerates disjoint edge subsets.

### Why does a matching see the universal cover?

The rooted tree of simple paths starting at $v$ sits inside the tree of nonbacktracking walks. Vertex deletion gives

$$
\frac{\mu_G}{\mu_{G-v}}=x-\sum_{w\sim v}\frac{\mu_{G-v-w}}{\mu_{G-v}}.
$$

Schur complementation at the root of the path tree gives the identical recursion for the ratio of its characteristic polynomial to that of its root deletion. The one-vertex ratios coincide, so induction gives equality of rational functions. For a connected graph $\mu_G$ divides the path-tree characteristic polynomial. To see why, each component of $G-v$ contains a neighbour of $v$. By induction its matching polynomial divides the characteristic polynomial of that neighbour's branch. Multiply over components, then clear the displayed ratio. For disconnected graphs multiply over components from the outset. Every matching root is therefore real and lies in $[-\rho,\rho]$ by compression of the tree operator. This is the path-tree route to the Heilmann–Lieb bound.

### Which signing does the average certify?

The [interlacing theorem of Marcus, Spielman and Srivastava](https://arxiv.org/abs/1304.4132) gives common interlacing of sibling conditional means and hence a child with largest root at most that of its parent. A bipartition conjugates *every* signed adjacency to its negative. In that case the upper bound gives both sides. In general it controls only one side.

Fixing a spanning forest positive by diagonal sign conjugation leaves $m-n+c$ free chords. Each representative has $2^{n-c}$ signings, since the kernel of switching consists of the constant signs on each component. We use a greedy lexicographic forest. Uniformly average the leaves for each chord prefix, and select the least expanded mask whose prefix means all obey the upper bound and whose leaf passes both bounds. This is an exhaustive finite search. The seven examples require 1,937 sibling comparisons across 1,944 leaves.

Python checks common interlacing directly. For two monic real-rooted polynomials of the same degree, their ordered root intervals between successive roots overlap index by index exactly when their root counts above every cut differ by at most one. Cancel the gcd, since it contributes equally to both counts. At a rational cut the counts with multiplicities are given by coefficient sign variations after translating the cut to zero. Descartes' bound is exact for real-rooted polynomials by applying it on both half-lines. Bisect an interval only while monotonicity of the two counts leaves the inequality undecided. Disjoint finite root sets have positive separation, so eventually a violating cut is found or every interval is certified. C reconstructs all conditional averages, bounds the selected path and verifies the cover using the edges themselves. It relies on the interlacing theorem for the family property.

The two signs of the same $K_6$ perturbation expose the asymmetry. Mask $32766$ has
$p_{A_s}=(x+1)(x-1)^3(x^2+2x-11)$. The extreme negative root is $-1-2\sqrt3\in(-5,-4)$. Negating the signing reflects this violation to the upper side. The negative root is genuinely nontrivial, even if one were to exempt $\pm d$ in the signed test.

## What the gap measures

Let $M$ have rows $e_i+e_j$ indexed by edges. The form

$$
\|Mx\|^2=\sum_{ij\in E}(x_i+x_j)^2=x^\top Qx,\qquad Q=dI+A
$$

vanishes precisely when the endpoint values alternate along every edge. On each spanning tree every variable is determined by its root, using pivots of magnitude one. An odd cycle forces the root to equal its negative, giving a pivot of magnitude two over $\mathbb Q$. A bipartite component retains one alternating vector. This is integer elimination of the incidence equations and proves $\operatorname{rank}M=n-b$. A single bipartite component suffices for a zero mode. The union $K_4\sqcup K_{3,3}$ shows why global nonbipartiteness alone is insufficient.

When $b=0$, only $+d$ has been removed. Suppose the lower adjacency tail is empty, as it is for a Ramanujan graph. Translating the full spectrum now gives the signless bound. For $d\geq3$,

$$
\lambda_{\min}(Q)\geq d-2\sqrt r=(\sqrt r-1)^2
=\frac{(d-2)^2}{d+2\sqrt r}>\frac{(d-2)^2}{2d}>0.
$$

Under these hypotheses an independent rational Sturm cut at $(d-2)^2/(2d)-d$ checks strict positivity on the full adjacency polynomial. The C verifier checks strict alternation of derivative signs there, equivalent for these real-rooted factors to having every root above the cut. A graph can fail the upper bound and retain the signless gap, as [Upper12](certs/Upper12.rc) does.

**Equality is attainable.** Join each side of $K_{4,4}$ by a perfect matching to the same extra $K_4$. The weights $1,-1,0$ on the three groups give an adjacency eigenvector of eigenvalue $-4$. The quotient on the three groups has eigenvalues $5,2,-4$. On the coordinate-sum-zero subspaces the two off-diagonal matchings act by identity, the complete bipartite block vanishes and the clique block acts by $-I$. This gives $0,1,-2$ each three times. Thus [Shear12](certs/Shear12.rc) is nonbipartite Ramanujan and its least signless eigenvalue is one.

### Three exact transfers

1. **Dirichlet energy.** On the bipartite double cover in which every edge crosses sheets, give the two lifts of vertex $i$ potentials $x_i,-x_i$. The oriented energy $\sum_{uv}(p_u-p_v)^2$ is exactly $2x^\top Qx$. Squared norm also doubles, so the Rayleigh quotient is preserved on this antisymmetric subspace. On a bipartite base the alternating diagonal sign matrix already conjugates $dI-A$ to $Q$. The oriented energy is the unit-conductance case of the [network form](https://github.com/Foundation-0/math0/pull/87).

2. **Crystal relaxation.** For $K_n$, $M^\top M=(n-2)I+\mathbf1\mathbf1^\top$. Every trace-free direction has eigenvalue $q=n-2$. For positive stiffnesses the scalar elimination
   $F(q)=\tfrac12\min_y[k_1q y^2+2k_2(1-y)^2]=qk_1k_2/(qk_1+2k_2)$
   is increasing in $q$. The [bridged cross-polytope calculation](https://github.com/Foundation-0/incentre-lattices/pull/118) uses $C'=2^{1-n}F(n-2)$ for tetragonal shear. The coordinate-plane modulus is a separate observable. A general graph supplies a lower bound for the unsigned energy and for this particular monotone relaxation. Identifying it with a material modulus requires a mechanical model and its normalisation.

3. **Strongly regular spectra.** Parameters $(n,d,a,b')$ give $A^2=(d-b')I+(a-b')A+b'J$ by counting two-step walks, with $J$ the all-ones matrix here. On $\mathbf1^\perp$ the quadratic determines the two possible eigenvalues, and trace zero fixes multiplicities. The [99-vertex problem](https://github.com/1337isnot1337/conway-99) would give $14^1,3^{54},(-4)^{44}$ for $(99,14,1,2)$ and $\lambda_{\min}(Q)=10$. This is a conditional calculation. No graph of those parameters is constructed or assumed to exist. [Tests](tests/test_bridges.py) compare this same map with actual characteristic polynomials on four known examples.

The recurrence explains the shared constant precisely. The universal cover supplies the homogeneous tail, the Ihara quadratic is its characteristic equation, and the matching polynomial enters through a subtree compression. The signless gap then follows by translating the lower edge of the spectrum by $d$. None of these steps requires a numerical estimate of an eigenvalue.

## Construction notes and independent checks

[The generators](ramcert/graphs.py) produce edges first. No stored spectral data enter the constructions.

- Petersen is the disjointness graph on the pairs of a five-set. [Heawood](https://aeb.win.tue.nl/graphs/Heawood.html) uses point-line incidence in the Fano plane. [Coxeter](https://aeb.win.tue.nl/graphs/Coxeter.html) uses disjoint noncollinear triples in that plane. The tests recover both distance intersection arrays from every possible root.
- [Hoffman–Singleton](https://aeb.win.tue.nl/drg/graphs/Hoffman-Singleton.html) joins five pentagons to five pentagrams by affine incidence over the field of five elements. For [Higman–Sims](https://aeb.win.tue.nl/graphs/Higman-Sims.html), take one extra vertex, 22 points and 77 blocks. Join the extra vertex to all points, join points to their incident blocks, and join disjoint blocks. The blocks are punctured octads of the extended binary Golay code containing two fixed positions. The cyclic generator before extending by parity is $x^{11}+x^9+x^7+x^6+x^5+x+1$. The tests check that each triple of points lies in exactly one block and that every pair of vertices has the required common-neighbour count.
- In a Paley graph over a prime field $q\equiv1\pmod4$, vertices are adjacent when their difference is a nonzero square. The two nontrivial adjacency roots satisfy $x^2+x-(q-1)/4=0$, each of multiplicity $(q-1)/2$.
- For the [LPS construction](https://www.ma.huji.ac.il/~alexlub/PAPERS/Ramanujan%20complexes%20and%20high%20dimensional%20expanders.pdf#page=10), take all integral quaternions of norm $p$ with positive odd real part and even imaginary coordinates. Use $i=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$ and $j=\left(\begin{smallmatrix}a&b\\b&-a\end{smallmatrix}\right)$ with $a^2+b^2=-1\bmod q$. Then $i^2=j^2=-I$ and $ij=-ji$. Project the matrices modulo scalars. Inversion pairs generators by quaternion conjugation. The determinant square class is that of $p$. The code checks $p+1$ distinct nonidentity generators and traverses the subgroup by right multiplication until it verifies the full expected order of $\mathrm{PGL}_2$ or $\mathrm{PSL}_2$. For $q=5$ the tests also compare with the conventional embedding using $\sqrt{-1}=2$. For $q=3,7$ we use the odd-field splitting and verify the finite spectra directly.

The following factorizations omit all component-trivial roots. They allow a quick check of the finite Cayley examples independently of asymptotic family results.

| $(p,q)$ | Order | Group | Nontrivial polynomial |
|---|---:|---|---|
| $(5,3)$ | 24 | $\mathrm{PGL}_2(3)$ | $x^4(x^2-4)^9$ |
| $(13,5)$ | 120 | $\mathrm{PGL}_2(5)$ | $(x^2-4)^{25}(x^2-16)^{34}$ |
| $(17,5)$ | 120 | $\mathrm{PGL}_2(5)$ | $x^{36}(x^2-9)^4(x^2-36)^{10}(x^2-25)^{12}(x^2-4)^{15}$ |
| $(29,7)$ | 168 | $\mathrm{PSL}_2(7)$ | $(x-8)^{12}(x-6)^{21}(x+6)^{65}(x-2)^{69}$ |

## Boundary arithmetic

Write the cubic bipartite residual polynomial as $f(x)=q(x^2)$. For the two outside examples Sturm counting gives exactly one distinct eigenvalue in each open tail. The sign of $q(8+t)$ changes from negative to positive across each rational bracket in the [table](README.md#three-tests-of-the-boundary). Evaluating at $t=a/b$ needs only the sign of the integer $b^{\deg q}q(8+a/b)$. Both squared excesses are less than $3/10^6$. Dividing by $|\lambda|+\sqrt8>5$ shows why an absolute tolerance of $10^{-6}$ on the eigenvalue accepts both.

For the endpoint example $x^2-8$ divides $f$ exactly. Put $M=6369051672525773$. Adjacent binary64 values near $\sqrt8$ are spaced by $2^{-51}$. The inequalities

$$
(2M-1)^2<8\cdot 2^{104}<(2M+1)^2,
\qquad
2^{52}<M^2-8\cdot2^{102}<3\cdot2^{52}
$$

show first that $M/2^{51}$ is nearest, then that its square rounds to $8+2^{-49}$, using the spacing $2^{-49}$ immediately above eight. This is a counterexample to a particular squared comparison even with a correctly rounded input. No assumption about a particular eigensolver is needed.
