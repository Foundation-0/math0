# Rank-three frames, weighted joins and the cubic moment diagram

**For every integer $\omega\ge3$ there is a nonnegative edge-weighted graph of clique number $\omega$ whose three largest positive eigenvalues carry more than $1-1/\omega$ of its squared Frobenius norm.** Its rank-three Gram certificate has strictly positive entries. A regular heptagon on a cone suffices. Its moment is exactly on the upper cubic at $(E,F)=(5/16,1/32)$ for every $\omega$. A second construction with integer coordinates keeps the moment of the positive nine-vertex example fixed in the strict interior.

The common object is a weighted list of rank-one projectors, with its pairwise inner products retained. **Even the full second moment loses information needed for the support optimum.** Two strictly acute seven-point frames with identical masses and identical second moment give opposite answers to the support test. The distinction can be measured exactly in a rank-five semidefinite relaxation.

## 1. Which matrix measures what?

Write $X$ for the matrix with three columns and rows $x_i^T$. Put
$$
 G=XX^T,\quad T=X^TX,\quad s=\operatorname{tr}T,\quad
 p_i=\|x_i\|^2/s,\quad u_i=x_i/\|x_i\|.
$$
Discard zero rows. For a simple graph with adjacency mask $B$, use ordered pairs throughout and set
$$
 A_{ij}=B_{ij}\max(G_{ij},0),\quad
 D=\|G\|_F^2=\operatorname{tr}T^2,\quad
 N=\|A\|_F^2=\langle A,G\rangle=\operatorname{tr}(X^TAX).
$$
Here are the three projections in the [exact moment table](braid_a_moments.tsv).

| Matrix | Trace-one representative | Information before normalization |
|---|---|---|
| $S$ | $T/s=\sum_i p_i u_i u_i^T$ | $s$ is the total squared row length |
| $M$ | $T^2/D$ | $D$ is the total ordered squared Gram mass |
| $S_A$ | $X^TAX/N$ | $N$ is the retained mass |

$M$ has the nonzero spectrum of $G^2/D$. The compression $S_A$ is positive definite on all supplied inputs, as checked by principal minors. This property does not hold for arbitrary masks and frames. For example, take an invertible three-row frame with all entries positive and a mask with a single edge. Congruence preserves the negative eigenvalue.

The **certificate** $C=N/D$ is a ratio of the discarded traces. Equivalently $C=\operatorname{tr}(X^TAX/D)$ and $D=s^2(1-2E(S))$. The spectral quantity is
$$
 R(A)=\frac{\sum_{j=1}^3\max(\lambda_j(A),0)^2}{\|A\|_F^2},
 \qquad \lambda_1\ge\lambda_2\ge\cdots.
$$
Indeed $R$ is the maximum of $\operatorname{tr}(Q^TA_+^2 Q)/\|A\|_F^2$ over orthonormal three-frames $Q$, with $A_+$ the **spectral** positive part. Ordinary $A^2$ also counts negative modes. If $Q$ spans the range of $G$, positivity gives
$$
 N\le\langle A_+,G\rangle
 \le\|A_+Q\|_F\,\|GQ\|_F\le\sqrt{R(A)ND}.
$$
Thus $R\ge C$. The [spectral table](braid_a_spectra.tsv) proves strict inequality in all 13 supplied cases. Normalizing the three small matrices discards the direct trace test. For example, take four identical copies of the heptagon frame. Split the four copies into either two equal groups or four singleton groups and keep precisely the cross-group edges. In both cases $X$ is unchanged and $X^TAX$ is a positive multiple of $T^2$. Thus all three normalized operators agree. Both $R$ and $C$ equal $1-1/g$ for $g$ groups, since the weighted graph is the tensor product of a complete graph with the within-group Gram matrix.

Rank three refers to $G$ and the three eigenvalues in the test. The heptagon family in Section 3 has exactly three positive adjacency eigenvalues. If one required the adjacency matrix itself to have rank three, a violation for $\omega\ge3$ would be impossible. Trace zero and the Perron bound force one positive eigenvalue and two negative ones. Their squared sum is at least half the positive square.

## 2. An additive construction

Suppose a block of clique number $k$ has entrywise positive Gram matrix, total mass $D$ and omitted mass $L=D-N$. The strict certificate criterion is $kL<D$. Form the complete join of the following blocks, keeping each block's internal edges.

* Take $m\ge1$ copies of the block.
* Take $b\ge0$ independent sets, each carrying the same list of rows divided by $\sqrt{k}$.

Put Gram weights on all retained edges. Every cross entry is positive, so the clique number is exactly $w=mk+b$. The frame operator is $(m+b/k)T$. The full mass grows as its square, and all missing mass is internal. Hence
$$
 D'=\frac{w^2}{k^2}D,\qquad L'=mL+\frac b{k^2}D,\qquad
 \boxed{C'-(1-1/w)=\frac{mk(D-kL)}{w^2D}.}
$$
This proves propagation to **every** $w\ge k$, using $m=\lfloor w/k\rfloor$ and $b=w-km$. The moment $S$ stays fixed. The construction also works for nonnegative Gram matrices when a maximum clique can be assembled with positive cross entries.

A more general identity explains the equal moments. For blocks of clique numbers $k_j$ with operators $T_j$ and internal losses $L_j$, assume every cross entry is nonnegative and retained. With $w=\sum_j k_j$,
$$
 \left\|\sum_j T_j\right\|_F^2-w\sum_j L_j
 =w\sum_j\left(\frac{\|T_j\|_F^2}{k_j}-L_j\right)
 -\sum_{i<j} k_i k_j
 \left\|T_i/k_i-T_j/k_j\right\|_F^2.
$$
Expansion proves the formula. Equal operators per unit of clique number remove the entire penalty. This is the role of the second moment in the construction.

**Integer version.** Use the strictly positive nine-row input. Its least Gram entry is $54$, and
$$
 (D,L,D-3L)=(21108989361466,\ 7036242657860,\ 261387886).
$$
For $w=3m+b$, $0\le b<3$, replace each vertex in each regular block by three independent identical copies, connecting copies according to the old mask. In each extra independent block use the original nine rows once. Join all blocks. Now $T'=wT$, $D'=w^2D$, $L'=9mL+bD$. The displayed excess formula still applies with $k=3$. This gives $9w$ vertices and integer weights and rows. The positive seed itself suffices at $w=3$.

## 3. One dihedral family on the upper cubic

For the rest of the construction put $w=\omega$, $m=\lfloor w/2\rfloor$, $b=w-2m$. Define
$$
 v_j=(\cos(2\pi j/7),\sin(2\pi j/7),1),\quad 0\le j<7,\qquad
 x=2\cos(2\pi/7).
$$
Use the join in Section 2 with base graph the seven-cycle in cyclic order and $k=2$. Explicitly there are $m$ cycle layers and, if $b=1$, one independent layer with rows $v_j/\sqrt2$. Include every edge between distinct layers. Every edge gets the inner product of its endpoint rows. The order is $7\lceil w/2\rceil$. Every pair has positive inner product since the heptagon has no antipodal pair. Each cycle contributes two vertices to a largest clique and the independent layer contributes $b$.

The sums of the seventh roots of unity and their squares both vanish. This gives
$$
 T_0=\operatorname{diag}(7/2,7/2,7),\quad D_0=147/2,\quad
 N_0=14(1+x/2)^2,\quad \rho=N_0/D_0=(2+x)^2/21 .
$$
The same root sum yields $P(x)=x^3+x^2-2x-1=0$ by pairing conjugates. Since $2\pi/7<\pi/3$, $x>1$. On $[1,\infty)$ the polynomial is strictly increasing and
$$
 P(56/45)=-1189/45^3,\qquad P(5/4)=1/64.
$$
Consequently $\rho>21316/42525=1/2+107/85050$. With $\delta=\rho-1/2$ this proves
$$
 \boxed{R(A)\ \ge\ C=1-\frac1w+\frac{4m\delta}{w^2}>1-\frac1w.}
$$
The proof includes $w=2$ when testing three positive eigenvalues. All weights are edge weights. The result makes no claim about the unweighted problem at $w\ge3$.

Every width has
$$
 S=\operatorname{diag}(1/4,1/4,1/2),\qquad
 E=5/16,\quad F=1/32,\quad r=1/4,\quad H=\det(3S-I)=1/32=2r^3.
$$
Also $M=\operatorname{diag}(1/6,1/6,2/3)$. Both are prolate. For $S_A$, the unnormalized operator has axial and transverse entries $m h_j[(m-1+b)h_j+d_j]$ at $j=0,1$ respectively, using the modes below. The axial entry is strictly larger, so $S_A$ is prolate too. A strictly narrower cone works as well. Replace height $1$ by $\sqrt{t}$ for $t=101/100$. The new one-cycle certificate is $2(t+x/2)^2/[7(t^2+1/2)]>4315922/8618967>1/2$. The spectrum of $S$ becomes $(1/2,1/2,t)/(1+t)$, still prolate.

### Exact spectrum and excess

For the one-layer Gram matrix and weighted cycle the real Fourier modes have eigenvalues
$$
 h=(7,7/2,0,0),\qquad d_j=(2+x)\cos(2\pi j/7),\qquad
 \nu=(1,2,2,2)
$$
at frequencies $j=0,1,2,3$, with multiplicities $\nu_j$. In each frequency the contrasts between the $m$ cycles have eigenvalue $d_j-h_j$ with multiplicity $m-1$. The normalized sum of cycles has diagonal entry $u_j=(m-1)h_j+d_j$. When present, the independent layer adds diagonal zero and coupling $\sqrt{m/2}\,h_j$. Thus frequencies 2 and 3 have no positive modes. In frequencies 0 and 1 one has $0<d_j<h_j$, so each contributes exactly one positive root per real mode. With $t=m+b/2=w/2$,
$$
 \lambda_j^*=\frac{u_j+\sqrt{u_j^2+2bm h_j^2}}2,\qquad
 R=\frac{(\lambda_0^*)^2+2(\lambda_1^*)^2}
 {D_0[t^2-(1-\rho)t-b\delta/2]}.
$$
The denominator follows from the missing mass formula. In particular the actual spectral excess satisfies
$$
 \boxed{R-(1-1/w)=\frac{2\rho-1}{w}
   +\frac{4(q-\rho^2)-2b\delta}{w^2}+O(w^{-3}),\quad
 q=\frac{d_0^2+2d_1^2}{D_0}.}
$$
To check the second term let $\ell_j=h_j-d_j$ and $p_j=t h_j-\ell_j$. In the two contributing frequencies the quadratic $z^2-u_jz-bm h_j^2/2$ has residual $c_j=b h_j(b h_j/2-\ell_j)/2$ at $p_j$. Factoring at the positive root gives
$(\lambda_j^*)^2=p_j^2-2c_j+O(1/t)$ since $(p_j+\lambda_j^*)/(p_j+\lambda_j^*-u_j)=2+O(1/t)$.
Using $\sum_{j=0}^1\nu_j h_jd_j=D_0\rho$, the normalized numerator is
$t^2-2(1-\rho)t+1-2\rho+q-b\delta+O(1/t)$. Division gives the stated expansion. The exact leading coefficient is $2(2+x)^2/21-1$. The certificate has the same leading coefficient. The difference at second order is $4(q-\rho^2)>0$, four times the variance of $d_j/h_j$ with probabilities $\nu_j h_j^2/D_0$ for $j=0,1$.

## 4. What the original projections show

For a trace-one positive semidefinite matrix $Y$ use
$$
 E=\tfrac12(1-\operatorname{tr}Y^2),\qquad F=\det Y,\qquad
 r^2=1-3E,\qquad H=27F-9E+2.
$$
The characteristic polynomial is $z^3-z^2+Ez-F$. Its discriminant is
$$
 \Delta=E^2-4E^3-4F+18EF-27F^2=(4r^6-H^2)/27 .
$$
Real nonnegative roots are equivalent to $0\le E\le1/3$, $F\ge0$, $|H|\le 2r^3$. Indeed the discriminant gives real roots, and the polynomial is strictly negative on the negative axis. Equality in the last inequality gives eigenvalues $((1-\sigma r)/3,(1-\sigma r)/3,(1+2\sigma r)/3)$ for $\sigma=\pm1$. The negative branch becomes infeasible for $r>1/2$. The double eigenvalue describes the aggregate moment. Section 5 gives an example with directions at distinct latitudes.

![The moments of the supplied frames and distances from the upper cubic](braid_a_moments.svg)

All 39 projections have $F>0$, $\Delta>0$ and $H\ne0$. For $S$ the two signed nine-row examples have $H<0$. The other eleven have $H>0$. For $M$ and $S_A$ all signs are positive. Only the nine-row positive input is doubly nonnegative (DNN, meaning PSD and entrywise nonnegative) among the thirteen Gram matrices. The other twelve have a negative entry before masking.

| Input | Exact $E(S)$ | Exact $F(S)$ |
|---|---|---|
| Positive nine-row frame | $9548263505029/40205516371524$ | $44779306286529041/7081511514146241438$ |
| Sharp fourteen-row frame | $24279469767193/75664719911209$ | $21997099943475257759/658173122389487313323$ |
| Regular heptagon | $5/16$ | $1/32$ |

The nearest upper-arc projection of all 39 is the sharp fourteen-row $S$. Its Euclidean distance lies strictly between $934/10^{12}$ and $935/10^{12}$. The repeated directions are exact. In zero-based row order the two lists
$$
 (0,1,8,12,6,7,9),\qquad(13,4,10,2,11,5,3)
$$
agree coordinate by coordinate. After positive clipping each list induces a seven-cycle. Cross edges occur at cyclic distances 0, 1 and 2. This explains the choice of orbit. The family in Section 3 restores the cross entries at distance 3 with positive weights.

There is no convergence claim to extract from a finite list. At every fixed width, strict positivity and a strict violation survive small perturbations of the heptagon frame. Rational perturbations with simple moment spectrum are dense there, since the discriminant is a nonzero polynomial after clearing the trace. Clearing coordinate denominators gives integer interior witnesses approaching the upper arc. Section 2 also gives an infinite sequence staying at one interior point. A strictly positive Gram matrix has a simple largest eigenvalue by Perron theory, so its moment cannot lie on the oblate double-top arc.

### Reading the exact tables

The [39-row table](braid_a_moments.tsv) stores reduced rationals for $E,F,r^2,H,\Delta$ and `rad` $=4r^6$. At fixed $E$ the two gaps in $27F$ units are exactly $\sqrt{\mathrm{rad}}-H$ and $\sqrt{\mathrm{rad}}+H$. Divide by 27 for vertical distances in $F$. The feasible bottom uses the smaller of the second gap and $27F$. The squared distance to the infinite singular line is $H^2/810$. The nearest feasible point on that line has $E$ coordinate $E+H/90$ clamped to $[2/9,1/3]$. Both squared distances are tabulated.

For Euclidean distances to the two polynomial branches, parameterize by
$$
 a(z)=(1-z^2)/3,\qquad f_\sigma(z)=(1-3z^2+2\sigma z^3)/27,\qquad 0\le z\le1.
$$
The exact distance is $\sqrt{(a(z)-E)^2+(f_\sigma(z)-F)^2}$ evaluated at the unique root in $(0,1)$ of
$$
 B_\sigma(z)=3(a(z)-E)+(1-\sigma z)(f_\sigma(z)-F)=0.
$$
The derivative of squared distance is $-4zB_\sigma(z)/9$. For all tabulated points $B_\sigma(0)>0$ and $B_\sigma(1)<0$. For $\sigma=+1$, $B_\sigma'\le -2z+z^2/9<0$ for $z>0$ using $F\le1/27$. For $\sigma=-1$, $B_\sigma$ is strictly concave. This proves uniqueness and minimality. For the feasible bottom, clamp the negative-branch root to $1/2$ from above and compare the distance to the flat segment $F=0$, $0\le E\le1/4$.

Divide the `r_floor` and `d_lo`, `d_hi` columns by $2^{80}$. The first gives the left end of a root isolator of length $2^{-80}$. Each distance bracket has width at most $3\cdot 2^{-80}$ by the bound $\|(a',f_\sigma')\|<1$ and integer square root rounding. `lower` follows the entire algebraic branch on $[0,1]$, while `bottom` uses the feasible floor. The plot is illustrative. The rational tables and isolating equations determine the numbers.

The [13-row spectral table](braid_a_spectra.tsv) records actual positive eigenvalue counts and rational enclosures for $R$. For each integer symmetric $A$, the verifier computes the characteristic polynomial and checks Cayley-Hamilton. Shifting and counting sign variations counts eigenvalues strictly above a rational cut. Descartes' rule is exact here because all roots are real, as seen by applying it at both signs after removing zero roots. The top three eigenvalues are each bracketed to width $2^{-48}$ before squaring and summing.

## 5. The common object and the obstruction to compressing it

Let $P_i=u_i u_i^T$ be trace-one rank-one projectors and let $p$ be a probability vector. The map $\Phi(p)=\sum_i p_iP_i$ is linear on masses. Retain its labelled summands, or equivalently in the acute case use their Hilbert-Schmidt Gram matrix
$$
 W_{ij}=\langle p_iP_i,p_jP_j\rangle
       =p_i p_j(u_i^Tu_j)^2,\qquad W=(G\circ G)/s^2.
$$
Here $\circ$ is entrywise multiplication. This is a Gram matrix of positive semidefinite factors of size three. Its ordinary rank is at most six. For a fixed number of atoms the equations $P_i^2=P_i=P_i^T$, $\operatorname{tr}P_i=1$ and the simplex constraints are semialgebraic. To keep orientations, include the unit $u_i$ and the inequalities $u_i^Tu_j\ge0$. In this sector the entrywise nonnegative square root of $W$ recovers $G/s$ and $p_i=\sqrt{W_{ii}}$.

There are two exact operations on these data. Write $J$ for the all-ones matrix.

1. **Sum the atoms.** Put $U=\langle J,W\rangle=\operatorname{tr}S^2$. In the acute sector put $V=\sum_{i,j,k}\sqrt{W_{ij}W_{jk}W_{ki}}=\operatorname{tr}S^3$. Then $E=(1-U)/2$, $F=(1-3U+2V)/6$. For general projectors use the signed triple traces $\operatorname{tr}(P_iP_jP_k)$ with weights $p_i p_j p_k$ in $V$. Equivalently $F$ is the weighted sum of squared three-row volumes by Cauchy-Binet. The extrema of $\sum_i p_i(u_i^Tv)^2$ over unit $v$ give the largest and smallest eigenvalues. The middle one follows from trace one.
2. **Keep pair labels.** Define $\Gamma_k(W)=\max_B\langle B,W\rangle/U-(1-1/k)$ over simple masks with no $(k+1)$-clique. This is an exact support function divided by the total mass, with the threshold subtracted. For fixed rays write $K_{ij}=(u_i^Tu_j)^2$. A fixed mask satisfies the bound for every mass vector precisely when $((1-1/k)J-B)\circ K$ is copositive, meaning its quadratic form is nonnegative on the nonnegative orthant. For signed directions replace $B\circ K$ by $B_{ij}\max(u_i^Tu_j,0)^2$ entrywise in this formula.

As a concrete support optimum, for the unscaled heptagon let $w_j=(1+\cos(2\pi j/7))^2$ at distances $j=1,2,3$. The maximum ordered retained mass over triangle-free masks is exactly $14w_1+6w_3$. Indeed omitting $a$ cycle edges allows at most $2a$ distance-two edges, since each such edge needs a missing edge on its length-two path. Even all seven long edges cannot compensate for one deletion, since $w_1>2w_2+7w_3$ by the root bracket. With the full cycle, two incident long edges make a triangle with a cycle edge. A long matching of size three works, for example $(0,3),(1,4),(2,5)$. We used just the cycle to keep the Fourier formula simple.

### The polar cone and a sharp threshold

A symmetric matrix is completely positive (CP) if it has a Gram factorization with nonnegative coordinates, allowing extra columns. If $G$ is CP then $G\circ G$ is CP by taking tensor products of the rows. For any nonnegative vector $a$ and allowable mask, $a^TBa\le(1-1/k)(\sum_i a_i)^2$. To see this, move the combined mass of any two nonadjacent occupied vertices to the one with larger neighbor sum. The objective cannot decrease. On the final clique the inequality is Cauchy-Schwarz. Summing over nonnegative factors proves $\Gamma_k\le0$ for CP $W$. Thus every acute violation here certifies both $G$ and $G\circ G$ outside CP. The converse need not be assumed.

If the rows span three-space and generate a cone $C$, then
$$
 G\text{ is CP}\quad\Longleftrightarrow\quad
 I_3=\sum_a y_a y_a^T,\qquad y_a\in C^*=\{y:Xy\ge0\}.
$$
Indeed a nonnegative factor $Y$ with $YY^T=XX^T$ has the same column space as $X$. Thus $Y=XR$, and a left inverse gives $RR^T=I$. Its columns are the required $y_a$. The reverse implication follows by multiplication. This criterion explains why merely counting extreme rays or failing to rotate into one orthant is insufficient.

For the heptagon of height $\sqrt t$, $t>0$, put $c=\cos(\pi/7)$. **DNN holds exactly at $t\ge c$, and CP exactly at $t\ge2c^2$.** The first condition uses the most negative planar inner product, $-c$. For the second, each dual vector $(v,z)$ satisfies $\sqrt t\,z\ge c\|v\|$ since some vertex lies within angle $\pi/7$ of $-v$. An identity decomposition requires $\sum z^2=1$ and $\sum\|v\|^2=2$. This forces $t\ge2c^2$. Conversely the seven vectors $(\sqrt{2/7}\cos(2\pi j/7),\sqrt{2/7}\sin(2\pi j/7),1/\sqrt7)$ lie in the dual at this threshold and sum in outer products to $I_3$. The whole DNN interval lies on the upper moment arc with $H>0$, including the CP transition.

In two dimensions nonzero pairwise non-obtuse rays fit in a closed quadrant, giving CP directly. This argument covers the non-obtuse sector. Signed planar certificates require a separate argument.

### Equal moments, unequal support optima

Orient the heptagon axis along $e=(1,1,1)/\sqrt3$, normalize all seven rows to unit length and give them equal mass. For a second list take $e$ once and take each $v_i$ twice, with
$$
 z_i=\sqrt{3/2}\,(e_i-e/\sqrt3),\qquad
 v_i=\sqrt{5/12}\,e+\sqrt{7/12}\,z_i,\qquad i=1,2,3,
$$
where $e_i$ are the coordinate unit vectors. Each coordinate of $v_i$ is positive since the smallest equals $\sqrt{5/36}-\sqrt{7/72}$. The $z_i$ sum to zero and their outer products sum to $3(I-ee^T)/2$. Both lists have
$$
 S=\tfrac12 ee^T+\tfrac14(I-ee^T).
$$
The second Gram matrix is CP. The first has $\Gamma_2>0$. Applying the same layer pattern to both gives the same masses, the same $S$ and opposite verdicts on $\Gamma_w>0$ for every $w\ge3$. The CP conclusion bounds the certificate for this fixed frame. It does not bound the actual spectrum of every possible weighting on the same masks. The CP example even has a nonsimplicial variant by slightly rotating one triple about $e$ while keeping all coordinates positive. The six rays on the circle are then extreme.

Thus **no invariant of the value of $\Phi$ alone** can decide the support gap. There is a common matrix of pair data and a shared contraction $U$. The additional extremum over masks depends on information lost by summation.

### What transfers to equilibria

For the supplied Coulomb normalization the Hessian is a positive multiple of $3S-I$. The trace is zero. Its negative index is two if $H>0$, one if $H<0$. It is singular exactly on $F=(9E-2)/27$ for $2/9\le E\le1/3$, with spectrum of $S$ equal to $(1/3,1/3+a,1/3-a)$, $0\le a\le1/3$. This line meets the discriminant at the isotropic endpoint alone. Degeneracy is a local test. Higher derivatives and the balance map are needed for bifurcations and global counts.

Strictly acute oriented directions cannot sum to zero with positive coefficients. A balanced realization of the same moment can always be made by splitting each mass equally over antipodal directions at unit radius. This preserves the projectors and changes sign-sensitive mask data. In the planar case $F=0$ and $H=2-9E$. The three-cusp statement concerns the image of the boundary of a convex physical disk under a specific charge map. Neither that count nor the supplied spatial counts follow from CP duality.

## 6. A falsifiable semidefinite test

For the seven-cycle adjacency $B$, maximize $\langle B,Z\rangle$ subject to $\langle J,Z\rangle=1$. There are sharp benchmarks even if ordinary rank is capped at five.

| Constraint | Optimum or attainable value |
|---|---|
| $Z$ completely positive | Exactly $1/2$ |
| $Z=W/U$ from the heptagon projectors | $\rho=(2+x)^2/21>1/2$ |
| $Z\succeq0$ and entrywise nonnegative | Exactly $1/(1+c)$ |

The CP maximum follows from the mass argument, with equality on one edge. The middle matrix has rank five because the circulant $G\circ G$ has Fourier eigenvalues $(21/2,7,7/4,0)$ with multiplicities $(1,2,2,2)$.

For the last bound average over cyclic shifts, preserving feasibility without imposing a rank cap on the average. Write the first row of the result as $(a,b,d,f,f,d,b)$. The frequency-three eigenvalue is $a-2cb+2d\cos(12\pi/7)+2f\cos(18\pi/7)\ge0$. Hence $a+2d+2f\ge2cb$, so $2b/(a+2b+2d+2f)\le1/(1+c)$. Normalizing $2c I+B$ attains equality. Its only zero modes are the two at frequency three. Therefore the upper bound remains sharp at rank five. A relaxation claiming a CP upper bound of $1/2$ from these DNN and rank constraints fails on this explicit instance.

## 7. Reproduction and proof scope

The Python verifier reads the literal witness dictionary in `../verify_weighted_spectral_exact.py` without executing the source. It needs only the standard library. It recomputes and compares both tables byte for byte. Passing `--emit` regenerates them. All proof checks use integers or rational numbers, including arithmetic modulo $x^3+x^2-2x-1$. Eight corruptions test the rejection paths.

```sh
python3 -I -B verify_braid_a_exact.py
python3 -I -O -B verify_braid_a_exact.py
python3 -I -B -W error verify_braid_a_exact.py
lean BraidAUniversalRank3.lean
```

The pure Init file proves the arbitrary-width cleared join inequality and margin, the rational heptagon endpoint computations and upper-arc point, coverage of all widths at least two, and the positive integer seed checks and specialization. It uses kernel reduction and direct natural-number proofs. The graph construction, real-root identification, Fourier analysis, spectral comparison and cone arguments are mathematical proofs here. The finite Python runs serve as independent checks of the formulas and data.
