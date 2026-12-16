# Three wells on an integer pentagon

Five unit charges at $(3,0),(2,\pm4),(-2,\pm2)$ have **at least three strict local minima** for the planar Coulomb potential. At a tenth of that exponent we can use $(22,0),(9,\pm22),(-14,\pm13)$. Each fixed example below loses all its minima before the exponent reaches zero.

I wanted to understand what had to move as the exponent went to zero. It turns out we can leave every charge equal to one. Moving the five vertices lets us prescribe a quartic. Compose it with conjugation and three attracting fixed points give the three wells.

The [simplex calculation](#when-a-simplex-loses-its-minimum) asks what happens when symmetry prevents that motion. The [carry calculation](#where-the-carry-sum-vanishes) and [trifference bound](#distance-rows-for-all-convex-costs) are independent results.

## Integer examples

Write $U_\alpha(z)=\sum q_i|z-a_i|^{-\alpha}$ with $\alpha>0$. These are **distance** exponents. In the plane 2 means inverse square. The harmonic potential off the sites is the logarithmic limit.

Each row gives the tip $(a,0)$ and the pairs $(b,\pm c),(d,\pm e)$. Weights are per vertex in that order. Read the centre column as $(t,0),(x,\pm y)$. Each of the three squares of coordinate radius $10^{-6}$ contains one strict minimum **throughout** $[\alpha-2^{-41},\alpha+2^{-41}]$.

| $\alpha$ | $(a,b,c,d,e)$ | Weights | $(t,x,y)$ |
|---|---|---|---|
| 1 | 213,169,145,0,111 | 3,1,4 | 93.511641827, 127.907865993, 94.016006455 |
| 2 | 124,117,64,0,63 | 2,1,6 | 64.473105092, 74.022495069, 36.215825935 |
| 1/10 | 22,9,22,−14,13 | 1,1,1 | 1.089877513, 3.726876017, 6.511470619 |
| 1/4 | 25,12,28,−15,16 | 1,1,1 | −0.198279262, 5.045744669, 10.164159231 |
| 1/2 | 10,6,13,−6,7 | 1,1,1 | −0.167806205, 2.306944308, 6.407206987 |
| 1 | 3,2,4,−2,2 | 1,1,1 | 0.177977616, 0.600346685, 1.716819100 |
| 2 | 5,4,8,−3,4 | 1,1,1 | 0.055677455, 1.782294644, 3.636967892 |
| 4 | 22,21,38,−11,19 | 1,1,1 | −0.072912307, 10.934490419, 18.709573231 |
| 10 | 22,21,38,−11,19 | 1,1,1 | 0.035549381, 10.834504868, 18.665180008 |

For $v_i=a_i-z$, $R_i=|v_i|^2$, $s=\alpha+2$ and $w_i=q_i R_i^{-s/2}$ the normalised gradient and Hessian are

$$
G=\sum_i w_i v_i,\qquad J=\sum_i w_i(sv_iv_i^T/R_i-I).
$$

The verifier bounds the trace, diagonal difference and mixed entry separately. It checks positive diagonal entries and determinant, every directed edge against all other vertices and the whole squares, and separation. For a square $X$ centred at $m$ it inverts an integer-rounded approximation to $J(m)$, giving $C$. In each coordinate

$$
|CG(m)|_i+10^{-6}\sum_j\sup|(I-CJ(X))_{ij}|<10^{-8}.
$$

Thus $z-CG(z)$ maps $X$ strictly inside itself and contracts there. Positive curvature makes the fixed point a strict minimum. The certificate rounds the image radius **as a fraction of the box radius** up in units of $10^{-12}$ and the determinant down in units of $10^{-48}$.

Integer powers bracket each rational power on a grid of step $2^{-192}$. For the exponent intervals we also check $1<R_i<2^{20}$. Bernoulli's inequality gives $(1+2^{-37})^{2^{41}}\ge2^{16}$ by grouping into sixteen blocks. Hence multiplying the weight interval by $[1-2^{-37},1+2^{-37}]$ covers the entire drift. The last two rows certify the same pentagon at two separated intervals. Continuation between them remains untested.

## How to keep the charges equal

The [five-site construction in #137](https://github.com/Foundation-0/math0/blob/e0c88edb4023df6e6920021ec6abca2d0471b6dc/studies/riesz-tao-braid-transcendence/FOLDS_AND_POLYGONS.md) already gives a weighted pentagon for each $\alpha>0$. **For every sufficiently small positive exponent there is a strictly convex integer pentagon with unit charges and three nondegenerate minima.**

Put $\alpha=20\epsilon^3$ and start the reciprocal sites $u_i=1/a_i$ at the five fifth roots of unity. Prescribe the four complex moments

$$
M_k=\tfrac15\sum_i |u_i|^\alpha u_i^k,\qquad
(M_1,M_2,M_3,M_4)=(0,0,49\epsilon^2/5,-12\epsilon/5).
$$

Keep one site fixed. At zero the derivative in the other four complex variables is the Vandermonde matrix with rows multiplied by $k/5$. It is invertible as a real map too. The implicit function theorem gives a smooth nearby strictly convex configuration. Also $M_5\to1$.

Represent the gradient by $(U_x-iU_y)/(5\alpha)$. One summand before averaging is

$$
 |u_i|^\alpha u_i(1-u_i z)^{-1-\alpha/2}(1-\bar u_i\bar z)^{-\alpha/2}.
$$

At $z=\epsilon Z$ divide the average by $10\epsilon^4$. The pure powers through degree four give $-P(Z)$ in the limit, while the term linear in $\bar z$ gives $\bar Z$ because its coefficient is $(\alpha/10)\sum_i|u_i|^{\alpha+2}$. All other mixed terms have a factor $\alpha$ and degree at least two. The power series converge with their first derivatives uniformly on bounded $Z$ sets for small $\epsilon$. Thus the limiting field is

$$
\bar Z-P(Z),\qquad 50P(Z)=-5Z^4+12Z^3-49Z^2.
$$

At $0,1+2i,1-2i$ we have $P(Z)=\bar Z$. The squared derivative magnitudes are $0,17/125,17/125$. Returning to real gradient coordinates gives eigenvalues $1\pm |P'(Z)|$, both positive. All three zeros persist. At each fixed exponent in this range rational perturbations of the vertices preserve convexity and the three positive Hessians. Clearing denominators dilates space and multiplies the potential by a positive constant.

**Why the fourth degree matters.** With four distinct sites the logarithmic gradient has numerator of degree three. In the corresponding regular-square scaling the first surviving pure term is cubic. For a degree $d\ge2$ polynomial $P$, each attracting fixed point of $T(Z)=\overline{P(Z)}$ requires a distinct zero of $P'$ in its basin. Indeed, if a basin contained none, every iterate $T^{2j}$ would be an unbranched covering over a small disk in that basin around the fixed point. This follows from polynomial properness and the chain rule since every preimage of the disk belongs to the basin. The inverse branch fixing the centre would have derivative growing without bound, contradicting Cauchy's estimate because the entire basin lies in a fixed large disk. So a cubic gives at most two wells in this nondegenerate limit. The [four-site example near 11.354](../riesz-simplex-open-questions/RIESZ_BOUNDARY.md) gives an upper bound on the infimum. The unrestricted four-site question remains open here.

**What if we fix the vertices too?** As the exponent tends to zero the normalised field tends to $\sum q_i/(a_i-z)$. The verifier clears denominators and checks that every numerator in the table is squarefree modulo 101 with full degree. Every limiting zero is a saddle since the limiting Hessian has trace zero and negative determinant there. Equilibria stay in the convex hull by positive barycentric weights, and uniformly away from each pole by dominance of its own term. Compactness and continuity therefore exclude minima at sufficiently small positive exponents for every fixed row. This leaves open a fixed configuration with multiple logarithmic zeros.

## When a simplex loses its minimum

At equilibrium set $\mu_i=w_i/\sum w_j$ and $S=\sum_i\mu_i v_iv_i^T/R_i$. The Hessian divided by $\alpha\sum_i w_i$ is $sS-I$. Its trace is $s-D$ in dimension $D$. At a balanced point the least eigenvalue sets the threshold $1/\lambda_{\min}(S)-2$.

For a regular triangular base of circumradius one and an apex above its centre at height $h$, write $H=h^2$ and $t=z/h$. The axial barycentrics are $t$ at the apex and $(1-t)/3$ on the base. Choose charges proportional to $\mu_i R_i^{s/2}$ to balance there. The two horizontal eigenvalues are $b=(1-t)/(2(1+Ht^2))$, the vertical one $1-2b$. Thus isotropy gives

$$
2Ht^2+3t=1,\qquad t=\frac2{3+\sqrt{9+8H}}.
$$

For example $H=5$ gives $t=1/5$. At $t=1/2$ with this height the positive definiteness threshold is 7. These are adjustable charges. To see why isotropy forces the axis, the matrix with columns $\sqrt{3\mu_i/R_i}\,v_i$ has orthonormal rows at isotropy. Its Gram matrix projects off the vector $(\sqrt{\mu_i R_i})_i$. Hence with $J_0=\sum\mu_i R_i$ the squared edge lengths are $R_i+R_j+2R_iR_j/(3J_0)$. Equal apex edges force equal base radii.

### Equal charges and the two branches

Take the four vertices $(x,y,hxy)$ for $x,y\in\{-1,1\}$. Half turns fix only the origin in common. There $S=\operatorname{diag}(1,1,H)/(2+H)$. In four dimensions take the five points

$$
(\cos\theta,\sin\theta,h\cos2\theta,h\sin2\theta),\qquad \theta=2\pi j/5,\quad 0\le j<5.
$$

The four nonconstant Fourier modes on five letters span the centred space, giving affine independence. The cyclic shift fixes only the origin. Orthogonality gives $S=\operatorname{diag}(1,1,H,H)/(2+2H)$. At $H=1$ all distinct pairwise dot products equal $-1/2$, giving the regular 4-simplex.

| Equal charges | $0<H\le1$ | $H\ge1$ | Corner exponent |
|---|---|---|---|
| Disphenoid | $2/H-1$ | $H$ | 1 |
| Cyclic 4-simplex | $2/H$ | $2H$ | 2 |

The entries are physical thresholds. There is a unique local minimum exactly **above** the threshold. The corner occurs where the least-curved subspace switches and every eigenvalue equals $1/D$. The trace bound becomes sharp as an infimum there.

At equality rescale the common radius to one. Along a least-curved coordinate let $u$ be the vertex projection. Its first and third moments vanish and its second moment is $1/s$. Its fourth is $1/s^2$ for the signs and $3/(2s^2)$ for a cyclic plane, since the first four nonzero harmonics average to zero. Expanding the average of $(1-2ux+x^2)^{1-s/2}$ gives zero quadratic term and respective fourth derivatives

$$
-2(s-2)(s-1)(s+4)/s,\qquad -3(s-2)^2(s+4)/(2s).
$$

Both are negative. It remains to exclude another minimum away from the centre.

### Why symmetry fixes every minimum on a simplex

For any affinely independent simplex, interior barycentrics determine $x$. Write

$$
r=1-2/s,\qquad M=(\sum_i q_i^{1-r}\mu_i^r)^{1/r},\qquad
J_0=\sum_i\mu_i|a_i|^2-|x|^2.
$$

On a straight barycentric chord of velocity $\xi$, put $w=\sum_i\xi_i v_i$. At equilibrium $q_i^{1-r}\mu_i^r$ is proportional to $\mu_i R_i$. Differentiation gives $M'/M=J_0'/J_0$ and

$$
J_0(\log(M/J_0))''=2|w|^2-(1-r)w^TS^{-1}w.
$$

Indeed $J_0'=\sum R_i\xi_i$, and $\xi_i-\mu_i J_0'/J_0=\mu_i v_i^T S^{-1}w/R_i$. Both vectors map to $w$ under the columns $v_i$ and have zero $R$-weighted sum, which gives uniqueness since the kernel is spanned by $\mu$. Squaring with weights $R_i/\mu_i$ gives the identity. At a minimum $S\succeq I/s$, so this expression is nonnegative.

At any point give $\xi_i/\mu_i$ probabilities proportional to $q_i^{1-r}\mu_i^r$. Let $m$ be the mean, $Y$ the centred variable and $V,B,C$ its second through fourth moments. On a nonconstant chord $V>0$. For an increment $u$ we have

$$
M(u)/M(0)=(1+mu)\left(\mathbb E[(1+Yu/(1+mu))^r]\right)^{1/r}.
$$

Expanding to fourth order gives

$$
\begin{aligned}
\frac{M^{(4)}}{(r-1)M}
&=12Vm^2+8(2-r)mB+(2-r)(3-r)C-3(1-r)^2V^2\\
&=12V\left(m+\frac{(2-r)B}{3V}\right)^2+(1+r)(3-2r)V^2\\
&\quad +(2-r)(3-r)\mathbb E[(Y^2-V-BY/V)^2]
+\frac{(1+r)(2-r)B^2}{3V}>0 .
\end{aligned}
$$

Hence $M^{(4)}<0$. A minimum and a distinct symmetry image would have the same $M/J_0=c$. Along their chord $M-cJ_0$ would have zero slope and nonnegative second derivative at both ends. Its second derivative is strictly concave since $J_0$ is quadratic, hence positive inside. Integrating contradicts the equal slopes. This proves the symmetry claim and completes both thresholds.

## Where the carry sum vanishes

For an odd prime $p$, $s\ge3$ and $m\ge0$, put

$$
V(N,m,s)=\sum_{j=0}^N(-4)^{N-j}\binom Nj\binom{2j}j\binom{mN+sj}{sj},\qquad
\Delta=V(p,m,s)-V(1,m,s).
$$

The [carry polynomial study](../bala-carry-harmonic-uniqueness/README.md) distinguishes a zero at one argument from a lift at every argument. Here we follow $m=p^h-1$ for $h\ge1$. At 17 the first digit vanishes for eight consecutive steps. Only one of those steps keeps gaining precision as $h$ increases.

Write $n=(p-1)/2$, $c_j=\lfloor sj/p\rfloor$, $w_j=\binom{2j}j/(j4^{j-1})$. The exact test at **every height** is

$$
\Delta/p\equiv-\sum_{1\le j\le n,\ p^h\nmid c_j} w_j\pmod p .
$$

At $m=0$ the constant term of $(z+z^{-1}-2)^N$ gives $V=(-1)^N\binom{2N}N$. For $A\ge B\ge0$, cancelling the multiples of $p$ in $\binom{pA}{pB}$ leaves $\binom AB$ times the product of $1+p(A-B)/i$ for $1\le i\le pB$ prime to $p$. Reciprocal sums vanish modulo $p$ on each block by pairing. Thus the baseline difference vanishes modulo $p^2$ and the $j=p$ term after baseline subtraction cancels its counterpart at 1.

Inside the sum $\binom pj$ supplies one $p$ and $\binom{2j}j$ supplies another above $n$. For the remaining terms $\binom pj/p\equiv(-1)^{j-1}/j$. Extracting the coefficient of $x^{sj}$ from $(1+x)^{p(m+c_j)+sj-pc_j}$ gives $\binom{m+c_j}{c_j}$ modulo $p$. Hence $\Delta/p$ has digit $\sum w_j(\binom{m+c_j}{c_j}-1)$. At the specified shift the generating series for those binomials reduces to $(1-x)^{-p^h}\equiv(1-x^{p^h})^{-1}$. This proves the test even at arbitrarily large steps. At $s=p^2,h=1$ all carries disappear from the sum.

### A finite criterion for every prime

Suppose $p^h>\lfloor sn/p\rfloor$. Write $q=(2^{p-1}-1)/p$. Then the digit is

$$
\sum_{j=1}^{\lfloor(p-1)/s\rfloor}w_j-8q\pmod p.
$$

Indeed $w_j\equiv4(-1)^j\binom nj/j$. Integrate $((1-x)^n-1)/x$ from 0 to 1 to obtain $-\sum_{j=1}^n 1/j$ before multiplying by 4. Expanding $2^p-2$ modulo $p^2$ gives $2q\equiv\sum_{j=1}^{p-1}(-1)^{j-1}/j\equiv-\sum_{j=1}^n1/j$.

A prime obstructs **every** eligible step precisely when no attainable prefix equals $8q$ modulo $p$. For $k>0$ the steps with prefix length $k$ are the integers in $((p-1)/(k+1),(p-1)/k]$ intersected with $[3,\infty)$. The empty prefix covers $s\ge p$.

| $p$ | $8q\bmod p$ | Exceptional steps | Exact $v_p(\Delta)$ there |
|---|---|---|---|
| 3, 5, 11, 13, 19, 23 | 2, 4, 7, 11, 5, 21 respectively | none | — |
| 7 | 2 | 4, 5, 6 | 3, 2, 2 |
| 17 | 2 | 9 through 16 | $\min(h+1,4)$ at 10, otherwise 2 |

All other eligible cases in the table have order one. Both exceptional primes hit the first prefix $w_1=2$. At seven the two remaining weights are 6 and 1 modulo 7. Step 4 makes both carries one, giving the known uniform cancellation. Steps 5 and 6 give carries 1 and 2, so evaluating at $m=1$ breaks the cancellation.

### Why step 10 behaves differently

Expand the **original** difference as $\Delta(X-1)=\sum d_i X^i$, suppressing $p,s$. The verifier multiplies $\prod_{t=1}^{sj}(NX+t-N)/(sj)!$ as a rational polynomial and computes the lower Newton polygon. On these exceptional rows $p<2s<2p$, so only terms 0 and 1 survive at $X=0$ for $N=p$. In particular

$$
d_0=(-4)^p+2p(-4)^{p-1}(-1)^s\binom{p-1}s+4.
$$

Write $a=v_p(d_0), b=v_p(d_1)$. The first edge joins $(0,a)$ to $(1,b)$ and every subsequent coefficient has valuation at least $b$. At $(p,s)=(17,10)$ we get $(a,b)=(4,1)$, at $(7,4)$ we get $(3,2)$ and elsewhere in the exceptional rows $(2,1)$. Substitution of $X=p^h$ leaves only a possible tie at $h=a-b$. The leading units have nonzero sum in every row, including $9+5$ modulo 17 at step 10. Hence the exact order is $\min(a,b+h)$. The certificate records both units and every vertex of each polygon.

For the separate choice $m=1$ the first digit weights each carry by its magnitude. Direct integer summation gives $\Delta/557^2\equiv239\pmod{557}$ at $(s,p)=(7,557)$ and $\Delta/1031^2\equiv238\pmod{1031}$ at $(6,1031)$. Each order is exactly two. These are local first differences.

## Distance rows for all convex costs

The [addendum to #139](https://github.com/Foundation-0/math0/blob/91e66aebea6777118f3eb7cd59bfc5ba104e4258/studies/cerny-connected-swap-and-trifference-lp/DEPTH_TWO.md) proves the sharp scalar recurrence by puncturing. It also gets a stronger fourth moment at $t=1/2$ by keeping the sizes of the projection components. I wanted to see how much of the recurrence the box inequality alone remembers. It determines a simultaneous extremiser for **every increasing convex cost** on the individual survival probabilities.

A ternary code of size $M\ge3$ is trifferent if every triple of distinct words shows all three letters somewhere. Fix $x$, arrange the $m=M-1$ remaining distances $d_i$ in increasing order and write $b_i=2^{-d_i}$. The sharp bounds on the ordered partial sums are

$$
\sum_{i=1}^k b_i\le 1-2^{-k}\quad(1\le k<m),\qquad \sum_{i=1}^m b_i\le1.
$$

Independently forbid a uniformly random letter different from $x_j$ at each coordinate. At most one other word survives, giving the last inequality. Every proper prefix therefore sums to strictly less than one. Add its equal powers of two in pairs until the remaining powers are distinct. There are at most $k$ of them and the largest is at most $1/2$. This proves the prefix bound.

One code attains every bound simultaneously. Its ordered distances are $1,2,\ldots,m-2,m-1,m-1$, with the initial list empty for $m=2$. Start with the full ternary line. Prefix $x$ by 0, its copy by 1 and every other word by 2. A triple containing both copies splits at the prefix. Every other triple inherits a rainbow. Each step inserts distance one and increases the old distances by one.

Call the extremal vector of probabilities $b^*$. For any $c\ge0$ the sum of $(b_i-c)_+$ is the maximum of the prefix sums minus $kc$, including $k=0$. Thus it is bounded by its value at $b^*$. Interpolate any increasing convex function on the union of the two finite sets of entries. The interpolant is a constant plus a nonnegative linear term and a nonnegative combination of these hinges. This proves the cost comparison, also called weak majorisation.

### The scalar recurrence and its limit

Choose $0<\rho\le1/2$ and cost $b^{\log_2(1/\rho)}$. The sharp row bound over all lengths satisfies

$$
R_x=\sum_{y\ne x}\rho^{d(x,y)}\le r_M,\qquad
r_3=2\rho,\qquad r_M=\rho(1+r_{M-1}).
$$

At $\rho=1/3$ this gives $r_4=5/9$ and $r_M=1/2+1/(6\cdot3^{M-3})$. Hence $2(1+r_4)=28/9$ and the leading coefficient tends to 3. The entire recurrence follows from the dyadic values and the total mass even if the code itself is unavailable.

### Where the coefficient enters

Use the [projection argument for trifference](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d8784064866316540d42d7ca482fd7b85b/results/trifference/MOMENT.md). Embed letters as the nonzero elements of $\mathbb F_2^2$. For complex weights let $S(v)=\sum a_x\chi_v(x)$ with the product characters, $A=\sum |a_x|^2>0$ and $|v|$ the number of nonzero blocks. For fixed $1/3\le t<1$ take $\rho=(1-t)/(1+t)$. Then

$$
\frac{\sum_v t^{|v|}|S(v)|^4}{(2+2t)^n A^2}
\le \left(\sqrt{2(1+\max_x R_x)}+\left(\frac{1+3t}{2+2t}\right)^{n/2}\right)^2.
$$

Retain coordinates independently with probability $t$, writing $I$ for the retained set and $k=n-|I|$. For each projected sum $v$ join distinct $x,y$ with $x_I+y_I=v$. In a nonzero block of $v$ all incident words use just two letters. In a zero block the endpoints agree. So an edge and any third incident word must have their rainbow among the omitted coordinates.

On each omitted coordinate choose a letter avoiding the endpoints. Exactly the two endpoints among the incident vertices avoid the chosen string coordinatewise. Thus the edge columns occur in a row selection, possibly with repetitions, of the $k$-fold tensor power of the ternary inequality matrix. Over $\mathbb F_2$ its rank is at most $2^k$. Forest edges are independent by leaf elimination, and a spanning forest has at least half as many edges as incident vertices. There are at most $2^{k+1}$ such vertices.

Let $B_v$ sum $a_xa_y$ over ordered distinct pairs of projected sum $v$ and $X$ sum $|a_xa_y|$ over ordered distinct pairs with equal projection. For fixed $x$, the squared neighbour sums over $v$ total at most $\sum_u(\sum_{y_I=u}|a_y|)^2=A+X$. Cauchy over incident vertices gives $\sum_v |B_v|^2\le2^{k+1}A(A+X)$.

Parseval on the projection gives the fourth moment by multiplying the squared convolution norm by $4^{|I|}$. Averaging retains each frequency with probability $t^{|v|}$. The weight $4^{|I|}2^k$ has mean $(2+2t)^n$ and under the reweighted measure a pair collides with probability $\rho^d$. Applying $2|a_xa_y|\le |a_x|^2+|a_y|^2$ bounds the reweighted mean of $X$ by $A\max R_x$. The diagonal term $\sum a_x^2$ has magnitude at most $A$ and $\mathbb E4^{|I|}=(1+3t)^n$. The triangle inequality in the combined squared norm gives the display.

When $M\ge n\ge3$ the recurrence tends uniformly to $\rho/(1-\rho)$. When $M<n$ use $|S|^4\le M^2A^2$, giving at most $n^2((1+3t)/(2+2t))^n$. Thus the asymptotic bound is $(1+t)/t+o(1)$, uniformly in codes and weights for fixed $t$. At $t=1/2$ this is the scalar estimate $3+o(1)$. The component argument in #139 goes further to $5/2+o(1)$ and proves the sharp all-length constant $55/18$. The exponential normalisation stays the same.

## Scope and dependencies

| Result | Evidence in this PR | External dependency | Landing order / status |
|---|---|---|---|
| Three strict wells on the integer pentagons (table) | exact verifier, `CERT.json` | none | self-contained |
| Equal-charge construction for small exponent | proof in the text, finite checks for the limits | five-site construction in #137, pinned at `e0c88edb` (open PR, head since moved to `623918c`) | merge after #137 with `e0c88edb` in its history, or vendor the construction here; the pinned file is unchanged at #137's current head |
| Simplex thresholds and carry orders | exact verifier | none | self-contained |
| Distance rows for all convex costs | proof in the text plus finite checks | addendum to #139 pinned at `91e66aeb` (open PR); the stronger component bound at `t=1/2` is credited there, not claimed here | the recurrence is re-derived here; the component-strength bound follows #139's landing |

Continuation between the separated exponent intervals is untested, and the four-site infimum remains open.

## Reproduce

Run in this folder with Python 3.11 or later. Only the standard library is used.

~~~sh
python3 -I -B verify_study.py
python3 -I -O -B verify_study.py
python3 -I -B -W error verify_study.py
sha256sum -c SHA256SUMS
~~~

The [verifier](verify_study.py) regenerates [the certificate](CERT.json). It checks the interval inclusions, limiting quartic, polynomial identities, carry and valuation tables, all admissible dyadic rows of two through eight entries with distances one through eight, and extremal codes of sizes three through twenty. Clearing denominators leaves degrees at most two in the chord parameter $r$, at most two in each of $H,t$ for the pyramid, and at most four in $s$ for the null-direction tests. The grids in the verifier exceed these degrees. The limiting, symmetry and projection arguments are given above.
