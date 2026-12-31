# Sharp logarithmic decay at a triple root

We prove existence and a sharp decay rate for positive tails of a third-order recurrence. The rate describes the factor that remains after removing the geometric term $3^{-n}$. The source problem is [Hagihara, arXiv:2611.10920v2, Conjecture 3.3](https://arxiv.org/abs/2611.10920v2). Our hypotheses, notation, and tail inequalities are those of [merged #512, Theorem 1 and Section 2](https://github.com/Foundation-0/math0/blob/e5aa115811e09d27d8585e586d18ea8a10f5d8b7/studies/hagihara-conjecture-3-3-case-ii2/CONJECTURE_3_3_CASE_II2_REPORT.md); we restate them here for self-containment. The contributions beyond that merged result are the closed-octant existence argument and the explicit logarithmic rate under the stated hypotheses.

## Statement

Let $P,Q\in\mathbb R(t)$ have no poles at the nonnegative integers, and assume $Q(n)\ne0$ there. Consider the real recurrence
$$
 f_{n+3}=f_{n+2}+P(n)f_{n+1}+Q(n)f_n,\qquad n\ge0.
$$

A solution is ultimately positive if $f_n>0$ for all sufficiently large $n$. Define
$$
 B(t)=9P(t)+3,\qquad b_n=B(n-1),\qquad a_n=1-27Q(n)-b_n\quad(n\ge1).
$$

Suppose $B(n)\ge0$ eventually, $B(n)\to0$, and $a_n\ge K\max(b_n,n^{-2})$ eventually for some $K>0$.

Under these hypotheses, eventual positivity of $Q$ gives a nonzero ultimately positive solution. Eventual negativity of $Q$ precludes such solutions.

If $q_0=\lim Q(n)=1/27$, then $a_n\sim\kappa n^{-j}$ with $\kappa>0$ and $j\in\{1,2\}$. Every ultimately positive solution satisfies
$$
 \log(3^nf_n)\sim-\frac{\kappa^{1/3}}{1-j/3}\,n^{1-j/3}.
$$

## The change of coordinates

The telescoping identity and the following sign and tail arguments restate the corresponding material of [merged #512, Theorem 1 and Section 2](https://github.com/Foundation-0/math0/blob/e5aa115811e09d27d8585e586d18ea8a10f5d8b7/studies/hagihara-conjecture-3-3-case-ii2/CONJECTURE_3_3_CASE_II2_REPORT.md) (Lemma B and Steps 1 and 2). The coordinate formulation will also be used for the existence and rate arguments below.

Use the forward difference $\Delta g_n=g_{n+1}-g_n$. Setting $g_n=3^nf_n$ gives
$$
 g_{n+3}=3g_{n+2}+9P(n)g_{n+1}+27Q(n)g_n.
$$

Subtracting $3g_{n+2}-3g_{n+1}+g_n$ gives $\Delta^3g_n=B(n)g_{n+1}+(27Q(n)-1)g_n$. Equivalently this is $A(n)g_n+B(n)\Delta g_n$, with $A(n)=9P(n)+27Q(n)+2$.

For $n\ge1$, put $V_n=\Delta^2g_n-B(n-1)g_n$. Then
$$
 V_{n+1}-V_n=\Delta^3g_n-B(n)g_{n+1}+B(n-1)g_n=-a_ng_n .
$$

The shift puts the same coefficient $B(n)$ on $g_{n+1}$ in both terms that cancel.

Write $(x,y,z)=(g_n,-\Delta g_n,V_n)$ and $(X,Y,Z)=(g_{n+1},-\Delta g_{n+1},V_{n+1})$. At step $n$ abbreviate $(a_n,b_n,27Q(n))=(a,b,c)$. The definitions and telescoping identity give
$$
 (X,Y,Z)=(x-y,\ y-z-bx,\ z-ax).
$$

The coordinate change at each $n$ is bijective. It recovers the consecutive $g$-values as $x,\ x-y,\ (1+b)x-2y+z$.

Conversely the first two equations of the system give $y_n=-\Delta x_n$ and $z_n=\Delta^2x_n-b_nx_n$. Substituting into the third gives $\Delta^3x_n=B(n)x_{n+1}+(27Q(n)-1)x_n$, hence the recurrence for $f_n=3^{-n}x_n$.

A trajectory starting at $n_0\ge1$ gives the three consecutive values at $n_0$. The original recurrence solves for $f_n=(f_{n+3}-f_{n+2}-P(n)f_{n+1})/Q(n)$ at every earlier index down to $0$.

Adding the three forward equations gives $X+Y+Z=(1-a-b)x=cx$. The last two also give $Y+Z=y-(a+b)x$ and $Z=z-ax$. The inverse is therefore
$$
 x=(X+Y+Z)/c,\qquad y=Y+Z+(a+b)x,\qquad z=Z+ax .
$$

Let $\mathsf F$ be the forward matrix and $\mathsf J$ the numerator of the inverse.
$$
 \mathsf F=\begin{pmatrix}1&-1&0\\-b&1&-1\\-a&0&1\end{pmatrix},\qquad
 \mathsf J=\begin{pmatrix}1&1&1\\a+b&1&1\\a&a&a+c\end{pmatrix}.
$$

The rows of $\mathsf J\mathsf F$ are $(c,0,0)$, $(0,1-a-b,0)$, and $(a(1-b-a-c),0,c)$. Thus $\mathsf J\mathsf F=cI$ as a polynomial identity with $c=1-a-b$. Since $c\ne0$, $\mathsf J/c$ is the two-sided inverse.

## The sign of $V_n$

Choose $n_{\mathrm{tail}}\ge1$ so that $x_n>0$, $b_n\ge0$, $a_n\ge K/n^2$, and $b_n\le a_n/K$ for $n\ge n_{\mathrm{tail}}$. The equation for $z_n$ makes it strictly decreasing there. Suppose $z_s<0$ at an index $s$ in this tail.

Summing the last equation of the system gives $z_i=z_s-\sum_{k=s}^{i-1}a_k g_k$. Summing $\Delta g_{i+1}-\Delta g_i=z_i+b_i g_i$ and then $g_{i+1}-g_i=\Delta g_i$ gives, for $n\ge s+2$,
$$
 g_n=H_s(n)+\sum_{k=s}^{n-2}(n-1-k)
       \left[b_k-\frac{n-2-k}{2}a_k\right]g_k,\qquad
 H_s(n)=g_s+(n-s)\Delta g_s+\binom{n-s}{2}z_s.
$$

The double sum weights each increment of $\Delta g_i$ by $n-1-i$. Each $a_k g_k$ enters $z_i$ for $i\ge k+1$, so its weight is the negative of $\sum_{i=k+1}^{n-2}(n-1-i)=\binom{n-1-k}{2}$. Empty sums are zero.

Let $d=\lceil 2/K\rceil+2$. For $k\le n-d-1$ the kernel is nonpositive. The remaining window has at most $d$ terms, each with kernel at most $d\sup_{i\ge n-d}b_i$.

Put $\varepsilon_n=d^2\sup_{i\ge n-d}b_i\to0$. Positivity of $g_k$ gives $g_n\le H_s(n)+\varepsilon_n\max_{s\le i<n}g_i$. Since $z_s<0$, $H_s(n)\to-\infty$. Choose $n_{\mathrm{cut}}\ge s+2$ so that $H_s(n)<0$ and $\varepsilon_n\le1/2$ for $n>n_{\mathrm{cut}}$.

Let $g_{\max}=\max_{s\le i\le n_{\mathrm{cut}}}g_i$. Induction gives $g_n<g_{\max}$ for $n>n_{\mathrm{cut}}$ because the preceding maximum is at most $g_{\max}$. Now $g_n\le H_s(n)+g_{\max}/2$, which is negative for large $n$. This contradicts positivity. Therefore $z_n\ge0$, and strict decrease gives $z_n>0$ at each index of the tail.

## Tail bounds and the sign of $Q$

The sum $\sum_{k\ge n_{\mathrm{tail}}}a_kx_k$ is finite because $z_n$ decreases to a nonnegative limit. Also $\Delta^2g_n=z_n+b_nx_n>0$, so $\Delta g_n$ is strictly increasing.

If $\Delta g_s\ge0$, then $\Delta g_{s+1}>0$. This gives $g_n\ge(n-s-1)\Delta g_{s+1}$ for $n>s+1$, and $a_n\ge K/n^2$ makes $\sum a_ng_n$ diverge by comparison with the harmonic series.

Consequently $x_n$ strictly decreases and $y_n>0$. The equation for $y_n$ makes it strictly decreasing as well. From $x_{n+1}=x_n-y_n>0$ and $y_{n+1}=y_n-z_n-b_nx_n>0$ we get
$$
 0<z_n<y_n<x_n.
$$

In particular $27Q(n)x_n=x_{n+1}+y_{n+1}+z_{n+1}>0$. A positive tail requires $Q(n)>0$ at every sufficiently large $n$.

Let $G=\lim x_n\ge0$. The decreasing nonnegative $y_n$ has limit zero since $x_n-x_{n+1}=y_n$ and $x_n$ has a finite limit. The inequality $0\le z_n<y_n$ gives $z_n\to0$. Thus
$$
 z_i=\sum_{k\ge i}a_kx_k,\qquad
 y_i=\sum_{\ell\ge i}(z_\ell+b_\ell x_\ell),\qquad
 x_n-G=\sum_{i\ge n}y_i.
$$

Reordering the nonnegative sums yields
$$
 x_n-G=\sum_{k\ge n}(k-n+1)b_kx_k+
         \sum_{k\ge n}\binom{k-n+2}{2}a_kx_k .
$$

The factors count one and two nested indices up to $k$, respectively. If $G>0$, the terms of the second sum are bounded below by a positive constant for large $k$, using $a_k\ge K/k^2$ and $x_k\ge G$. Hence $G=0$.

Keeping the $k=n$ terms and the $k=n+1$ term of the second sum gives $27Q(n)x_n\ge3a_{n+1}x_{n+1}$.

## Existence via the closed octant

The existence conclusion is beyond merged #512, but overlaps [open #547](https://github.com/Foundation-0/math0/blob/131294d417f79f4607e4d1b2aeca3cdb1e96a4db/studies/hagihara_conj33_positive_ray_dichotomy/MANUSCRIPT.md), which is open and unmerged and proves existence on a strict-failure range containing these rational cases. We give the closed-octant argument here without claiming a new existence theorem relative to that companion work.

Let $C=[0,\infty)^3$ and $S^2_+=C\cap\{u:\|u\|_2=1\}$, the unit representatives of the nonzero rays in $C$. Choose $N\ge1$ so that $a_n>0$, $a_n+b_n>0$ and $27Q(n)>0$ for $n\ge N$.

The inverse step maps $C$ into $C$. Every nonzero input in $C$ has positive coordinate sum, so its preimage has $x>0$, then $y>0$ and $z>0$ by the inverse formulas.

Write $\mathsf F_n$ for the forward matrix at step $n$. For each $T>N$ form
$$
 C_T=S^2_+\cap(\mathsf F_N^{-1}\mathsf F_{N+1}^{-1}\cdots \mathsf F_{T-1}^{-1})C.
$$

The product is invertible, so it maps the closed cone to a closed set. Normalizing the image of any nonzero terminal vector in $C$ gives an element of $C_T$. Thus $C_T$ is nonempty and compact, and $\mathsf F_T^{-1}C\subset C$ gives $C_{T+1}\subset C_T$.

The intersection of these nested compact sets is nonempty. For any member $u_N$, the trajectory at an index $n\ge N$ lies in $C$ by membership in $C_T$ for $T>n$ and inverse preservation from $T$ to $n$. Invertibility keeps the states nonzero.

Applying the inverse formula to $u_{n+1}$ gives $x_n>0$ at every $n\ge N$. The coordinate change and backward extension then produce the desired solution.

The forward step maps $\mathsf F_n^{-1}C$ into $C$. Forward preservation on all of $C$ fails, since $(0,1,0)$ has first image coordinate $-1$.

## The logarithmic rate

The explicit sharp rate is not stated as such in the cited companion studies. It also follows from the cube-root reduction in [open #515, Section 6](https://github.com/Foundation-0/math0/blob/709e2d541ed5607249ca1f0fb585a1067e695e09/studies/hagihara-conjecture-3-3-complete/HAGIHARA_CONJ33_COMPLETE_REPORT.md), open and unmerged, as used in #547: the successive ratio on the separating line is $1-h_n+o(h_n)$. The argument using $L_n$ below is a shorter independent route to that rate, not a claim that the rate is unreachable from prior work. This scope comparison concerns the cited repository studies; no priority claim or fresh literature audit is made.

In the regime $q_0=1/27$, $a_n\to0$ since $b_n\to0$. Rationality and $a_n\ge K/n^2$ imply that the degree of its denominator exceeds that of its numerator by $j=1$ or $2$. The ratio of leading coefficients is $\kappa>0$ because $a_n>0$ eventually.

Expanding the rational function at $1/n=0$ gives $a_n=\kappa n^{-j}(1+O(1/n))$. It follows that $h_n=a_n^{1/3}=\kappa^{1/3}n^{-j/3}(1+O(1/n))$ and $h_n/h_{n+1}=1+O(1/n)$. The ratio estimate uses $(n+1)/n=1+1/n$ and the differentiability of the cube root near $1$.

Put $L_n=x_n+y_n/h_n+z_n/h_n^2$. With $h=h_n$ fixed, collecting the three coefficients gives
$$
 h^2X+hY+Z=(h^2-hb-a)x+(h-h^2)y+(1-h)z .
$$

Using $a=h^3$ and dividing by $h^2$ gives
$$
 \widetilde L_{n+1}:=X+Y/h+Z/h^2=(1-h)L_n-(b/h)x_n .
$$

Because $0\le b_n\le a_n/K$ and $x_n\le L_n$, this yields
$$
 (1-h_n-h_n^2/K)L_n\ \le\ \widetilde L_{n+1}\ \le\ (1-h_n)L_n .
$$

For $r_n=h_n/h_{n+1}>0$, the three nonnegative summands defining $\widetilde L_{n+1}$ get multipliers $1,r_n,r_n^2$ in $L_{n+1}$. Thus
$$
 \min(1,r_n,r_n^2)\widetilde L_{n+1}\le L_{n+1}\le
 \max(1,r_n,r_n^2)\widetilde L_{n+1}.
$$

Both extremes differ from $1$ by $O(1/n)$. Since $j/3\le2/3<1$, $1/n=o(h_n)$. The two inequalities give $L_{n+1}/L_n=1-h_n+O(h_n^2+1/n)=1-h_n+o(h_n)$. Taking logarithms gives $\log L_{n+1}-\log L_n=-h_n+o(h_n)$ by $\log(1+t)=t+O(t^2)$ near zero.

Integral comparison for $t^{-j/3}$ gives $\sum_{k=n_{\mathrm{tail}}}^{n-1}h_k\sim \kappa^{1/3}n^{1-j/3}/(1-j/3)$. The ratio of $h_k$ to $\kappa^{1/3}k^{-j/3}$ is arbitrarily close to $1$ beyond a fixed index, and the finite prefix is negligible compared with the divergent sum.

The same argument bounds the sum of $o(h_k)$ in absolute value by an arbitrarily small multiple of $\sum h_k$ plus a fixed constant. Summing the logarithmic increments gives the stated leading term for $\log L_n$.

Finally $0<z_n<y_n<x_n$ gives both bounds
$$
 x_n\le L_n\le (1+h_n^{-1}+h_n^{-2})x_n .
$$

The difference $\log L_n-\log x_n$ is between $0$ and $O(\log n)$, since $h_n$ is comparable to $n^{-j/3}$. As $\log n=o(n^{1-j/3})$, $\log x_n$ has the same leading term. This proves the rate for each ultimately positive solution.

## Exact examples

For $j=1,2$, take $a_n=(n+2)^{-j}$, $b_n=a_n/2$, $P(n)=-1/3+1/[18(n+3)^j]$, and $27Q(n)=1-3/[2(n+2)^j]$. These families have $\kappa=1$. They satisfy the lower bound with $K=1/9$ since $(n+2)^j\le9n^2$ for $n\ge1$. Positivity of $Q$ follows from $(n+2)^j\ge2$ for $n\ge0$.

An ultimately positive solution has its state in the octant at every sufficiently large index by the tail bounds. For these two families, the inverse preserves the octant at every step $n\ge1$ because $a_n>0$, $b_n>0$ and $Q(n)>0$. Starting at an index past both $T$ and the onset of positivity, apply the inverse down to $1$. This puts the state at $T$ in the octant and gives $x_1>0$.

Pull back the three coordinate rays from $T$ to $1$ and normalize each to $x_1=1$. After the same normalization, the solution is a convex combination of those rays. Its state at $T$ is a nonnegative combination of the coordinate vectors, and the normalization makes the pulled-back coefficients sum to $1$.

At a given sample index, both $x_n$ and $L_n$ depend linearly on the state. Thus $x_n$ lies between its extreme ray values. The ratio $L_{n+1}/L_n$ is a weighted average of the three ray ratios, with weights proportional to the positive denominators times the convex coefficients.

The certificate uses $T=520$ and samples $n=8,32,128,512$. Its rate endpoints bound $-\log(x_n/x_1)/[n^{1-j/3}/(1-j/3)]$. Both regimes have shrinking maximal distance from $1$ at the last three samples. The $j=1$ family has a larger distance at $32$ than at $8$.

Cube roots are bracketed on a dyadic grid by testing the endpoint cubes. For the primary logarithm bounds, range reduction to $1\le v\le2$ gives $t=(v-1)/(v+1)\in[0,1/3]$. The series for $\log v$ is $2\sum_{k\ge0}t^{2k+1}/(2k+1)$, obtained by integrating the geometric series for $2/(1-t^2)$ from $0$ to $t$.

After $m$ terms the nonnegative remainder is at most $2t^{2m+1}/[(2m+1)(1-t^2)]$. The independent program uses the series for $-\log(1-u)$ with $u=1-1/v\in[0,1/2]$ and bounds its remainder by $u^{m+1}/[(m+1)(1-u)]$.

For the unshifted functional $U_n=\Delta^2g_n-B(n)g_n$, let $d_n=B(n-1)-B(n)$. Then
$$
 U_{n+1}-U_n=-a_ng_n+d_{n+1}g_{n+1}-d_ng_n .
$$

In the $j=1$ family take $g_1,g_2,g_3=1,32,64$ and obtain $g_4$ by recurrence. Here $d_1=1/24$, $d_2=1/40$ and $a_1=1/3$. The four values of $g$ are positive, and $U_2-U_1=17/40>0$ while $V_2-V_1=-1/3$.

For eventual negative $Q$, take $P=-1/3$ and $Q=-1/27$. Here $a_n=2$, $b_n=0$, and the inverse sends $(1,0,0)$ to $(-1,-2,-2)$. The initial values $g_0=g_1=g_2=1$ give $g_3=-1$. The sign argument excludes every ultimately positive solution for these coefficients.
