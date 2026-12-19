# How much additive information a colouring needs

Write $p=k+1$ and assume $p$ prime, so $k$ is even. An *additive encoding* assigns each point a weight $w_i$ in an abelian group and computes an arbitrary function of $\sum_{i\in S}w_i$; the decoder may be nonlinear. A *binary linear encoding* is the case of a vector space over $\mathbb F_2$, and its rank is the number of independent binary linear measurements of the incidence vector.

**Results.**

1. For $k\ge8$, even membership in a single $S(k-1,k,2k)$ cannot be recovered from a binary linear encoding of rank below $2k-2$, with any decoder. At rank $2k-2$ the only identifications on the middle layer are complementary pairs. At $k=16$ this means 30 bits.
2. For general abelian weights a full colouring needs a group of superpolynomial order in $k$. At $k=16$ at least $\binom{32}{3}=4960>17^3$ distinct triple sums are needed, so three additive measurements in $\mathbb F_{17}$ cannot work. The same holds for recognising one class.

The conclusions restrict encodings with a linear compression stage. They say nothing about arbitrary nonlinear rules, and a lower bound on the group order is not a lower bound on the number of colours.

## 1. An autocorrelation identity

Identify subsets with vectors over $\mathbb F_2$, so addition is symmetric difference. Let $W$ be the middle layer, $u=1_W$, $X$ the indicator of one system, and $h=X-u/p$. The extension sum of $h$ above every smaller set vanishes by the design property, and the sum below every larger set vanishes by inclusion-exclusion over its complement.

For the unnormalised Walsh transform $\widehat h(D)=\sum_S(-1)^{|D\cap S|}h(S)$, expand the sign as a sum over $T\subseteq D$ with coefficients $(-2)^{|T|}$. The two zero-sum properties give
$$\widehat h=(-2)^k h,\qquad h^2=\frac{k}{p^2}u+\frac{k-1}{p}h,$$
using the Walsh idea of [post 4769](https://www.erdosproblems.com/forum/thread/835#post-4769). Hence, with $k$ even,
$$\sum_S h(S)h(S+D)=2^{-2k}\sum_Z(-1)^{|D\cap Z|}\widehat h(Z)^2=\frac{k}{p^2}\widehat u(D)+\frac{k-1}{p}2^k h(D).$$
For $|D|=2d$ put
$$P_d=\binom{2d}{d},\qquad M_d=P_d\binom{2k-2d}{k-d},\qquad e_d=\frac{(-1)^d}{\binom kd}.$$
There are $M_d$ ordered pairs $S,S+D$ in $W$, and $\widehat u(D)=M_de_d$: summing the signs over all $D$ of size $2d$, each $S\in W$ contributes the coefficient of $z^{2d}$ in $(1-z^2)^k$, and $\binom{2k}{2d}M_d=\binom{2k}{k}\binom kd^2$.

Let $J_D=\sum_S h(S)u(S+D)$. The shell identity of [ANCHORS.md](ANCHORS.md) gives $J_D=0$ unless $2d=k$, in which case $J_D=(-1)^d\binom kd h(D)$. Summing the autocorrelation over the $p$ centred class indicators, the $h(D)$ terms cancel, and on a pair in the layer the sum of centred products is the equality indicator minus $1/p$. So for a full partition the number of ordered pairs at difference $D$ with **equal colours** is
$$M_d\,\frac{1+k e_d}{p}.\tag{1}$$

## 2. A single class has no proper nonzero even period

For one system let $m(D)$ be the number of ordered pairs in the layer at difference $D$ on which membership differs. It is the sum of squared differences of $h$ over those pairs, and the identities above give
$$\frac{p^2}{2}m(D)=kM_d(1-e_d)+(k-1)p\bigl(J_D-2^kh(D)\bigr).\tag{2}$$
For $0<d<k$ and $2d\ne k$ this is strictly positive. In the middle case put $C=\binom{k}{k/2}$; then $M_d=C^2$ and $|p\,h(D)|\le k$, so positivity follows from
$$C(C-1)>(k-1)(2^k+C).$$
At $k=8$ the two sides are 4,830 and 2,282. For even $k\ge10$, $C\ge2^k/\sqrt{2k}$ by induction from $k=2$, using $(k+1)^2>k(k+2)$ in the two-step comparison. Hence $C(C-1)\ge2^{2k}/(4k)>(k-1)2^{k+1}$, since $2^k>8k(k-1)$ for $k\ge10$.

So every nonempty even proper difference separates membership somewhere. If $X$ on $W$ factors through a binary linear map, the kernel restricted to the even-weight subspace has dimension at most one and can only contain $0$ and the all-ones vector, which gives rank at least $(2k-1)-1=2k-2$. Conversely, the quotient by the span of the all-ones vector and one odd vector identifies only complements on $W$, and complement-closed classes then admit a decoder. This only bounds the information; it does not help find a class.

The boundary at small $k$ is genuine. At $k=6$, with $D$ a block of an $S(5,6,12)$, the two terms on the right of (2) cancel because $20^2+20=5(64+20)$, and the Witt design has middle periods. For a **full colouring**, (1) alone excludes every proper nonempty even period for all $k>2$, since $e_d<1$.

## 3. General abelian weights

Suppose two distinct $t$-sets have equal weight sums. Cancelling their intersection gives disjoint $d$-sets $U,V$ with equal sums, $1\le d\le t$. Put $D=U\cup V$. For every $(k-d)$-set $Z$ outside $D$, the blocks $Z\cup U$ and $Z\cup V$ get equal outputs. Counting both orientations in (1) forces
$$2p\le\binom{2d}{d}\Bigl(1+\frac{k(-1)^d}{\binom kd}\Bigr).\tag{3}$$
For a decoder recognising one class the same inequality holds when $2d<k$: inclusion-exclusion shows exactly $\binom{2k-2d}{k-d}/p$ choices of $Z$ give $Z\cup U$ in the class, these must also give $Z\cup V$ in the class, and the number of ordered pairs at difference $D$ both in the class is $M_d(1+ke_d)/p^2$ (expand $X=h+u/p$ and use $J_D=h(D)=0$).

So if (3) fails for every $d\le t$, all $\binom{2k}{t}$ sums of $t$-sets are distinct. At $k=16$ the right sides for $d=1,2,3$ are $0$, $34/5$ and $136/7$, all below $34$, so the group has at least $\binom{32}{3}=4960>17^3$ elements. For all remaining $k\ge16$ take $t=\lfloor\log_4k\rfloor$: for $1\le d\le t$ the right side is at most $2\cdot4^d\le2k$ and $2t<k$, so the order is at least $(2k/t)^t$.

## Checks

[`check_syndromes.py`](../checks/check_syndromes.py) builds one system at each of $k=2,4,6$ (the $k=6$ one from a ternary code), verifies it through all star conditions, and checks identity (2) exactly for every even difference: 8, 128 and 2,048 differences. In all three cases the zero-mismatch differences are exactly $0$, the all-ones vector and the blocks of the system itself (2, 14 and 132 of them), which is why the theorem starts at $k=8$. It then evaluates where (3) first holds for several $k$. Fourteen mutated $S(3,4,8)$ inputs, each with one block replaced, are rejected. The numerical inequalities at $k=8$ and $k=16$ are also Lean theorems (`binary_k8`, `additive_k16`).
