# Degree-four vertices with low neighbors

**Theorem.** Let $G$ be a finite nonempty connected simple graph. Call
degrees below four low. Assume that

1. no degree-four vertex with a low neighbor has a degree-four neighbor, and
2. the degree-five vertices without low neighbors induce a triangle-free graph.

Then $\Phi(G)\le1$. Except for a singleton, equality holds exactly for
4-regular graphs. In particular, $D_4\le i$ when $m\le2n$, with equality
precisely for 4-regular graphs. This is another way to weaken condition 1
of the theorem in [BRANCHING.md](BRANCHING.md).

**Example outside the allocation criterion.** Take $K_{3,5}$ and attach
one leaf to each of its five degree-three vertices. These five vertices
now have degree four and form an independent set. The other three core
vertices are pairwise nonadjacent and have degree five. This gives
$n=13$, $m=20$, $D_4=2^3+2^5-1=39$ and
$i=3^5+2^5(2^3-1)=467$. Even the general prices at the end of
[BRANCHING.md](BRANCHING.md) cannot certify this example. Their sum
is at most three, so by arithmetic-geometric means their product bound
is at least $(4/3)^5 t^{-3/2}> t^5$, the opposite of the required sign.

**Reduction.** Delete low-low edges and split remaining low vertices as in
[REDUCTIONS.md](REDUCTIONS.md). Components with no leaves are covered by
[BRANCHING.md](BRANCHING.md). For each remaining decorated component use
the notation of (*). Write $U$ for the vertices with $c_x=0$ and $l_x>0$.
If $U$ is empty the branching theorem applies. Otherwise a vertex of $U$
with $l_x=4$ gives a component consisting only of a star, for which (*)
reads $2<2(1+1/16)$. We may therefore assume
$d_x=4-l_x\in\{1,2,3\}$ for all $x\in U$.
By hypothesis, $U$ is independent and all its neighbors have $c_y\ge1$.

Write $P=H-U$ and put $w(S)=\sum_{y\in S}(c_y+l_y)$ for $S\subseteq P$.
For $X\subseteq U$ let $N(X)$ be its neighborhood in $P$ and
$Z_X=Z_{P-N(X)}(\lambda)$ with $\lambda_y=2^{-l_y}$.
The weighted branching lemma gives

$$
 F_c(H)\le t^{w(P)}\sum_{X\subseteq U}t^{-w(N(X))}Z_X.
$$

Indeed, fix the intersection $X$ with $U$ and exclude its neighbors.
Condition on an independent choice of the remaining zero-allowance
vertices, all of weight one. Forbid their neighbors and apply that
lemma to the positive vertices left. Enlarge the exponent in each
term to $w(P)-w(N(X))$ and sum the independent-set terms.

Set $L_U=\sum_{x\in U} l_x$. By the same decomposition of independent
sets, to prove strict (*) it suffices to show

$$
 \mathbb E_\mu\left[t^{4\sum_{x\in X}l_x-w(N(X))}\right]<t^{L_U},
 \qquad \mu(X)\propto 2^{-\sum_{x\in X} l_x} Z_X. \tag{1}
$$

## A comparison of measures

For each $y\in N(U)$ put $S_y=N(y)\cap U$, $k=|S_y|$ and $c=c_y$.
We have $1\le k\le c+4$. Let

$$
 r_0=\frac1{1+2^{k-c-4}},\quad
 r_y=\begin{cases}
 1&c\ge3,\\
 3/5&(c,k)=(1,5),\\
 r_0&\text{otherwise}.
 \end{cases}
$$

Define two functions of the bits of $X$ in $S_y$,

$$
 g_y(X)=\begin{cases}r_y& S_y\cap X\ne\varnothing,\\1&\text{otherwise},\end{cases}
 \qquad
 f_y(X)=t^{\left(\sum_{x\in S_y\cap X}4l_x/d_x-c\right)_+}.
$$

Since $x$ belongs to exactly $d_x$ of these sets, the integrand of (1)
is at most $\prod_y f_y$. Consider the product law $\pi$ on $U$ with
inclusion probabilities $1/(1+2^{l_x})$, and the law
$\nu\propto\pi\prod_y g_y$. We claim

$$
 \mathbb E_\mu\prod_y f_y
 \le\mathbb E_\nu\prod_y f_y
 =\frac{\mathbb E_\pi\prod_y (g_y f_y)}{\mathbb E_\pi\prod_y g_y}. \tag{2}
$$

To see this, $\mu/\nu$ is proportional to $Z_X/\prod_y g_y$, a
decreasing function of $X$. On adding one vertex to $X$, delete each
newly forbidden $y$ in turn from the independent-set partition function.
If its remaining degree is $D$, the odds of its inclusion are at least
$2^{-l_y-D}$, by deleting its neighbors before insertion. As
$D+l_y\le c+4-k$, deleting $y$ multiplies the partition function by at
most $r_0\le r_y$, as required.

For completeness, $\nu$ gives nonnegative covariance to increasing
functions. Its strictly positive mass $p$ satisfies
$p(A\cup B)p(A\cap B)\ge p(A)p(B)$, since this is true of each
factor $g_y$ and the product law has equality. For any such law, condition
on one bit. By induction the two slices have nonnegative covariances
for increasing functions. The ratio of the upper slice to the lower
is increasing by the displayed mass inequality. Applying the induction
hypothesis in the lower slice to this ratio and an increasing function
shows that the upper slice gives at least as large a mean. Thus conditional
means are increasing in the bit, and total covariance is nonnegative.
The one-bit case is immediate. Applying this fact to $-\mu/\nu$ and
$\prod_y f_y$ proves (2). Applied to the product law and decreasing
factors, it gives $\mathbb E_\pi\prod_y g_y\ge\prod_y\mathbb E_\pi g_y$.

## Local comparisons by Hölder's inequality

For a function $h$ of the bits in $S_y$, define $\|h\|_*$ by integrating
out the bits under $\pi$ in order of increasing $d_x$, replacing $h$ at
each step by $(\mathbb E_x |h|^{d_x})^{1/d_x}$. The order within a
degree is immaterial. Then

$$
 \mathbb E_\pi\prod_y(g_y f_y)\le\prod_y\|g_y f_y\|_*.
$$

Indeed, each bit occurs in exactly $d_x$ factors. With all other bits
fixed, apply Hölder with these $d_x$ equal exponents and continue.
We verify at every $y\in N(U)$ that

$$
 \|g_y f_y\|_* <
 (\mathbb E_\pi g_y)\, t^{\sum_{x\in S_y}l_x/d_x}. \tag{3}
$$

Multiplying (3) proves (1) by (2). The product is nonempty.

For $k\le12$, the only data are $c$ and the three counts $n_d$ of
neighbors in $S_y$ having $d_x=d$. When $c\ge3$ we can replace it by
$\max(3,k-4)$, only increasing $f_y$ and keeping $g_y=1$.
[`verify_sites.py`](verify_sites.py) checks the resulting 592 comparisons
with rational bounds. Specifically, the numbers of selected bits in the
three classes have independent binomial laws with parameters
$(n_d,1/(1+2^{4-d}))$. The script sums over class one, takes the
root-mean-square over class two and compares cubes after averaging the
third powers over class three. The powers of $2^{1/12}$ use a rational
bracket verified by twelfth powers. An integer square root rounded up
bounds the intermediate norm.

If $k\ge13$, then $c\ge k-4\ge3$, so $g_y=1$. By the triangle inequality
for the successive norms and $f_y\le1+t^{-c}\prod_{x\in S_y\cap X}t^{4l_x/d_x}$,
the ratio in (3) is bounded by

$$
 t^{-k/3}+t^{-c}\prod_{x\in S_y}
 \left[\left(\frac{2}{1+2^{-l_x}}\right)^{1/d_x}t^{-l_x/d_x}\right]
 \le t^{-k/3}+t^{4-5k/8}<1.
$$

Each factor in the product is at most $t^{3/8}$ by the three scalar
checks in the companion. Both final terms are below $t^{-4}=1/2$.

This proves strict (*) in the new case. The remaining component and
equality arguments are those of [BRANCHING.md](BRANCHING.md).
For the local numerical steps run `python3 -I -B -W error verify_sites.py`.
