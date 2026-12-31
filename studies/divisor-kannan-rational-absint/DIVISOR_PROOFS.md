# A sharp one-point bound and a tower for Remark 4.3

**N1** denotes a derivation relative to the inspected sources. No priority or peer review is claimed. Let $q$ be any prime power, $p$ its characteristic. Work on smooth projective curves with full constant field $\mathbb F_q$. Write $N$ for the rational point count, $d=\deg G$ and $K=\dim_{\mathbb F_q}L(G)$.

## N0 · General upper bounds

For $K\ge2$, replace $G$ by the effective $G+(s)$ using a nonzero section $s$. Ratios with $s$ preserve dimension. A nonconstant section has pole degree at most $d$, so its map to the line bounds $N\le(q+1)d$ by counting fibers. The effective reduction matters for a divisor with negative coefficients. Equality occurs on the rational line with $d=1$. See [Ben-Aroya and Ta-Shma, Lemma 4.2 and Remark 4.3](https://theoryofcomputing.org/articles/v009a005/v009a005.pdf).

For $N>d$ evaluate at **all** rational places, taking the residue of $\pi_P^{v_P(G)}s$ with uniformizer $\pi_P$. A nonzero section has at most $d$ zero coordinates since $(s)+G$ is effective of degree $d$. Thus the map is injective with minimum distance $D\ge N-d$. Griesmer gives
$$\sum_{j=1}^{K-1}\left\lceil(N-d)/q^j\right\rceil\le d.$$
Indeed delete the support of a minimum word. For each independent word, averaging over additions of multiples of the minimum word leaves some combination of weight at most $(1-1/q)D$ on that support. Its outside weight is at least $\lceil D/q\rceil$. Thus the dimension drops by exactly one, and induction proves the sum. The cap is automatic if $N\le d$. The script inverts the sum by integer search, certifying the adjacent failure. Dropping ceilings already gives $N\le d(q^K-1)/(q^{K-1}-1)$.

## N1 · A conditional upper bound with equality

Suppose $G=dP$, $P$ rational, and a set $Y$ of $y$ other rational places satisfies
$$ (h)=\sum_{Q\in Y}Q-yP .$$
For any integer $b$, $T(f)=(f^q-f)/h$ sends $L(bP)$ linearly into $L((qb-y)P)$ for $b\ge0$. All the simple zeros cancel. The kernel is the constants. Starting with dimension $K$, at least one section remains after $K-1$ descents, so each intermediate degree is nonnegative. Unrolling the recurrence, equivalently summing the linear inequalities with successive powers of $q$ as dual weights, gives
$$ y(1+q+\cdots+q^{K-2})\le q^{K-1} d. $$
This bound applies to $N-1$ only when $Y$ contains *all* the other rational places. A version allowing extra zeros follows if $(h)=\sum_Y Q+R-b_0P$ with $R\ge0$ away from $P$, $\deg R=e$. Dividing first allows poles bounded by $R$ away from $P$. Removing that allowance costs at most $e$ dimensions by local principal parts. Thus $j=\lfloor(K-1)/(1+e)\rfloor$ steps give $b_0\sum_{a=0}^{j-1}q^a\le q^j d$. In particular $y/d\le q-1+o(1)$ when $q$ is fixed and $e=o(K)$ as $K\to\infty$.

## N1 · Construction, independent of the repository tower

Start at $F_0=\mathbb F_q(x)$, $z_0=x$. Adjoin one root at each stage
$$z_i^q-z_i=(x^q-x)z_{i-1},\qquad F_i=F_{i-1}(z_i),\qquad t_i=1+q+\cdots+q^i.$$

1. At the unique place over infinity at stage $i-1$, the right hand side has pole order $q^i+t_{i-1}=t_i$. At a place above it the equation forces $qv(z_i)=-e t_i$. As $t_i\equiv1\pmod q$, $q\mid e$. The degree is at most $q$, hence exactly $q$, with one totally ramified rational place $P_i$ and pole order $t_i$ for $z_i$. A rational place forces the full constant field. There are no other poles.
2. Above the affine line these successive monic equations have unit derivative $-1$, giving a finite étale cover. Over every $x\in\mathbb F_q$ each step splits into $q$ simple rational points. A rational place must restrict to a rational place. Consequently $N_i=q^{i+1}+1$ exactly and $h=x^q-x$ has the required divisor with $y=q^{i+1}$. Adding 1 to the final right hand side retains the pole order and derivative but leaves no rational point above an affine rational input.
3. Write $M=q^i$. The affine coordinate ring is normal (étale over the smooth affine line), with fraction field $F_i$ and just $P_i$ omitted. Iterated monic division gives a free basis $\prod_{j=1}^i z_j^{a_j}$, $0\le a_j<q$, over $\mathbb F_q[x]$. Write $w_j=q^{i-j}t_j$ for $0\le j\le i$. The $M$ pole orders $v_a=\sum_{j=1}^i a_j w_j$ have distinct residues modulo $M$. Equality of residues determines $a_i$ modulo $q$, then divide by $q$ and repeat. Thus no leading pole cancels, and the nongaps are exactly $v_a+M\mathbb N_0$. Since $M=w_0<w_1<\cdots<w_i=t_i<2M$, $L(t_iP_i)$ has basis $1,x,z_1,\ldots,z_i$. Its dimension is $i+2$ and it generates $F_i$.
4. By the gap theorem, $g_i=\sum_a\lfloor v_a/M\rfloor$. Summing digits and residues gives
$$2g_i=(q-1)\sum_{j=1}^i w_j-(M-1)=i q^{i+1}-t_i+1.$$
Independently, the $q$ translations of $z_i$ by constants give all automorphisms at that step. For a uniformizer $u$ below, $1/(z_i u^{(t_i-1)/q})$ is a uniformizer above, and each nonidentity translation changes it by an element of valuation $t_i+1$. The local different formula and Hurwitz give $2g_i-2=q(2g_{i-1}-2)+(q-1)(t_i+1)$. For additive extensions see also [§3.2, The Extensions of Function Fields](https://pure.tue.nl/ws/portalfiles/portal/46994679/692298-1.pdf#page=40).
5. The principal-divisor bound is attained at **every** level since $K-1=i+1$ and $d=t_i$. On generators $T(z_j)=z_{j-1}$ and $T(x)=1$. At $q=16,i=2$ one gets $(N,d,K,g)=(4097,273,4,3960)$. The general caps are 4641 (Lemma 4.2) and 4369 (Griesmer). The conditional cap is 4097. The chain of degrees is $273,272,256,0$.

## OBSTRUCTION · Quantifiers

Here $N=(q-1)d+2$, $d/y<1/(q-1)$ and $d/g_i<2/(i(q-1)-1)$ when the denominator is positive. Hence for **every** fixed $q$ and threshold $\ell$ one can take $i$ arbitrarily large with $K>\ell$, $d<g_i$, and
$$ f_q(\ell)\le (q+1)d/N < (q+1)/(q-1). $$
At $q=16$ this is $17/15$ in place of the repository's 12. Allowing $q$ to grow shows the optimal **uniform** factor is precisely 1 at each threshold. Even along $q=4^i$ the actual designated $\varepsilon=d/y$ has $\varepsilon\sqrt q\to0$. These address the qualifications in the repository's COUNTEREXAMPLE.md. No exact optimum is asserted for general fixed $q$ without the principal-divisor hypothesis. This does not settle Open Problem 4.7 . In the range $d$ of order $q$ the tower has only $K=3$ at $i=1$.

**N0** · The repository argument instead uses the second Garcia–Stichtenoth tower and two degree-two steps. See [the pinned counterexample](https://github.com/kolinhuang0427/open-math-results/blob/a33debc2ff7e6f86ec239e41ce8499b16edfd7e2/targets/ben-aroya-ta-shma-toc2013.v009a005-high-dim-divisor-bound/COUNTEREXAMPLE.md). Its genus formula and standard function-field theorems are mathematical inputs to the numerical replay. The script checks consequences and finite fibers. It does not construct symbolic fields at large levels.

**N1 · Two improvements inside the repository construction.** At $q=16$ put $u=2^m$, $g=(u-1)^2$, $t=8g+5$. For even $m\ge2$, require the auxiliary function to vanish on all $S=3u^2$ guaranteed affine points. The Riemann–Roch margin $t-1-S-(2g-2)=3(u-2)^2$ is positive. Thus the same pole of odd order is available and both splitting steps still work. This gives $17t/(4S)<34/3$, approaching $34/3$ as $m$ grows. For the second theorem, $g=(r^{m/2}-1)^2$ gives $2g+1<2r^m$, so the multiplier 3 can be reduced to 2 in the closure-preserving branch. The separate small-bias branch uses $g+\ell\le 2g$. Its field condition $2/(r-1)\le\varepsilon$ suffices. In the target summary, $12g_m$ is the constructed subset size. Enlarging that subset to all $N-1$ affine rational places preserves the lower bound but need not preserve equality.

**N1 · Additional local minimality.** In the new tower a step with right hand side regular off infinity, vanishing above every finite rational input and of pole order prime to $p$, has pole order at least $t_i$. Divide by $x^q-x$ at level $i-1$. The quotient is regular off infinity and has prime-to-$p$ pole order since $x^q-x$ has pole order $q^i$. The least such pole is $t_{i-1}$ by the monomial basis (all earlier weights are divisible by $p$). This accounts for the chosen right hand side without an assumption of global optimality.
