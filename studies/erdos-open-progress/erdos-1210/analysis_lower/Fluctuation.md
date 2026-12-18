# A growing additive fluctuation above the normal order

Let $M(n)$ be the maximum in #1210, $L(n)$ the strict self-rough sum
over distances $1\le d<n$ with $P^-(n-d)>d$ (set $P^-(1)=\infty$), and
$b=e^{-\gamma}$. All logarithms are natural unless marked otherwise.

For infinitely many $n$, an explicit admissible set has weight at least

$$
b\log\log n+(1-b)\log\log\log n-O(1).
$$

The coefficient of $\log\log n$ here is the one in [Li, Theorems 1.1 and 1.4](https://arxiv.org/pdf/2606.17955v2#page=2). The positive fluctuation is smaller than the gap to the Erdős benchmark.

## Construction

Fix an integer $H$ tending to infinity, put $Q=\prod_{p\le H}p$ and $K=H^H$,
and take $n=Qk$ with $K<k\le 2K$. Use all strict self-rough elements
and also $n-p$ for primes $p\le H$. Since $p\mid n$ and all smaller
primes divide $n$, $P^-(n-p)=p$. Thus all distances used satisfy
$P^-(n-d)\ge d$. Any prime shared by the elements at distances $d<e$
would be at least $e$ and divide $e-d$, an impossibility. Consequently
the total is exactly $L(n)+\sum_{p\le H}1/p$. This construction and its
unbounded additive gain over $L(n)$ are formalized in
[Primorial.lean](../lean/Primorial.lean). The remaining argument is analytic.

## Averaging along the progression

Write $V(t)=\prod_{p\le t}(1-1/p)$. We use
$V(t)=b/\log t+O(1/\log^2 t)$ and
$\sum_{p\le t}1/p=\log\log t+O(1)$. The product estimate follows from
[Mertens' product asymptotic and the reciprocal estimate (2.9) in Li](https://arxiv.org/pdf/2606.17955v2#page=6)
by expanding $\log V(t)$, since higher powers have tail $O(1/t)$.

Use the [fundamental lemma in sequence form, Li, Corollary A.2](https://arxiv.org/pdf/2606.17955v2#page=35),
with dimension one. In both applications $0\le g(p)\le1/p$, so the product bound
(A.1) follows from Mertens uniformly. Denote its fixed threshold by $s_0\ge1$.
Throughout, $c>0$ denotes an absolute constant that may shrink.
Fix $\delta=1/(4s_0)$.

* For $H<d\le K^\delta$ coprime to $Q$, sieve the integers $Qk-d$ at
  primes through $d$ with level $\sqrt K$. For squarefree moduli $r$ sharing a prime
  with $Q$, divisibility is impossible. Otherwise there is one residue class of $k$
  modulo $r$. Thus $g(r)=\mathbf1_{(r,Q)=1}/r$ and the remainder has modulus at most one.
  Since $\log\sqrt K/\log d\ge s_0$, uniform averaging over $k$ gives
  $$
  \Pr(P^-(Qk-d)>d)=\frac{V(d)}{V(H)}
  \big(1+O(e^{-c\log K/\log d})\big)+O(K^{-1/2}).
  $$
* For $t\ge H^{2s_0}$, sieve the positive integers up to $t$ at primes through $H$
  with level $\sqrt t$. Now $g(r)=1/r$ with remainder at most one, so
  $$
  \#\{d\le t:(d,Q)=1\}=tV(H)\big(1+O(e^{-c\log t/\log H})\big)+O(\sqrt t).
  $$

Take $D=2^j$ with $H^{2s_0}\le D$ and $2D\le K^\delta$. Partial summation
of the second estimate on $(D,2D]$ gives
$$
\sum_{D<d\le 2D,\ (d,Q)=1}\frac1d
=V(H)\big(\log 2+O(e^{-cj/\log H})\big)+O(D^{-1/2}).
$$
Using $V(d)=b/(j\log 2)+O(j^{-2})$ in the first estimate, the expected
contribution of this block to $L(n)$ is
$$
\frac{b}{j}+O\left(
\frac1{j^2}+\frac{e^{-cj/\log H}+e^{-c\log K/j}}{j}
+\frac{\log H}{j\,2^{j/2}}+K^{-1/2}
\right).
$$
All errors sum to $O(1)$. For the exponential terms group $j$ by dyadic
ranges of $j/\log H$ and $\log K/j$, respectively. Each ratio is bounded
below by a positive constant, and each group has bounded sum of $1/j$.

Dropping other distances yields
$\mathbb E L(Qk)\ge b(\log\log K-\log\log H)-O(1)$.
Choose the smallest maximizing $k$ for $L(Qk)$ in this finite interval, then
add the prime-distance sum. Finally $K<n\le 2K^2$ because $Q\le H^H$,
so $\log\log n=\log\log K+O(1)$ and $\log\log\log n=\log\log H+o(1)$.
This proves the stated bound.
