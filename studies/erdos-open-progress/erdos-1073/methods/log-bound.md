# A direct upper bound with a Lean proof

Throughout $x$ is an integer at least 2. The statement checked in [Upper.lean](../lean/Upper.lean) is
$$
 A(x)\le (2+8\cdot10^6 e^{30})\frac{x}{\log x}.
$$
The large constant makes this an order bound. [The separate analytic argument](upper.md) gives a much smaller asymptotic constant.

Let $p$ be the least prime of a counted $u$. Every possible witness is below $p$. Pool all primes $q\ge p$ dividing **any** $n!+1$ with $0\le n<p$ into $S_p$. The prime support of $u$ lies inside $S_p$. For $n\ge1$ every such prime is at least $n+1$ and $n!+1\le(n+1)^n$, so at most $n$ distinct primes occur. The zero index costs at most one prime. Thus $|S_p|\le p^2$. This step uses no cancellation in factorial residues.

For integer $y\ge1$,
$$
 \sum_{q\le y,\ q\ \mathrm{prime}} \frac{\log q}{q}\le 2\log y
$$
by multiplying by $y$, using $y/q\le2\lfloor y/q\rfloor$, and bounding $\log(y!)\le y\log y$. Applied at $y=p^2$, this bounds the sum of $1/q$ for $q\in S_p$ up to $p^2$ by 4. The rest cost at most 1 by cardinality. Thus for positive $m$ supported on $S_p$, including $m=1$,
$$
 \sum_m\frac{(3/2)^{\Omega(m)}}m
 = \prod_{q\in S_p}\left(1-\frac{3}{2q}\right)^{-1}
 \le \exp\left(6\sum_{q\in S_p}\frac1q\right)\le e^{30}.
$$
Here $(1-z)^{-1}\le1+4z\le e^{4z}$ on $[0,3/4]$. See [Moment.lean](../lean/Moment.lean).

We also have uniformly for every nonnegative integer $y$,
$$
 \sum_{q\in S_p,\ q\le y}(\log q)^2\le 1000y\log p.
$$
When $y\le p^4$ use $\log q\le4\log p$ and Chebyshev's bound $\vartheta(y)\le 3y$. When $y>p^4$, use $|S_p|\le\sqrt y$ and $(\log q)^2\le16\sqrt y$. The two prime sum estimates are in [Cheb.lean](../lean/Cheb.lean).

Remove $p$ and a largest remaining prime $q$, writing $u=pmq$. With $k=\Omega(m)$ we have $\log^2u\le(k+2)^2\log^2q\le1000(3/2)^k\log^2q$ by elementary induction, as in [Factor.lean](../lean/Factor.lean). Every such triple determines $u$. Summing first over $q\in S_p$ up to $\lfloor x/(pm)\rfloor$, then over supported $m<x$, gives
$$
 \sum_{u<x,\ u\ \mathrm{counted}}\log^2u
 \le 10^6 e^{30} x\sum_{p\le x}\frac{\log p}{p}
 \le 2\cdot10^6 e^{30}x\log x
$$
where the last sum is over primes. The range $u>\sqrt x$ now costs at most $8\cdot10^6 e^{30}x/\log x$, and the rest cost at most $\sqrt x\le 2x/\log x$.

The pool need not respect a common index. In particular the proof works if the divisibility relations at each index are replaced by arbitrary sets of at most $n$ primes exceeding $n$, with free multiplicity. That relaxation can allow every pair of primes in one interval $[P,2P)$ at just the index $P-1$, for all sufficiently large integer $P$. The resulting $\binom{\pi(2P-1)-\pi(P-1)}{2}$ products below $4P^2$ already preclude a fixed power saving from those size and support constraints alone. Even an upper bound on the product of the selected primes by $n!+1$ permits this example since $\vartheta(2P)=O(P)$.
