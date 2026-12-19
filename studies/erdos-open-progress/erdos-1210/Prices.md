# Prime prices and the cost of retaining the benchmark

Write \(w_n(a)=1/(n-a)\), \(S(n)=\sum_{p<n}1/p\), \(C_y(a)=\sum_{p\mid a}y_p\) with distinct prime divisors. Handle 1 separately at cost \(w_n(1)\) for \(n\ge2\). The finite LP maximizes \(\sum_{2\le a<n}w_n(a)x_a\) subject to \(x_a\ge0\), \(m_p=\sum_{2\le a<n,\ p\mid a}x_a\le1\). Each variable is bounded by one. The dual minimizes \(\sum_{p<n}y_p\) under \(y_p\ge0,\ C_y(a)\ge w_n(a)\) for every \(2\le a<n\). Both are feasible and bounded at the optimum, and finite LP duality identifies their values. With 1 added this is \(F(n)\). For certificate verification only the following identity is needed.
\[
 \sum_p y_p-\sum_a x_aw_n(a)
 =\sum_p y_p(1-m_p)+\sum_a x_a(C_y(a)-w_n(a)).
\]
Each term on the right is nonnegative for a feasible pair. This proves the bound and the matching criterion. Integer packings are feasible by disjointness of supports.

## A descending cover

In descending order of primes below \(n\), take
\[
 y_p=\max\left(\{0\}\cup
 \left\{w_n(a)-\sum_{\substack{q\mid a\\q>p}} y_q:
            2\le a<n,\ P^-(a)=p\right\}\right).
\]
All sums over \(q\) here are over primes. Every element is covered at its least prime. No component exceeds
\(u_p=\max_{P^-(a)=p,\ 2\le a<n} w_n(a)\).
Write \(T(n)=w_n(1)+\sum_p y_p\), \(U(n)=w_n(1)+\sum_p u_p\). Thus
\(M\le F\le T\le U\). These prices need not be optimal. They can also be computed by compressing equal supports, starting from the largest prime powers, then processing residual gains in descending order of the smallest prime. For a given smallest prime this is just taking the maximum of the singleton cost and all demands left over after the larger prices. The two algorithms underlie the independent [finite checks](verify/README.md). [Dual.lean](lean/Dual.lean) proves the price recursion, its comparison to \(u_p\), the slack identity and the bounds.

A necessary condition for any dual approach comes from the singleton constraints. If \(v_p\) is the largest power of \(p\) below \(n\), then \(y_p\ge w_n(v_p)\). In particular
\[
 \sum_{\sqrt n<p<n}\frac1{n-p}\le \sum_p y_p.
\]
No rearrangement of composite supports can relax this requirement.

## Exact penalty for preserving each reciprocal price

Let \(b_p=1/p\), and form the deficit
\[
 E(n)=\sum_{a=2}^{n-1}\big(w_n(a)-C_b(a)\big)_+ .
\]
As in [Li, Corollary 9.2](https://arxiv.org/pdf/2606.17955v2#page=31), the set of positive deficits is pairwise coprime. Indeed \(p\mid a,\ p\le n-a\) precludes a positive deficit. Two distinct strict self-rough elements cannot share a prime, since it would exceed the difference of their distances. It follows that
\[
 \boxed{\quad \min_{y\ {\rm feasible}}\sum_{p<n}(y_p-1/p)_+=E(n).\quad}
\]
For each deficit the positive price increases on its support cover the deficit, and these supports are disjoint. Conversely deposit each deficit on its least prime and retain all starting prices. This is feasible at total increase exactly \(E(n)\). In particular the minimum total cost **subject to** \(y_p\ge1/p\) is \(S(n)+E(n)\), plus the separate cost of 1. See [Premium.lean](lean/Premium.lean).

The mean price increase satisfies
\[
 \frac1N\sum_{2\le n\le N}E(n)=e^{-\gamma}\log\log N+O(1).
\]
In fact even the following version holds. Take any fixed nonnegative profile \(\beta_p\) with \(\sum_{p\le X}\beta_p=O(1+\log\log X)\) for \(X\ge3\), and let \(E_\beta\) be the minimum positive increase \(\sum_p(y_p-\beta_p)_+\) among covers. This is the additional cost if all prices are kept at least at their initial levels, since taking componentwise maxima preserves feasibility. Always \(0\le E_\beta\le F-w_n(1)\). For the lower bound use the disjoint strict self-rough supports with \(d=n-a\le\sqrt N\), \(a>1\), and denote their weight by \(L_*(n;N)\). For every \(n\le N\),
\[
 E_\beta(n)\ge L_*(n;N)-
 \sum_{\substack{d\le\sqrt N,\ n-d>1\\P^-(n-d)>d}} C_\beta(n-d).
\]
The omission from \(L\) costs \(O(1)\) uniformly by [the interval bound (6)](analysis_upper/Tails.md) and the single value \(a=1\). Average the subtracted term in \(n\). For each \(p\mid n-d\) necessarily \(d<p\), and \((n-d)/p\) has no prime divisor through \(d\). By [Li, Lemma 2.1(ii)](https://arxiv.org/pdf/2606.17955v2#page=5), including \(d=1\) trivially, there are \(O(N/(p\log(2d))+1)\) options. Hence the mean subtraction is
\[
 \ll\sum_{p\le N}\frac{\beta_p}{p}\sum_{1\le d<p}\frac1{\log(2d)}
       +\frac1{\sqrt N}\sum_{p\le N}\beta_p
 \ll 1+\sum_p\frac{\beta_p}{\log p}<\infty.
\]
In the last step split the inner sum at \(\sqrt p\) and group the final series by \(2^j\le\log p<2^{j+1}\), giving \(O((j+1)2^{-j})\) per group. The means of \(L,F\) in [MeanAndGap.md](MeanAndGap.md) now give the asserted formula also for \(E_\beta\).

In particular a uniformly bounded total **upward** adjustment to the reciprocal prices cannot even pay for the strict self-rough set. An unrestricted prime-price proof would have to lower prices elsewhere, with unbounded total downward adjustment if the final cost is at most \(S(n)+O(1)\). This obstruction does not exclude such redistribution.
