# Mixed linear–reciprocal Rado numbers

Write $F(k, \ell) = f(L_k, U_\ell)$ for the least positive integer $n$ such that every red–blue colouring of $\{1, \dots, n\}$ contains either a red solution to
$$x_1 + \dots + x_k = y$$
or a blue solution to
$$\sum_{i=1}^{\ell} \frac{1}{x_i} = \frac{1}{y},$$
with repetitions allowed in both equations.

**Theorem.** Assume $k \ge 4$ and $\ell \ge k^2$.
1. **Exact infinite progressions.** Whenever $1 \le t \le k - 2$ and $(kt + k - 1) \mid (k - 1)(\ell - t)$,
   $$F(k, \ell) = k\ell + k - 1.$$
   In particular, $F(k, 1 + (2k - 1)j) = k(1 + (2k - 1)j) + k - 1$ for every $j$ with $1 + (2k - 1)j \ge k^2$.
2. **Uniform additive bounds.** For odd $\ell$,
   $$k\ell + k - 1 \le F(k, \ell) \le k\ell + k,$$
   and for even $\ell$,
   $$k\ell + k - 1 \le F(k, \ell) \le k\ell + 2k.$$
   Hence $F(k, \ell) = k\ell + O(k)$ uniformly across $\ell \ge k^2$.

Gaiser and Zavhorodko ([arXiv:2612.02949](https://arxiv.org/abs/2612.02949)) established the lower bound $k\ell + k - 1$ and upper bound $3k\ell$ in this range; He ([doi:10.5281/zenodo.25029513](https://doi.org/10.5281/zenodo.25029513)) subsequently reported an eventual fixed-$k$ upper bound $(k + 1)\ell$. The sharp progressions improve $(k + 1)\ell$ by $\ell - k + 1$, and the uniform estimate collapses the additive error from linear in $\ell$ to $O(k)$. Priority of the sharp family and uniform estimate remains subject to independent literature review.

## Mechanism

The lower bound on $[1, k\ell + k - 2]$ colours $[1, k - 1] \cup [k\ell, k\ell + k - 2]$ red and $[k, k\ell - 1]$ blue. Any $k$-sum of red elements either lands inside $[k, k(k - 1)] \subset [k, k\ell - 1]$ or exceeds $k\ell + k - 2$, while every $\ell$-term reciprocal sum from $[k, k\ell - 1]$ strictly exceeds $\ell/(k\ell) = 1/k \ge 1/b$.

In the reverse direction, any avoiding colouring reaching $k\ell$ is rigid from the bottom up:

- **Initial segment forced red (`Mixed.initial`).** Reciprocal splitting (`Mixed.splitBan`) pairs $1/b$ against a centre $L + d$ and its two linear-sum neighbours $L$ and $L + 2d$. Iterating this forces $1, 2, \dots, k - 1$ red by strong induction.
- **Pivot and opposite-side blue bands (`Mixed.finish`).** With $1, \dots, k - 1$ red, $k = 1 + \dots + 1$ must be blue, so $\ell/(k\ell) = 1/k$ forces $k\ell$ red (`Mixed.center`). Because $(k - 1)$-term sums from $\{1, \dots, k - 1\}$ fill the entire interval $[k - 1, (k - 1)^2]$, every integer in $[k\ell - (k - 1)^2, k\ell - (k - 1)]$ and $[k\ell + (k - 1), \min(n, k\ell + (k - 1)^2)]$ is forced blue.
- **Two-denominator balance.** Matching $a$ copies of $L = k\ell - s$ and $\ell - a$ copies of $H = k\ell + q$ against $1/k$ yields
  $$\frac{a}{k\ell - s} + \frac{\ell - a}{k\ell + q} = \frac{1}{k} \iff k a (q + s) = q(k\ell - s).$$
  At $q = k - 1$, coprimality $\gcd(k, k - 1) = 1$ forces $k \mid s$, so $s = kt$ ($1 \le t \le k - 2$) and integrality of $a$ becomes $(kt + k - 1) \mid (k - 1)(\ell - t)$. Choosing $(t, q) = (1, k)$ for odd $\ell$ and $(t, q) = (2, 2k)$ for even $\ell$ gives $a = (\ell - t)/2 \in \mathbb{Z}$ unconditionally (`Mixed.near`).

When $p = k\ell + k - 1$ is prime, extending the canonical colouring by placing $p$ in blue still avoids $U_\ell$ (clearing denominators modulo $p$ rules out any use of $p$, while avoiding $p$ keeps $\sum 1/x_i > 1/k$), so $F(k, \ell) \ge k\ell + k$. Combined with the odd-$\ell$ upper bound, every odd $\ell \ge k^2$ with $k\ell + k - 1$ prime satisfies $F(k, \ell) = k\ell + k$, showing that the odd-$\ell$ upper bound cannot be lowered. Whether the even-$\ell$ upper bound $k\ell + 2k$ tightens to $k\ell + k$ remains open.

## Files

- [`MixedLinearReciprocalRado.lean`](MixedLinearReciprocalRado.lean): standalone `Init`-only Lean 4.36.0 proof (`Mixed.lower`, `Mixed.initial`, `Mixed.finish`, `Mixed.sharp`, `Mixed.near`, `Mixed.progression`), depending only on `[propext, Classical.choice, Quot.sound]`.
- [`verify_mixed_rado.py`](verify_mixed_rado.py): exact-arithmetic (`fractions.Fraction`) certificate verifier checking 680 uniform bounds, 510 sharp thresholds, and 16 negative controls.
- [`HEADLINER_ENTRY.json`](HEADLINER_ENTRY.json): structured summary record.
- [`SHA256SUMS`](SHA256SUMS): integrity checksums.

## Reproduce

Requires Lean 4.36.0 (`lean`, `leanchecker`) and Python 3.10+ (standard library only).

```sh
sha256sum -c SHA256SUMS
lean -DwarningAsError=true -o MixedLinearReciprocalRado.olean MixedLinearReciprocalRado.lean
LEAN_PATH=. leanchecker -v MixedLinearReciprocalRado
LEAN_PATH=. leanchecker --fresh MixedLinearReciprocalRado
rm -f MixedLinearReciprocalRado.olean
python3 -I -B verify_mixed_rado.py
python3 -I -O -B verify_mixed_rado.py
python3 -I -B -W error verify_mixed_rado.py
```

All three Python invocations produce byte-identical output: `bounds 680 sharp 510 rejected 16`.
