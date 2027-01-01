# Mixed linear–reciprocal Rado numbers

Write $F(k, \ell) = f(L_k, U_\ell)$ for the least positive integer $n$ such that every red–blue colouring of $\{1, \dots, n\}$ contains either a red solution to
$$x_1 + \dots + x_k = y$$
or a blue solution to
$$\sum_{i=1}^{\ell} \frac{1}{x_i} = \frac{1}{y},$$
with repetitions allowed in both equations.

**Status.** Items 1 and 2 of the theorem below are formally verified by the Lean 4.36.0 kernel (`Mixed.progression`, `Mixed.near`, `Mixed.lower`) for all $k \ge 4$ and $\ell \ge k^2$, and are re-run by [CI](../../.github/workflows/mixed-linear-reciprocal-rado-ci.yml) together with an exact Python oracle on finite ranges. The prime-extension remark in the Mechanism section is Theorem 4.1 of the cited paper; here it is checked by the oracle on 128 pairs $(k, \ell)$ and is not a Lean theorem. Not peer reviewed; priority is subject to independent literature review.

**Theorem.** Assume $k \ge 4$ and $\ell \ge k^2$.
1. **Exact infinite progressions.** Whenever $1 \le t \le k - 2$ and $(kt + k - 1) \mid (k - 1)(\ell - t)$,
   $$F(k, \ell) = k\ell + k - 1.$$
   In particular, $F(k, 1 + (2k - 1)j) = k(1 + (2k - 1)j) + k - 1$ for every $j$ with $1 + (2k - 1)j \ge k^2$.
2. **Uniform additive bounds.** For odd $\ell$,
   $$k\ell + k - 1 \le F(k, \ell) \le k\ell + k,$$
   and for even $\ell$,
   $$k\ell + k - 1 \le F(k, \ell) \le k\ell + 2k.$$
   Hence $F(k, \ell) = k\ell + O(k)$ uniformly across $\ell \ge k^2$.

Gaiser and Zavhorodko, *Off-diagonal Rado numbers for equations with unit fractions* ([arXiv:2612.02949](https://arxiv.org/abs/2612.02949), version 1), prove the lower bound $F(k,\ell) \ge k\ell + k - 1$ for $k \le \ell$, with $F(k,\ell) \ge k\ell + k$ when $k\ell + k - 1$ is prime (their Theorem 4.1), and the upper bound $F(k,\ell) \le 3k\ell$ for $k \ge 4$ and all $\ell \ge k^2$ (their Theorem 4.4). The range $\ell \ge k^2$ above is the range of that proof. The exact values on the progressions in item 1 and the bounds $k\ell + k$ and $k\ell + 2k$ in item 2 are what this study proves; priority remains subject to independent literature review.

An earlier version of this study also compared with a reported eventual fixed-$k$ upper bound $(k+1)\ell$ from a Zenodo record (DOI `10.5281/zenodo.25029513`, whose tombstone gives the DOI as `...25029514`). That record has been removed by Zenodo (HTTP 410, "Record deleted", removal reason "spam", 2026-12-18), so its claim cannot be read or checked, and **this study makes no comparison with it**.

## Mechanism

The lower bound on $[1, k\ell + k - 2]$ colours $[1, k - 1] \cup [k\ell, k\ell + k - 2]$ red and $[k, k\ell - 1]$ blue. Any $k$-sum of red elements either lands inside $[k, k(k - 1)] \subset [k, k\ell - 1]$ or exceeds $k\ell + k - 2$, while every $\ell$-term reciprocal sum from $[k, k\ell - 1]$ strictly exceeds $\ell/(k\ell) = 1/k \ge 1/b$.

In the reverse direction, any avoiding colouring reaching $k\ell$ is rigid from the bottom up:

- **Initial segment forced red (`Mixed.initial`).** Reciprocal splitting (`Mixed.splitBan`) pairs $1/b$ against a centre $L + d$ and its two linear-sum neighbours $L$ and $L + 2d$. Iterating this forces $1, 2, \dots, k - 1$ red by strong induction.
- **Pivot and opposite-side blue bands (`Mixed.finish`).** With $1, \dots, k - 1$ red, $k = 1 + \dots + 1$ must be blue, so $\ell/(k\ell) = 1/k$ forces $k\ell$ red (`Mixed.center`). Because $(k - 1)$-term sums from $\{1, \dots, k - 1\}$ fill the entire interval $[k - 1, (k - 1)^2]$, every integer in $[k\ell - (k - 1)^2, k\ell - (k - 1)]$ and $[k\ell + (k - 1), \min(n, k\ell + (k - 1)^2)]$ is forced blue.
- **Two-denominator balance.** Matching $a$ copies of $L = k\ell - s$ and $\ell - a$ copies of $H = k\ell + q$ against $1/k$ yields
  $$\frac{a}{k\ell - s} + \frac{\ell - a}{k\ell + q} = \frac{1}{k} \iff k a (q + s) = q(k\ell - s).$$
  At $q = k - 1$, coprimality $\gcd(k, k - 1) = 1$ forces $k \mid s$, so $s = kt$ ($1 \le t \le k - 2$) and integrality of $a$ becomes $(kt + k - 1) \mid (k - 1)(\ell - t)$. Choosing $(t, q) = (1, k)$ for odd $\ell$ and $(t, q) = (2, 2k)$ for even $\ell$ gives $a = (\ell - t)/2 \in \mathbb{Z}$ unconditionally (`Mixed.near`).

*(Argued; Theorem 4.1 of Gaiser–Zavhorodko; not a Lean theorem here.)* When $p = k\ell + k - 1$ is prime, extending the canonical colouring by placing $p$ in blue still avoids $U_\ell$ (clearing denominators modulo $p$ rules out any use of $p$, while avoiding $p$ keeps $\sum 1/x_i > 1/k$), so $F(k, \ell) \ge k\ell + k$. Combined with the odd-$\ell$ upper bound, every odd $\ell \ge k^2$ with $k\ell + k - 1$ prime satisfies $F(k, \ell) = k\ell + k$, showing that the odd-$\ell$ upper bound cannot be lowered. The oracle checks the extension colouring exactly (no red $k$-sum, and no blue solution through $p$ by the $p$-adic denominator argument combined with the interval $[(\ell-m)/(k\ell-1), (\ell-m)/k]$) for the 128 pairs with $4 \le k \le 8$, odd or even $\ell \in [k^2, k^2+79]$ and $p$ prime, e.g. $(k,\ell) = (4,17)$, $p = 71$. Whether the even-$\ell$ upper bound $k\ell + 2k$ tightens to $k\ell + k$ remains open.

## Files

- [`MixedLinearReciprocalRado.lean`](MixedLinearReciprocalRado.lean): standalone `Init`-only Lean 4.36.0 proof (`Mixed.lower`, `Mixed.initial`, `Mixed.finish`, `Mixed.sharp`, `Mixed.near`, `Mixed.progression`), built with `lake build` (`-DwarningAsError=true` in `lakefile.toml`); [`VerifyAxioms.lean`](VerifyAxioms.lean) prints `#print axioms` for every theorem, the output is committed as [`axiom_audit.log`](axiom_audit.log) and diffed in CI. Axioms: at most `[propext, Classical.choice, Quot.sound]`; no `sorry`, `native_decide` or custom axiom.
- [`verify_mixed_rado.py`](verify_mixed_rado.py): exact-arithmetic (`fractions.Fraction`) certificate verifier checking 680 uniform bounds, 510 sharp thresholds, the prime-extension colouring for 128 pairs, and 18 negative controls.
- [`HEADLINER_ENTRY.json`](HEADLINER_ENTRY.json): structured summary record.
- [`SHA256SUMS`](SHA256SUMS): integrity checksums.

## Reproduce

Requires Lean 4.36.0 (`lake`, `lean`, `leanchecker`) and Python 3.10+ (standard library only). Note that `lean/lean-toolchain` at the repository root pins an older toolchain; this study has its own `lean-toolchain` (v4.36.0) and is built from this directory by [CI](../../.github/workflows/mixed-linear-reciprocal-rado-ci.yml) (Python 3.10, 3.12, 3.13).

```sh
sha256sum -c SHA256SUMS
lake build
lake env leanchecker --fresh MixedLinearReciprocalRado
lake env lean VerifyAxioms.lean | diff - axiom_audit.log
python3 -I -B verify_mixed_rado.py
python3 -I -O -B verify_mixed_rado.py
python3 -I -B -W error verify_mixed_rado.py
```

All three Python invocations produce byte-identical output (CI compares them): `bounds 680 sharp 510 prime-extension 128 rejected 18`.
