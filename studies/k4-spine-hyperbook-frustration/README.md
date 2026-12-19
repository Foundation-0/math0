# Exact Maximum Frustration of Mixed $K_4$-Spine Hyperbooks

Let $G_{m,n} = K_4 \vee (m K_1 \sqcup n K_2)$, obtained by gluing $m$ copies of $K_5$ and $n$ copies of $K_6$ along a common four-vertex complete spine $K_4$. For an edge signing $\sigma$, let $\ell(G_{m,n}, \sigma)$ be the minimum number of negative edges over all switching-equivalent signings, and $F(G_{m,n}) = \max_\sigma \ell(G_{m,n}, \sigma)$.

## Main Theorem

For every $m \ge 0$ and $n \ge 0$,

$$F(K_4 \vee (m K_1 \sqcup n K_2)) = \left\lfloor \frac{24 + 10m + 25n}{8} \right\rfloor - \mathbf{1}_{(m, n) \in \mathcal{E}},$$

where the exception set $\mathcal{E} \subset \mathbb{N}^2$ consists of exactly three infinite congruence families and five sporadic boundary points:

$$\mathcal{E} = \{(4t, 0) : t \ge 0\} \;\cup\; \{(0, 8t) : t \ge 1\} \;\cup\; \{(1, 8t + 7) : t \ge 0\} \;\cup\; \{(0, 2), (1, 6), (2, 5), (3, 2), (4, 8)\}.$$

In particular, for every $m \ge 5$ and $n \ge 1$, $F(G_{m,n}) = \lfloor(24 + 10m + 25n)/8\rfloor$ holds without exception.

Every signing also satisfies the defect inequality

$$8\,\ell(G_{m,n}, \sigma) + 3\,b(\sigma) \le 24 + 10m + 25n,$$

where $b(\sigma)$ counts paired $K_2$-pages that fail to form an all-negative-triangle twin pair with the spine; whenever $(24 + 10m + 25n) \bmod 8 < 3$ (in particular when $2m + n \equiv 0 \pmod 8$), any signing attaining the floor forces $b(\sigma) = 0$.

## Proof Architecture

1. **Averaging over eight normalised spine states (`upper`, `rigidity_mod8`):** Fixing vertex $3$ of $K_4$ to $+1$ leaves eight spine switch states $X = \mathbb{F}_2^3$. Optimising private pages independently yields mass $24$ on the spine (`spine`), $10$ on each $K_1$-page (`single`), and mass at most $25$ on each $K_2$-page—$25$ for twin-negative pages (`fine = 0`) and at most $22$ otherwise (`paired`).
2. **Constructive attainment for $m \ge 5, n \ge 1$ (`seeds`, `step`, `sharp`):** 64 explicit residue certificates on $[5, 12] \times [1, 8]$ combine with two uniform period-8 page extensions (`rows`), adding $+10$ per eight single pages and $+25$ per eight twin paired pages across every spine state.
3. **Mod-2 parity lock on $n = 0$ (`upper_n0_even`, `upper_n0_mod4`, `exact_n0_attains`):** Both `core s x` and `one u x` satisfy $f(x) \equiv f(0) + \mathrm{pop}(x) \pmod 2$. For $n = 0$ and even $m$, total cost splits into opposite parities across the four even-weight and four odd-weight states of $\mathbb{F}_2^3$, giving $8k + 4 \le 24 + 10m$ and forcing the $-1$ drop at every $m = 4t$.
4. **Distance-2 neighbourhood inversion identity (`n2_twin`, `n2_obstruction`, `upper_m0_mod8`, `upper_m1_mod8_7`, `upper_sporadic_*`):** Summing twin paired-page costs over $N_2(u) = \{x \in \mathbb{F}_2^3 : \mathrm{dist}(u, x) = 2\}$ obeys
   $$\sum_{x \in N_2(u)} B_{25}[v][x] = 9 + 3\delta_{u, v}.$$
   Whenever $b(\sigma) = 0$, this eliminates all paired-page multiplicities modulo $3$ and as a lower bound, immediately ruling out $(0, 8t)$ ($t \ge 1$), $(1, 8t + 7)$ ($t \ge 0$), and—after normalising $s \in \mathrm{Fin}\ 64$ to $\mathrm{Fin}\ 8$ by spine switching and sorting single pages—all five sporadic points $(0, 2), (1, 6), (2, 5), (3, 2), (4, 8)$.
5. **Complete boundary attainment (`boundarySeeds`, `complete_exact_frustration`):** 53 explicit boundary certificates cover $n = 0$ ($m \in [0, 7]$), $m \in [0, 4], n \in [1, 8]$, and the five post-sporadic lifts $(0, 10), (1, 14), (2, 13), (3, 10), (4, 16)$, closing all of $\mathbb{N}^2$ by period-8 induction.

## Exact Boundary Values ($m \in [0, 5], n \in [0, 10]$; `*` marks $\lfloor(24+10m+25n)/8\rfloor - 1$)

| $m \backslash n$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **0** | 2* | 6 | 8* | 12 | 15 | 18 | 21 | 24 | 27* | 31 | 34 |
| **1** | 4 | 7 | 10 | 13 | 16 | 19 | 22* | 25* | 29 | 32 | 35 |
| **2** | 5 | 8 | 11 | 14 | 18 | 20* | 24 | 27 | 30 | 33 | 36 |
| **3** | 6 | 9 | 12* | 16 | 19 | 22 | 25 | 28 | 31 | 34 | 38 |
| **4** | 7* | 11 | 14 | 17 | 20 | 23 | 26 | 29 | 32* | 36 | 39 |
| **5** | 9 | 12 | 15 | 18 | 21 | 24 | 28 | 31 | 34 | 37 | 40 |

All results here are derived independently; worldwide publication priority remains unconfirmed.

## Verification

```bash
# Lean 4.36.0 (Init-only, zero warnings, zero axiom dependencies, kernel replay)
mkdir -p build
lean -DwarningAsError=true --root=. -o build/K4SpineHyperbookFrustration.olean K4SpineHyperbookFrustration.lean
LEAN_PATH=build leanchecker -v K4SpineHyperbookFrustration
LEAN_PATH=build leanchecker --fresh K4SpineHyperbookFrustration

# Exact-integer Python oracle (three isolated execution modes)
python3 -I -B verify_k4_spine_hyperbook_frustration.py K4SpineHyperbookFrustration.lean
python3 -I -O -B verify_k4_spine_hyperbook_frustration.py K4SpineHyperbookFrustration.lean
python3 -I -B -W error verify_k4_spine_hyperbook_frustration.py K4SpineHyperbookFrustration.lean

# Checksums
sha256sum -c SHA256SUMS
```
