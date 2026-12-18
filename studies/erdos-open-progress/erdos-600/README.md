# Erdős #600

Open. Let $e(n,r)$ be the least number of edges forcing some edge into $r$ triangles, in a graph on $n$ vertices where every edge already lies in at least one triangle. Equivalently $e(n,r)=F_r(n)+1$ where $F_r(n)$ is the maximum size of an $F_r$-admissible graph — every edge in between $1$ and $r-1$ triangles. The [problem](https://www.erdosproblems.com/600) asks two things for fixed $r\ge 2$: does $e(n,r+1)-e(n,r)\to\infty$ (Q1), and does $e(n,r+1)/e(n,r)\to 1$ (Q2). This work proves (conditional on two classical extremal inputs, see below) that the additive gap $e(n,r+1)-e(n,r)$ is unbounded for every $r\ge 2$, pushes the $r=2$ gap to super-near-quadratic along a subsequence (same conditions), closes Q1 for any extremal family that is not almost regular, and builds an infinite family of connected regular graphs where adding any single edge breaks admissibility. Q2 is not resolved or constrained by a formalised result here. The full $\lim=\infty$ remains open.

## What is proved

All five theorem groups below are formalised in [lean/Erdos600.lean](lean/Erdos600.lean) (pure `Init`, 1,602 lines) with zero `sorry`, zero `admit`, zero `native_decide`. Every `#print axioms` reports only `[propext, Classical.choice, Quot.sound]` (the audit and the build run in CI, see `.github/workflows/erdos-open-progress-ci.yml`). **Three of the theorems are conditional**: `limsup_unbounded_general`, `dyadic_sup_ge_3F2` and `super_near_quadratic_r2` take their asymptotic inputs as explicit hypotheses (listed below); those hypotheses are *not* proved in the Lean file, so a clean `#print axioms` says nothing about them. The other theorems (twin-clone, blowups, safe deletion, `nonregular_gap_bound`, `B_rk_obstruction`) are unconditional.

**Twin-clone inequality.** Adding a non-adjacent twin of a maximum-degree vertex to an $F_r$-admissible graph on $m$ vertices gives an $F_{r+1}$-admissible graph on $m+1$ vertices, yielding $(m+2)F_r(m)\le mF_{r+1}(m+1)$ for all $r\ge 2$, $m\ge 1$ (`twinClone_F_bound`).

**Blowup inequalities.** Replacing each vertex by an independent set of size $k$ gives $k^2F_2(m)\le F_{k+1}(mk)$, in particular $4F_2(m)\le F_3(2m)$ (`k_blowup_F_bound`, `two_blowup_F_bound`). A weighted partial 2-blowup gives $m(m-1)F_3(n)\ge(n(n-1)-2(n-m))F_2(m)$ for $m\le n\le 2m$, strictly beating $GQ(2,2)$ at $n=15$ ($51>45$) and $GQ(2,4)$ at $n=27$ ($147>135$).

**Conditional unbounded additive gap and super-near-quadratic gap for $r=2$.** The three theorems in this group are conditional on the following hypotheses, which are taken as arguments in Lean and not proved there. They are consequences of two external results: the lower bound $F_2(n)\ge n^{2-c/\sqrt{\log n}}$ (Ruzsa–Szemerédi construction using Behrend's set) and the upper bound $F_r(n)=o(n^2)$ (Ruzsa–Szemerédi $(6,3)$-theorem / triangle removal), both for fixed $r$.

- `limsup_unbounded_general` (fixed $r\ge2$): hypotheses `h_superlin` ($F_r(n)>Bn$ for some $n\ge N$, every $B,N$) and `h_subquad` (for all $p,q,N>0$ some $M\ge N$ has $p\,F_r(M)<q\,M(M+1)$, i.e. $\liminf F_r(M)/M^2=0$). Conclusion: for every $C,N_0$ there is $n>N_0$ with $F_{r+1}(n)>F_r(n)+C$, i.e. the additive gap $e(n,r+1)-e(n,r)$ is unbounded. This is *only* an additive statement; it gives no growth rate and says nothing about the relative gap $(e(n,r+1)-e(n,r))/e(n,r)$.
- `dyadic_sup_ge_3F2` ($r=2$, ray $n_02^j$): hypothesis `h_subquad` (for all $p,q>0$ some $K$ has $p\,F_2(2^Kn_0)<q\,4^K$). Conclusion: $\sup_{j\ge1}\bigl(e(2^jn_0,3)-e(2^jn_0,2)\bigr)\ge 3F_2(n_0)$. This is additive. Because $e(2^jn_0,2)$ also grows with $j$, it does **not** bound the relative gap from below and does **not** rule out relative-gap decay such as $O(1/(\log n)^{1+\varepsilon})$ in Q2.
- `super_near_quadratic_r2` (fixed integer $q\ge2$): hypotheses `h_behrend` (for all $A,M$ some $m_0\ge M$ has $F_2(m_0^q)>A\,m_0^{2q-1}$) and `h_subquad` (the $F_2=o(n^2)$ input along the rays $2^{qB}n_0$). Conclusion: for all $C,N_0$ there is $n>N_0$ with $(F_3(n)-F_2(n))^q>C^qn^{2q-1}$, i.e. $e(n,3)-e(n,2)>C\,n^{2-1/q}$ for infinitely many $n$. In particular, under the same hypotheses, $\limsup (e(n,3)-e(n,2))/n^{1-\varepsilon}=\infty$ for $r=2$.

*Paper argument, not formalised in Lean.* For every fixed $r\ge2$ and $\varepsilon>0$, $\limsup_n (e(n,r+1)-e(n,r))/n^{1-\varepsilon}=\infty$ also follows from the formalised twin-clone inequality plus the two external inputs above. Write $b_m=F_r(m)/(m(m+1))$ and $g(m)=F_{r+1}(m)-F_r(m)$. The twin-clone inequality $(m+2)F_r(m)\le mF_{r+1}(m+1)$ gives $b_m\le b_{m+1}+g(m+1)/((m+1)(m+2))$. If $g(m)\le Cm^{1-\varepsilon}$ for all $m>N_0$, summing from $N$ to $M$ gives $b_N\le b_M+C\sum_{m>N}m^{-1-\varepsilon}$. Along a sequence $M\to\infty$ with $b_M\to0$ (the $o(n^2)$ input) this yields $b_N\le (C/\varepsilon)N^{-\varepsilon}$, hence $F_r(N)\le (2C/\varepsilon)N^{2-\varepsilon}$ for large $N$, contradicting $F_r(N)\ge F_2(N)\ge N^{2-c/\sqrt{\log N}}$.

*Not established here (neither in Lean nor as a worked argument):* divergence of the relative-gap series $\sum_n(e(n,r+1)-e(n,r))/(e(n,r)-1)$, and any lower bound on the relative gap, in particular any statement that Q2's relative gap cannot decay like $O(1/(\log n)^{1+\varepsilon})$. Such a statement would need a multiplicative step of the form $4F_2(m)\le F_2(2m)(1+\rho(2m))$ and convergence of the product $\prod_j(1+\rho(2^jn_0))$ along dyadic rays, which is not in the Lean file. Q2 is therefore open and untouched by the formalised results.

**Safe deletion and non-regular closure.** Deleting a vertex together with its booksize-1 edges inside its neighbourhood preserves $F_r$-admissibility (`safeDelete_admissible`). For extremal $G$ on $n+1$ vertices, $2(e(n+1,r+1)-e(n+1,r))\ge 2\Delta(G)-(r+1)\delta(G)-2r$, closing Q1 along any family with $\Delta(G_n)-\frac{r+1}{2}\delta(G_n)\to\infty$ (`nonregular_gap_bound`). For $r=2$ this gives $(n+1)F_2(n)\ge(n-2)F_2(n+1)$.

**Infinite regular obstruction to single-edge addition.** Let $W(3,2)\cong GQ(2,2)=\operatorname{srg}(15,6,1,3)$. For every $r\ge 2$ and $k\ge 1$, the graph $B_{r,k}=(W(3,2)^{\times k})^{(r-1)}$ on $15^k(r-1)$ vertices is $F_r$-admissible, regular of degree $(r-1)6^k$, diameter $\le 2$, and every non-edge has codegree $\ge 3(r-1)\ge r+1$ — so adding any single edge destroys $F_{r+1}$-admissibility (`B_rk_obstruction`). This refutes the single-edge-addition route raised on the [forum thread](https://www.erdosproblems.com/forum/thread/600) across all $r\ge 2$.

## What remains open

The full $\lim_{n\to\infty}(e(n,r+1)-e(n,r))=\infty$ (Q1 in its strong form). The obstruction is diagnosed precisely: any counterexample sequence must be almost regular ($\Delta\le\frac32\delta+O(1)$), must sit at a density peak of $\rho(n)=F_2(n)/\binom{n}{2}$ over its dyadic window, and must be single-edge saturated. Closing the gap requires either proving eventual monotonicity of the Ruzsa–Szemerédi density on dyadic windows, or a universal multi-edge surgery inside an arbitrary regular single-edge-saturated locally linear graph of diverging degree. Both are genuine open walls.

## Verification

Two zero-shared-code exact-arithmetic Python oracles. [oracle_erdos600_primary.py](oracle_erdos600_primary.py) uses bitmask representation with disjoint-pairs $GQ(2,2)$, exhaustive small-$n$ $F_r$, all 512 weighted 2-blowups of $K_3\square K_3$, and 5 adversarial negative controls. [oracle_erdos600_independent.py](oracle_erdos600_independent.py) uses exact integer adjacency matrices $A^2$, symplectic $W(3,2)$ over $\mathbb{F}_2^4$, the Kronecker identity $(A\otimes A)^2=A^2\otimes A^2$ on $n=225$, exact `Fraction` telescoping, and 3 independent negative controls. Both pass under `python3 -I -B`, `-I -O -B`, and `-I -B -W error` with identical output, zero bare `assert`s, zero floats, zero bytecode caches.

Lean: the author's local run (Lean 4.37.1) reported `lake build` with 0 errors and 0 warnings and `leanchecker --fresh Erdos600` with RC=0. The project is now pinned to Lean 4.36.0, the version used by the other studies and by CI, so the CI run on 4.36.0 is the replay that counts. The workflow `.github/workflows/erdos-open-progress-ci.yml` builds both projects on 4.36.0 from the SHA-256-checked release tarball, runs `leanchecker --fresh`, audits `#print axioms`, and runs the four oracles in the three `-I` modes.

## Reproduction

```bash
export PYTHONDONTWRITEBYTECODE=1
cd lean && lake build
python3 -I -B ../oracle_erdos600_primary.py
python3 -I -B ../oracle_erdos600_independent.py
```
