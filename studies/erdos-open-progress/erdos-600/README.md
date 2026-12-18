# Erdős #600

Open. Let $e(n,r)$ be the least number of edges forcing some edge into $r$ triangles, in a graph on $n$ vertices where every edge already lies in at least one triangle. Equivalently $e(n,r)=F_r(n)+1$ where $F_r(n)$ is the maximum size of an $F_r$-admissible graph — every edge in between $1$ and $r-1$ triangles. The [problem](https://www.erdosproblems.com/600) asks two things for fixed $r\ge 2$: does $e(n,r+1)-e(n,r)\to\infty$ (Q1), and does $e(n,r+1)/e(n,r)\to 1$ (Q2). This work proves the $\limsup$ of the gap is infinite for every $r\ge 2$, pushes the $r=2$ gap to super-near-quadratic along a subsequence, shows Q2's relative gap cannot decay like $O(1/(\log n)^{1+\varepsilon})$, closes Q1 for any extremal family that is not almost regular, and builds an infinite family of connected regular graphs where adding any single edge breaks admissibility. The full $\lim=\infty$ remains open.

## What is proved

All five theorem groups below are formalised in [lean/Erdos600.lean](lean/Erdos600.lean) (Lean 4.37.1, pure `Init`, 1,602 lines) with zero `sorry`, zero `admit`, zero `native_decide`. Every `#print axioms` reports only `[propext, Classical.choice, Quot.sound]`.

**Twin-clone inequality.** Adding a non-adjacent twin of a maximum-degree vertex to an $F_r$-admissible graph on $m$ vertices gives an $F_{r+1}$-admissible graph on $m+1$ vertices, yielding $(m+2)F_r(m)\le mF_{r+1}(m+1)$ for all $r\ge 2$, $m\ge 1$ (`twinClone_F_bound`).

**Blowup inequalities.** Replacing each vertex by an independent set of size $k$ gives $k^2F_2(m)\le F_{k+1}(mk)$, in particular $4F_2(m)\le F_3(2m)$ (`k_blowup_F_bound`, `two_blowup_F_bound`). A weighted partial 2-blowup gives $m(m-1)F_3(n)\ge(n(n-1)-2(n-m))F_2(m)$ for $m\le n\le 2m$, strictly beating $GQ(2,2)$ at $n=15$ ($51>45$) and $GQ(2,4)$ at $n=27$ ($147>135$).

**Unbounded $\limsup$ and Q2 rate wall.** Combining the above with Ruzsa–Szemerédi ($n^{2-c/\sqrt{\log n}}\le F_2(n)\le F_r(n)=o(n^2)$): for every $r\ge 2$, $\limsup_{n\to\infty}(e(n,r+1)-e(n,r))/n^{1-\varepsilon}=\infty$ and the relative-gap series $\sum_n(e(n,r+1)-e(n,r))/(e(n,r)-1)$ diverges (`limsup_unbounded_general`). Along every dyadic ray, $\sup_j(e(2^jn_0,3)-e(2^jn_0,2))\ge 3F_2(n_0)$, ruling out $O(1/(\log n)^{1+\varepsilon})$ decay of Q2's relative gap (`dyadic_sup_ge_3F2`). For $r=2$, for every integer $q\ge 2$ and every $C,N_0$ there exists $n>N_0$ with $(e(n,3)-e(n,2))^q>C^q n^{2q-1}$, i.e. $\limsup(e(n,3)-e(n,2))/n^{2-\varepsilon}=\infty$ (`super_near_quadratic_r2`).

**Safe deletion and non-regular closure.** Deleting a vertex together with its booksize-1 edges inside its neighbourhood preserves $F_r$-admissibility (`safeDelete_admissible`). For extremal $G$ on $n+1$ vertices, $2(e(n+1,r+1)-e(n+1,r))\ge 2\Delta(G)-(r+1)\delta(G)-2r$, closing Q1 along any family with $\Delta(G_n)-\frac{r+1}{2}\delta(G_n)\to\infty$ (`nonregular_gap_bound`). For $r=2$ this gives $(n+1)F_2(n)\ge(n-2)F_2(n+1)$.

**Infinite regular obstruction to single-edge addition.** Let $W(3,2)\cong GQ(2,2)=\operatorname{srg}(15,6,1,3)$. For every $r\ge 2$ and $k\ge 1$, the graph $B_{r,k}=(W(3,2)^{\times k})^{(r-1)}$ on $15^k(r-1)$ vertices is $F_r$-admissible, regular of degree $(r-1)6^k$, diameter $\le 2$, and every non-edge has codegree $\ge 3(r-1)\ge r+1$ — so adding any single edge destroys $F_{r+1}$-admissibility (`B_rk_obstruction`). This refutes the single-edge-addition route raised on the [forum thread](https://www.erdosproblems.com/forum/thread/600) across all $r\ge 2$.

## What remains open

The full $\lim_{n\to\infty}(e(n,r+1)-e(n,r))=\infty$ (Q1 in its strong form). The obstruction is diagnosed precisely: any counterexample sequence must be almost regular ($\Delta\le\frac32\delta+O(1)$), must sit at a density peak of $\rho(n)=F_2(n)/\binom{n}{2}$ over its dyadic window, and must be single-edge saturated. Closing the gap requires either proving eventual monotonicity of the Ruzsa–Szemerédi density on dyadic windows, or a universal multi-edge surgery inside an arbitrary regular single-edge-saturated locally linear graph of diverging degree. Both are genuine open walls.

## Verification

Two zero-shared-code exact-arithmetic Python oracles. [oracle_erdos600_primary.py](oracle_erdos600_primary.py) uses bitmask representation with disjoint-pairs $GQ(2,2)$, exhaustive small-$n$ $F_r$, all 512 weighted 2-blowups of $K_3\square K_3$, and 5 adversarial negative controls. [oracle_erdos600_independent.py](oracle_erdos600_independent.py) uses exact integer adjacency matrices $A^2$, symplectic $W(3,2)$ over $\mathbb{F}_2^4$, the Kronecker identity $(A\otimes A)^2=A^2\otimes A^2$ on $n=225$, exact `Fraction` telescoping, and 3 independent negative controls. Both pass under `python3 -I -B`, `-I -O -B`, and `-I -B -W error` with identical output, zero bare `assert`s, zero floats, zero bytecode caches.

Lean: `lake build` returns 0 errors, 0 warnings. `leanchecker --fresh Erdos600` returns RC=0 (independent kernel replay from `Init`).

## Reproduction

```bash
export PYTHONDONTWRITEBYTECODE=1
cd lean && lake build
python3 -I -B ../oracle_erdos600_primary.py
python3 -I -B ../oracle_erdos600_independent.py
```
