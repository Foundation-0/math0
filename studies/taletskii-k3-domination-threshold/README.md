# Three is the sharp threshold for Taletskii's domination inequality

This study settles the remaining open integer case $k = 3$ of D. S. Taletskii's conjecture comparing dominating sets and independent sets, proves its exact equality characterization, and establishes the sharp threshold in both the uniform and vertex-varying settings.

## Main result

For a finite simple graph $G = (V, E)$, write $i(G)$ for the number of independent vertex sets (including the empty set). Given vertex demands $r : V \to \mathbb{N}$, write $D_r(G)$ for the number of subsets $D \subseteq V$ in which every $v \notin D$ has at least $r(v)$ neighbors in $D$, and write $D_k(G)$ when $r \equiv k$.

Set $t = 11/9$. For every finite simple graph $G$ and every demand function $0 \le r(v) \le 3$,

$$t^{\sum_v r(v)} D_r(G) \le t^{2|E|} i(G),$$

with strict inequality whenever some vertex satisfies $d(v) < r(v)$. When $2|E| \le \sum_v r(v)$, this yields $D_r(G) \le i(G)$, with equality if and only if $d(v) = r(v)$ at every vertex. At $k = 3$, equality holds precisely for cubic graphs.

Across all finite induced graphs, the universal uniform implication holds if and only if $k \le 3$, and the varying-demand implication holds if and only if $m \le 3$. For every $k \ge 4$, $K_{k+2} \sqcup K_2$ violates the inequality strictly.

## Rate optimality and fugacity extensions

Any valid exchange base $t$ for the varying-demand inequality must lie in $[(11/5)^{1/4}, (3/2)^{1/2}] \approx [1.2179, 1.2247]$, forced by $K_4$ with demand $(2, 2, 2, 2)$ ($D_r = 11, i = 5$) and $K_2$ with demand $(1, 3)$ ($D_r = 2, i = 3$).

Inside the allowance-1 induction proof, the binding lower edge is the positive root $r_{2,0} \approx 1.221912$ of $4t^4 - 3t^3 - 2t - 1 = 0$. Exact rational search certifies that $t = 11/9$ is the unique rational with denominator $q < 49$ inside $(r_{2,0}, \sqrt{3/2})$, and the unique rational with $q < 32$ inside $((11/5)^{1/4}, \sqrt{3/2})$.

Extending to hard-core fugacity polynomials $Z_F(G, r; \lambda)$ and $Z_I(G; \lambda)$ shows that low fugacity rescues higher demands ($k = 4$ certified through $\lambda = 13/100$, $k = 5$ through $\lambda = 1/50$).

Conversely, $k = 3$ sits near a high-fugacity phase wall: variable $r \le 3$ fails above $\lambda \approx 1.069983$ on $K_4(2,2,2,2) \sqcup 2K_2(1,3)$, and uniform $k = 3$ fails above $\lambda \approx 11.7275$ on $K_5 \sqcup 5\,\mathrm{subdiv}(K_{3,3})$.

For every graph with maximum degree $\Delta(G) \le k + 3$, the weighted counting lemma also gives the $k$-dependent set bound $s_k(G) \le (11/9)^{k|V|} i(G)$, including induced matchings $s_1(G) \le (11/9)^n i(G)$ when $\Delta(G) \le 4$.

## Attribution and novelty scope

D. S. Taletskii posed the conjecture in [arXiv:2305.01577](https://arxiv.org/pdf/2305.01577#page=14) and [Sbornik: Mathematics 214 (2023)](https://doi.org/10.4213/sm9870e), proving $k = 1, 2$. Muhammad Ahmad Jalil disproved $k \ge 4$ via $K_{k+2} \sqcup K_2$ in [taletskii-k-dominating-counterexamples](https://github.com/MuhammadAhmadJalil/taletskii-k-dominating-counterexamples).

Searches across arXiv, Sbornik, `Foundation-0/math0`, and `formal-conjectures` located no prior proof for $k = 3$. Priority is held conservatively as a candidate result pending external peer review, with no novelty claim over $k \in \{1, 2\}$ or the $k \ge 4$ counterexample family.

## Files

| File | Contents |
|---|---|
| `../../lean/Math0/TaletskiiDomination.lean` | Complete Lean 4 formalization (`Astra63`, Lean `v4.33.1`, Mathlib, 0 `sorry`, standard axioms only) |
| `PROOFS.md` | Full mathematical proof, minimal-order census notes, and formal declaration map |
| `NEIGHBOR_ANALYSIS.md` | Quartic rate sharpness, hard-core fugacity phase transitions, and neighbor graph families |
| `verify_theorem_oracle.py` | Exact `Fraction` certificate checks (`n <= 5` demands, `n <= 8` graph census, scalar margins) |
| `verify_taletskii_independent.py` | Zero-shared-code exact `int`/`Fraction` audit over all 13,598 graphs (`n <= 8`, OEIS `A000088`) and 37,925 demand vectors (`n <= 5`) |
| `verify_taletskii_neighbors.py` | Exact `Fraction` oracle for quartic sharpness, fugacity rescues/walls, and neighbor bounds |
| `SHA256SUMS` | SHA-256 digests of the study files |

## Running the checks

From the repository root, using the pinned Lean `v4.33.1` environment under `lean/`:

```bash
cd lean
lake env lean -DwarningAsError=true Math0/TaletskiiDomination.lean
lake env leanchecker --fresh Math0.TaletskiiDomination
```

From this folder, all three Python scripts use only the standard library, contain zero `assert` statements, and use exact integer and `Fraction` arithmetic:

```bash
for f in verify_theorem_oracle.py verify_taletskii_independent.py verify_taletskii_neighbors.py; do
  python3 -I -B "$f" && python3 -I -O -B "$f" && python3 -I -B -W error "$f"
done
sha256sum -c SHA256SUMS
```

## Limits

- The Lean module quantifies over finite induced subgraphs `S : Finset V` of `G : SimpleGraph V` (`V : Type`) with classical decidability and uses kernel `decide` on 15 rational pairs in `rate` plus three concrete finite witnesses.

- The Lean file expresses degree sum directly as $\sum_{v \in S} d_{G[S]}(v)$ rather than via Mathlib's `edgeFinset`.

- The minimal-order exclusion statements ($n \le 8$ uniform census) and the fugacity/neighbor extensions are certified by the exact Python scripts rather than replayed in Lean.
