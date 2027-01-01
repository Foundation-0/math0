# Mathematical Proofs and Mechanism Analysis

## 1. Definitions and fugacity polynomials

Let `G = (V, E)` be a finite simple graph restricted to a finite vertex set `S`, and write `d(v) = |N_G(v) cap S|` for the induced degree of `v`. For an allowance function `c : V -> N`, call `A subseteq S` `c`-good if every `v in A` has at most `c(v)` neighbors inside `A`.

For a vertex demand function `r : V -> N`, call `D subseteq S` `r`-dominating if every `v in S \ D` has at least `r(v)` neighbors inside `D`. Taking complements `A = S \ D` pairs `r`-dominating sets bijectively with `(d - r)`-good sets whenever `r(v) <= d(v)` for all `v in S`.

For rational fugacity `lam >= 0`, define the hard-core polynomials:

```text
Z_F(G, c, S; lam) = sum_{A c-good} lam^{|A|}
Z_I(G, S; lam)    = Z_F(G, 0, S; lam) = sum_{A independent} lam^{|A|}
Z_D(G, S, r; lam) = sum_{D r-dominating} lam^{|S \ D|}
```

At `lam = 1`, `Z_I(G, S; 1) = i(G[S])` and `Z_D(G, S, r; 1) = D_r(G[S])`. Weighting `Z_D` by `|S \ D|` aligns the complement bijection `D <-> S \ D` cleanly: when `r(v) <= d(v)` everywhere, `Z_D(G, S, r; lam) = Z_F(G, d - r, S; lam)`.

## 2. Universal independence bound and why the constant is 2

Set `b(lam) = (1 + lam^2 / (2 * (1 + lam)))^{-1}`.

### Theorem 1 (`GeneralTaletskii.hc_ind_lower_bound`)

For every finite simple graph `G[S]` and every `lam >= 0`:

```text
(1 + lam)^{|S|} * b(lam)^{sum_{v in S} d(v)} <= Z_I(G, S; lam).
```

**Proof sketch.** Induct on `|S|`. For `S = empty`, both sides equal `1`. Otherwise choose a minimum-degree vertex `v in S` with degree `d = d(v)`. Deleting `v` or taking `v` with its neighborhood removed gives `Z_I(S) = Z_I(S \ {v}) + lam * Z_I(S \ ({v} U N(v)))`.

Applying the inductive hypothesis to both terms reduces the step to proving `1 + lam * (1 + lam)^{-d} * b(lam)^{-(sum_{u in N(v)} d(u) - d)} >= (1 + lam) * b(lam)^{2d}`.

Since `v` has minimum degree, `d(u) >= d` for every neighbor `u`, and removing `v` plus `N(v)` deletes at least `d` edges. Bernoulli's inequality `(1 - lam/(1+lam))^d >= 1 - d*lam/(1+lam)` and `(1 + lam^2/(2(1+lam)))^{2d} >= 1 + d*lam^2/(1+lam)` close the step without case splits.

### Sharpness from the Mayer second-virial coefficient

For any finite simple graph `G = (V, E)`, expanding `Z_I(G; lam)` to second order in `lam` gives:

```text
Z_I(G; lam) = 1 + |V|*lam + (C(|V|, 2) - |E|)*lam^2 + O(lam^3)
log(Z_I(G; lam) / (1 + lam)^{|V|}) = -|E|*lam^2 + O(lam^3) = -(2|E|) * (lam^2 / 2) + O(lam^3).
```

Each edge forbids one pair from independent sets, contributing an exact Mayer second-virial penalty of `lam^2 / 2` per half-edge (per unit of `2|E|`). On `K_2`, there are no vertex triples, so `Z_I(K_2; lam) = 1 + 2*lam` attains this slope strictly as `lam -> 0+`. Replacing `2` by any constant `c > 2` breaks the inequality on `K_2` for small positive `lam`.

## 3. General-k weighted counting lemma and lower threshold

Fix `k >= 1` and set `t = (1 + lam^2 / (2 * (1 + lam)))^{k + 1}`.

### Theorem 2 (`GeneralTaletskii.hc_weighted_counting_lemma`, `hc_k_dependent_set_bound`)

For every finite graph `G[S]`, every allowance `c(v) <= k`, and every `0 <= lam <= 2 / ((k + 1)(k + 2))`:

```text
Z_F(G, c, S; lam) <= t^{sum_{v in S} c(v)} * Z_I(G, S; lam).
```

In particular, setting `c(v) = m <= k` gives the `m`-dependent set bound `Z_F(G, m, S; lam) <= t^{m|S|} Z_I(G, S; lam)`.

**Proof sketch.** Induct on `|S|`. If some vertex `x in S` has `c(x) = 0`, branch on whether `x in A`: `x` cannot be adjacent to any other vertex in `A`, so both `Z_F` and `Z_I` satisfy the same recursion `Z(S) = Z(S \ {x}) + lam * Z(S \ ({x} U N(x)))`, and monotonicity of `t^{sum c}` closes the step immediately.

If `c(v) >= 1` for every `v in S`, no allowance-1 branching is required. Every subset of `S` has weight at most `(1 + lam)^{|S|}`, while Theorem 1 gives `Z_I(S; lam) >= (1 + lam)^{|S|} * b(lam)^{2|E|}`. Checking the scalar edge-to-allowance exchange shows that `lam <= 2 / ((k + 1)(k + 2))` suffices to pay off every edge inside the base bound directly.

### Theorem 3 (`GeneralTaletskii.hc_demand_bound`, `hc_demand_comparison`, `hc_uniform_taletskii`)

For every `k >= 1`, every `0 <= r(v) <= k`, and every `0 < lam <= 2 / ((k + 1)(k + 2))`:

```text
t^{sum_{v in S} r(v)} * Z_D(G, S, r; lam) <= t^{sum_{v in S} d(v)} * Z_I(G, S; lam),
```

with strict inequality whenever some vertex has `d(v) < r(v)`. Consequently, whenever `2|E(G[S])| <= sum_{v in S} r(v)`, we have `Z_D(G, S, r; lam) <= Z_I(G, S; lam)`, with equality if and only if `d(v) = r(v)` for all `v in S` (for uniform `r = k`, if and only if `G[S]` is `k`-regular).

**Proof sketch.** Iteratively delete any vertex `v` with `d(v) < r(v)`. Every `r`-dominating set `D` must contain `v`, so `v` contributes factor `1` to `Z_D` while lowering neighbors' effective demands by `1`.

On the `Z_I` side, deleting `v` drops the polynomial by at least `1 + lam * (1 + lam)^{-d(v)}`. For `lam <= 2 / ((k + 1)(k + 2))`, restoration holds strictly for every `j < r(v) <= k`; once no deficient vertex remains, `Z_D = Z_F(G, d - r, S; lam)`, and Theorem 2 completes the bound.

## 4. Matching upper bound and exact phase law `lim k^2 * lam_c(k) = 2`

Define the uniform critical fugacity as the supremum of all positive $L$ such that the uniform-demand inequality holds for every eligible graph and every $0<\lambda\le L$. Define the varying-demand critical fugacity analogously over every eligible graph and every demand vector with entries between zero and $k$. Both require an entire initial interval; no monotonicity of the valid-fugacity set is assumed.

### Theorem 4 (`GeneralTaletskii.hc_upper_bound_counterexample`)

For every `k >= 4`, let `G_k* = k K_{k+2} U (k + 2) K_1`, which has `n = (k + 1)(k + 2)` vertices and exact average degree `2|E| / n = k`. At `lam = 2 / ((k - 1)(k - 2))`:

```text
Z_D(G_k*, k; lam) > Z_I(G_k*; lam).
```

**Proof sketch.** Both polynomials factor across connected components. On each `K_{k+2}`, every vertex has degree `k + 1`, so `c_v = 1`; the `1`-good sets are the empty set, singletons, and all `C(k + 2, 2)` pairs, giving `Z_D(K_{k+2}, k; lam) = 1 + (k + 2)*lam + C(k + 2, 2)*lam^2`, while `Z_I(K_{k+2}; lam) = 1 + (k + 2)*lam`. On each isolated vertex `K_1`, `Z_D(K_1, k; lam) = 1` and `Z_I(K_1; lam) = 1 + lam`.

The violation condition `(1 + (k + 2)*lam + C(k + 2, 2)*lam^2)^k > (1 + (k + 2)*lam)^k * (1 + lam)^{k+2}` reduces to checking the exact polynomial inequality `(1 + C(k + 2, 2)*lam^2 / (1 + (k + 2)*lam))^k > (1 + lam)^{k+2}`, verified algebraically in Lean for every `k >= 4`.

### Why the lower and upper bounds share the constant `2`

Inside `K_{k+2}`, each vertex has degree surplus `1`, and `Z_D` unlocks all `C(k + 2, 2)` edges excluded by `Z_I`. The logarithmic gain per unit of surplus is `C(k + 2, 2)*lam^2 / (k + 2) = ((k + 1) / 2)*lam^2`, matching the Mayer second-virial edge weight `lam^2 / 2` from Section 2. Meanwhile each `K_1` supplies `k` units of degree deficit at cost `log(1 + lam) = lam + O(lam^2)`, or `lam / k` per deficit unit.

Balancing surplus gain against deficit cost gives `((k + 1) / 2)*lam^2 = lam / k`, or `lam = 2 / (k(k + 1)) ~ 2 / k^2`. Combining Theorems 3 and 4 pins the uniform and varying critical fugacities inside:

```text
2 / ((k + 1)(k + 2)) <= lam_c^{var}(k) <= lam_c^{unif}(k) <= 2 / ((k - 1)(k - 2))   (k >= 4),
```

which establishes `lim_{k -> inf} k^2 * lam_c^{var}(k) = lim_{k -> inf} k^2 * lam_c^{unif}(k) = 2`.

## 5. Exact structural collapse from `m = 3` to `m >= 4` at `lam = 1`

In the unweighted `lam = 1` proof for `m = 3` (see Foundation-0/math0#352), the exchange base `t` must satisfy both a lower constraint from unit-allowance cliques and an upper constraint from deficient-vertex restoration.

- The `K_4` unit-allowance demand `(2, 2, 2, 2)` forces `t >= (11/5)^{1/4} ~ 1.217883`, and the allowance-1 branching quartic `4t^4 - 3t^3 - 2t - 1 = 0` (`r_{2,0} ~ 1.221912`) does not depend on `m` for any `m >= 2`.

- Restoring a vertex of degree `j = m - 2` (deficit `2`) yields the upper ceiling `t <= (1 + 2^{-(m - 2)})^{1/2}`.

### Theorem 5 (`GeneralTaletskii.restoration_ceiling_collapse_m3_to_m4`)

At `lam = 1`, `(11/5) < (3/2)^2`, whereas for every `m >= 4`, `(1 + 2^{-(m - 2)})^2 <= 25/16 < 11/5`.

The restoration ceiling decays exponentially toward `1` and crosses the fixed `K_4` floor cleanly between `m = 3` (feasible window `+0.002833` above `r_{2,0}`) and `m = 4` (negative gap `-0.103878`), blocking any fixed-base unweighted proof for `m >= 4`.

At `k = 4`, unweighted disconnected failures persist strictly below average degree `4`: `5 K_6 U 8 K_1` has `38` vertices, `75` edges (`2|E|/n = 75/19 < 4`), `D_4 = 22^5 = 5,153,632`, and `i = 7^5 * 2^8 = 4,302,592`.

## 6. Connected counterexamples across `k >= 6`, `k = 5`, and `k = 4`

### All `k >= 6` (`GeneralTaletskii.connectedCliquePendant_connected`, `connected_counterexample_k_ge_6`)

Take a clique `K_{k+2}` on `{0, ..., k + 1}` and attach a pendant edge `(k + 2, k + 3)` to vertex `0`. The graph is connected with `n = k + 4` vertices and `2|E| = (k + 2)(k + 1) + 4 = k^2 + 3k + 6`.

The average-degree condition `2|E| <= k(k + 4)` reduces to `k^2 + 3k + 6 <= k^2 + 4k`, which holds if and only if `k >= 6`. Direct enumeration gives `i = 3k + 8` and `D_k = (k^2 + 5k + 8) / 2`, so `D_k - i = (k^2 - k - 8) / 2 >= 11`. At `k = 6` (`n = 10`), this gives `D_6 = 37 > 26 = i` (margin `+11`).

### Connected `k = 5` (19-vertex witness, exact `2^19` verification)

At `k = 5`, `K_7` plus a pendant `K_2` misses average degree `5` by one edge (`46 > 45`). Replacing isolated `K_7` with a 2-block 6-regular ring `Ring(2*(K_7 - e))` keeps a per-surplus domination ratio of `1.1803`, which still beats connected star and caterpillar deficit costs.

Attaching a pendant star `K_{1,4}` (center joined to one vertex of `Ring(2*(K_7 - e))`, plus 4 leaves) creates a connected 19-vertex graph with `47` edges (`2|E| = 94 < 95 = 5 * 19`, average degree `94/19 < 5`). Exact brute-force enumeration over all `2^19 = 524,288` vertex subsets in `verify_taletskii_general_k.py` (Suite 4) gives:

```text
D_5(G_19) = 1,359 > 1,245 = i(G_19)   (margin +114).
```

### Connected `k = 4`: open connectivity-tax obstruction

At `k = 4`, an isolated `K_6` block has surplus `6`, `D_4 = 22`, and `i = 7`, giving per-surplus ratio `(22/7)^{1/6} ~ 1.2103`. A connected star `K_{1,4}` attached at one vertex supplies `12` units of deficit at ratio `(17/2)^{1/12} ~ 1.1952`. Isolated `K_6` beats `K_{1,4}` because `(22/7)^2 = 484/49 > 17/2`.

Wiring `K_6` into a connected graph imposes an exact connectivity tax:

- In the 12-vertex connected 5-regular ring `Ring(2*(K_6 - e))` (surplus `12`), exact enumeration gives `D_4 = 420` and `i = 57`, so the 12th-power ratio drops to `420/57 < 17/2` (rate `1.1811 < 1.1952`).

- In `2 K_6` joined by a single bridge edge (surplus `14`), exact enumeration gives `D_4 = 484` and `i = 48`, so `(484/48)^6 < (17/2)^7` (rate `1.1795 < 1.1952`).

Every tested modular connected surplus gadget at `k = 4` falls strictly below every tested connected deficit gadget (`>= 1.1952`). Determining whether any connected graph breaks `D_4 <= i` at average degree at most `4` remains an open problem.

## 7. Lean declaration map

| Lean declaration (`GeneralTaletskii.*`) | Mathematical statement |
|---|---|
| `hc_ind_lower_bound` | Universal hard-core independence lower bound with `hcBase lam = (1 + lam^2/(2(1+lam)))^{-1}` |
| `hc_weighted_counting_lemma` | General-`k` allowance bound `Z_F(c) <= t^{sum c} Z_I` for `0 <= lam <= 2/((k+1)(k+2))` |
| `hc_k_dependent_set_bound` | Uniform `m`-dependent set bound `Z_F(m) <= t^{m|S|} Z_I` |
| `hc_demand_bound` | Quantitative demand exchange inequality with strict gap when any `d(v) < r(v)` |
| `hc_demand_comparison` | `2|E| <= sum r => Z_D <= Z_I`, equality iff `d(v) = r(v)` everywhere |
| `hc_uniform_taletskii` | Uniform `k`-domination comparison, equality iff `k`-regular |
| `hc_upper_bound_counterexample` | `G_k* = k K_{k+2} U (k+2) K_1` violates `Z_D <= Z_I` at `lam = 2/((k-1)(k-2))` (`k >= 4`) |
| `connectedCliquePendant_connected` | `K_{k+2}` + pendant `K_2` is connected for all `k >= 1` |
| `connected_counterexample_k_ge_6` | `K_{k+2}` + pendant `K_2` violates `D_k <= i` at `avg <= k` for all `k >= 6` |
| `restoration_ceiling_collapse_m3_to_m4` | `11/5 < (3/2)^2` and `(1 + 2^{-(m-2)})^2 < 11/5` for all `m >= 4` |
