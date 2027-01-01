# General-k Hard-Core Fugacity Law and Connected Counterexamples for Taletskii's Inequality

This study extends Taletskii's inequality between `k`-dominating sets and independent sets to all integer thresholds `k >= 1` under a hard-core vertex weight (fugacity) `lam > 0`. It proves the exact asymptotic threshold `lim_{k -> inf} k^2 * lam_c(k) = 2` in Lean 4, explains why the unweighted `lam = 1` proof breaks between `k = 3` and `k = 4`, and settles connected counterexamples for all `k >= 5`.

## Plain-language summary

In a finite simple graph `G = (V, E)`, an independent set contains no two adjacent vertices, and a `k`-dominating set `D` forces every vertex outside `D` to have at least `k` neighbors inside `D`. Weighting independent sets `A` by `lam^{|A|}` and dominating sets `D` by `lam^{|V \ D|}` turns the unweighted counts `i(G)` and `D_k(G)` into the hard-core independence polynomial `Z_I(G; lam)` and the `k`-domination polynomial `Z_D(G, k; lam)`.

At `lam = 1`, `D_k(G) <= i(G)` holds for all graphs with average degree at most `k` when `k <= 3` and fails for all `k >= 4`. Lowering `lam` restores the inequality for every `k >= 1`, and the critical fugacity `lam_c(k)` drops at the exact quadratic rate `2 / k^2`.

## Main results

- **Universal lower bound (`GeneralTaletskii.hc_uniform_taletskii`, `hc_demand_comparison`):** For every `k >= 1`, every finite graph `G`, every vertex demand `0 <= r(v) <= k` with `2|E| <= sum_v r(v)`, and every `0 < lam <= 2 / ((k + 1)(k + 2))`, we have `Z_D(G, r; lam) <= Z_I(G; lam)`, with equality if and only if `d(v) = r(v)` at every vertex.

- **Matching upper bound (`GeneralTaletskii.hc_upper_bound_counterexample`):** For every `k >= 4`, the disconnected graph `G_k* = k K_{k+2} U (k + 2) K_1` has exact average degree `k` and satisfies `Z_D(G_k*, k; lam) > Z_I(G_k*; lam)` at `lam = 2 / ((k - 1)(k - 2))`. Together with the lower bound, `lim_{k -> inf} k^2 * lam_c(k) = 2` for both uniform and vertex-varying demands.

- **Structural collapse at `lam = 1` (`GeneralTaletskii.restoration_ceiling_collapse_m3_to_m4`):** The `K_4` unit-allowance lower edge `(11/5)^{1/4}` stays below the `m = 3` restoration ceiling `(3/2)^{1/2}`, while for every `m >= 4` the restoration ceiling `(1 + 2^{-(m-2)})^{1/2}` drops strictly below `(11/5)^{1/4}`.

- **Connected counterexamples for `k >= 6` (`GeneralTaletskii.connected_counterexample_k_ge_6`):** Attaching a pendant `K_2` to one vertex of `K_{k+2}` yields a connected `(k + 4)`-vertex graph with `2|E| = k^2 + 3k + 6 <= k(k + 4)`, `i = 3k + 8`, and `D_k = (k^2 + 5k + 8) / 2 > i`.

- **Connected counterexample for `k = 5` (exact Python brute force):** Joining a 2-block 6-regular ring `Ring(2*(K_7 - e))` to a pendant star `K_{1,4}` gives a connected 19-vertex graph with `47` edges (`2|E| = 94 < 95`), `D_5 = 1,359`, and `i = 1,245`, verified over all `2^19 = 524,288` subsets.

- **Connected `k = 4` remains open:** Disconnected counterexamples exist strictly below average degree `4`, such as `5 K_6 U 8 K_1` (`38` vertices, average degree `75/19`, `D_4 = 5,153,632 > 4,302,592 = i`). Wiring `K_6` blocks into a connected 5-regular ring or bridged pair drops the per-surplus domination gain below the connected deficit cost of `K_{1,4}`, leaving connected `k = 4` open. The companion [Math0 #361](https://github.com/Foundation-0/math0/pull/361) proves the potential bound for connected `{4,5,6}`-degree graphs other than `K_6`, while [#363](https://github.com/Foundation-0/math0/pull/363) refutes that potential bound on all connected graphs (a degree-`{1,4}` example); neither closes the original connected inequality. See [the conditional Lean obstructions](connected_k4_lean/CONNECTED_K4_LEAN_FINDINGS.md).

## Files

| File | Role |
|---|---|
| `GeneralTaletskiiFugacity.lean` | Lean `v4.33.1` + Mathlib formalization (`10` main theorems, `0` `sorry`, `0` `native_decide`, `0` `decide +kernel`, standard axioms only) |
| `PROOFS.md` | Mathematical exposition, Mayer second-virial analysis of the constant `2`, connected `k = 5` construction, and `k = 4` rate obstruction |
| `verify_taletskii_general_k.py` | Standalone exact `int`/`Fraction` verifier (`7` verification suites + `6` planted-fault checks, zero floating-point operations) |
| `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` | Pinned Lean `v4.33.1` and Mathlib `v4.33.1` build metadata |
| `lean_axioms.out` | Captured `#print axioms` output for all `10` headline theorems |
| `SHA256SUMS` | File integrity manifest |

## Prior work and scope

D. S. Taletskii posed the conjecture in [arXiv:2305.01577](https://arxiv.org/abs/2305.01577) and [Sbornik: Mathematics 214 (2023)](https://doi.org/10.4213/sm9870e), proving `k = 1, 2`. M. A. Jalil's [taletskii-k-dominating-counterexamples](https://github.com/MuhammadAhmadJalil/taletskii-k-dominating-counterexamples) gave `K_{k+2} U K_2` (`k >= 4`) and a 10-vertex connected witness at `k = 6`.

The `k = 3` case at `lam = 1` and finite numerical low-fugacity examples at `m = 4, 5` were formalized separately in Foundation-0/math0#352. This study is independent of that branch and leaves its files untouched.

## Reproduction

Run the exact Python verifier in three isolated modes:

```bash
python3 -I -B verify_taletskii_general_k.py
python3 -I -O -B verify_taletskii_general_k.py
python3 -I -B -W error verify_taletskii_general_k.py
```

Build and kernel-check the Lean formalization with Lean `v4.33.1`:

```bash
lake build GeneralTaletskiiFugacity
lake env leanchecker --fresh GeneralTaletskiiFugacity
```

Verify file checksums:

```bash
sha256sum -c SHA256SUMS
```
