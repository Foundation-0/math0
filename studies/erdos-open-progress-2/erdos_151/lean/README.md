# Scope of the Lean verification

`Erdos151.lean` imports only `Init` and formalises the two deterministic selection lemmas behind the [diamond estimate](../proofs/DIAMONDS.md). It does not formalise the probabilistic counting, the asymptotics, or #151 itself.

A graph is a relation `E : V → V → Prop` on an arbitrary type; vertex sets are predicates; orders are labelings `V → Nat`.

* `Select E U key x y` is the edge-selection rule inside a vertex set `U` (a link): `xy` is an edge of `U`, and the `key`-least vertex `z` of `U` that is equal or adjacent to `x` or `y` is an endpoint or misses one of them.
* `edge_hit`: every clique `C ⊆ U` with at least two vertices that is maximal within `U` contains a selected edge. No injectivity of `key` is needed.
* `triple_hit`: for a symmetric loopless relation, an injective outer order and arbitrary per-vertex link keys, every maximal clique with at least three vertices contains a triple `v, x, y` with `v` before `x` and `y` and `xy` selected in the link of `v`.

From this directory (Lean 4.36.0, pinned in `lean-toolchain`; no Mathlib):

```sh
lake build
lean -DwarningAsError=true Erdos151.lean
lake env leanchecker --fresh Erdos151
```

`../replay.sh --lean` runs these and writes `build.log` and `leanchecker.log` (untracked scratch files, since the repository ignores `*.log`); the same output is the Lean section of [../logs/replay.txt](../logs/replay.txt). Both theorems depend only on `propext`, `Classical.choice` and `Quot.sound`; the file has no `sorry`, `admit` or custom axioms.
