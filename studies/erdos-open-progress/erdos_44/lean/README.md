# Scope of the Lean verification

This development verifies the collision reduction and the local structure of
the conflict hypergraph. It does not settle the existence of a near-optimal
extension.

The file `Sidon44.lean` imports only `Init`. A set is represented by a
predicate on natural numbers. Equality of sums in a Sidon set entails
equality of the ordered representations up to a swap, allowing doubles.

* `union_iff` characterizes when two separated Sidon sets have Sidon union.
* `far_union_iff` specializes this to new marks strictly above twice the old cutoff.
* `mixed_pair_unique` proves the bound of one ordered new pair for two fixed distinct old marks.
* `increasing`, `output_unique` and `input_unique` show how each one-old
  conflict is ordered and which other conflicts can meet it. For a fixed
  old mark, a new mark occurs in at most one conflict as output and at
  most one conflict as input.
* `larger_uses_output` and `one_larger_neighbor` prove that for this same
  old mark each conflict meets at most one conflict with larger output.
  The short deduction that any simple cycle would violate this property
  at its least output is stated informally.

From this directory run

```sh
lake build
lake env leanchecker --fresh Sidon44
```

The module prints axiom dependencies for all eight theorems. The build and
checker transcripts are not committed; `bash ../replay.sh --lean` writes them to
`build.log` and `leanchecker.log`.
