# Connected Taletskii search at k = 4

This study tests the unweighted connected problem in [#354](https://github.com/Foundation-0/math0/pull/354) at [9f578e68](https://github.com/Foundation-0/math0/tree/9f578e68c4e0a492eeeb9e21f6b722c867882bd0/studies/taletskii-general-k-fugacity/connected_k4_lean). It is separate from that PR.

For a nonempty connected simple graph with n vertices and m edges, D counts subsets S such that every vertex outside S has at least four neighbors in S. Write i for the number of independent sets. We seek **m ≤ 2n and D > i**.

**Result.** Any connected counterexample must have at least 14 vertices,
subject to the finite checks here. Through order 11 we counted all eligible
graphs up to isomorphism. For orders 12 and 13 a [component reduction](BOUNDARY.md)
and 418,873,391 additional attachment vectors suffice. Throughout this range
equality occurs exactly on 4-regular graphs. At any order a counterexample
must have a [connected component of size at least eleven](ATTACHMENTS.md)
in the subgraph induced by vertices of degree at least four.

These are author replays with
separate checks of the reported extremizers. There is no formal verification
or claim of independent acceptance.

The stronger diagnostic is Φ = 2^(2n−m) (D/i)². A value above one outside the budget would only be a lead. The unrestricted connected comparison remains open here.

## A bound for every connected 5-regular graph except K₆

[The local certificate](REGULAR.md) gives Φ < 1 on this entire core class, including graphs with bridges. It interpolates between independent and dissociation sets and uses edge reversal to bound the logarithmic derivative. Run `python3 -I -B -W error regular.py` to verify every coefficient with standard-library integers. This computer-assisted argument is independent of the direct census. The original budget excludes 5-regular graphs themselves. The relevance of this result comes from their role in the potential estimate.

Parallel [PR #356](https://github.com/Foundation-0/math0/pull/356) also reaches this 5-regular conclusion. That [certificate](https://github.com/Foundation-0/math0/blob/0ef9919d68edc2de08f2910982986a8e70cc99f4/studies/taletskii-k4-core/FIVE_REGULAR.md) uses enlarged neighborhoods in a dense case. This one uses ordinary closed neighborhoods and 34 reversal statistics. The quantity Q tested in [ATTACHMENTS.md](ATTACHMENTS.md) is the square of the ratio of the two sides in [its weighted inequality (*)](https://github.com/Foundation-0/math0/blob/0ef9919d68edc2de08f2910982986a8e70cc99f4/studies/taletskii-k4-core/REDUCTIONS.md).

## Direct census

No such example occurred among **91,627,205** eligible graphs up to isomorphism through n = 11. All 350 ties were 4-regular. At n = 11 alone, 88,311,907 graphs qualified, with 265 ties. The best non-4-regular ratio there was 67/80. This is a finite computational result, conditional on the generator and implementation. Orders 12 and 13 are handled separately in [the active-component search](BOUNDARY.md).

Excluding K₆ (which has Φ > 1) and 4-regular ties, no Φ > 1 occurred in these streams. In particular the n = 11 degree-4-through-6 stream contained 9,036,163 bridgeless graphs after those exclusions. Its maximum was 131²/(8·49²). The n = 12 degree bands {4,5} and {5,6} overlap at the 7,848 connected 5-regular graphs. The direct census **does not** cover the full mixed band at n = 12.

At n = 14 we checked all 3,459,383 connected 5-regular graphs, including one with a bridge. The maximum Φ was 981²/(128·127²), attained once. The last stream in `replay.sh` can instead be generated in two parts with `geng -cqd5D5 14 0/2` and `geng -cqd5D5 14 1/2`. Concatenate both graph6 streams before running `census`.

## Reproduction

Use Python 3.10+, GCC with unsigned 128-bit integers and Bash. From this directory, check the study files with `sha256sum -c SHA256SUMS`. Then `bash replay.sh quick` runs both 5-regular checkers, the bridge invariant, direct recounts of the census and boundary representatives and the exceptional transfer tests. It does not regenerate the graph streams.

For exhaustive reproduction use nauty 2.8.9. Set GENG to an existing executable or build it separately as follows.

```sh
study=$PWD
cd "$(mktemp -d)"
curl -fsSL https://pallini.di.uniroma1.it/nauty2_8_9.tar.gz -o nauty.tar.gz
echo 'c97ab42bf48796a86a598bce3e9269047ca2b32c14fc23e07208a244fe52c4ee  nauty.tar.gz' | sha256sum -c -
tar xzf nauty.tar.gz
cd nauty2_8_9
./configure && make geng
export GENG=$PWD/geng
cd "$study"
bash replay.sh
```

| Command | Coverage |
| --- | --- |
| `bash replay.sh census` (default) | Direct census and degree-restricted core streams |
| `bash replay.sh boundary` | Active components through nine plus the order 12–13 search |
| `bash replay.sh components` | Active components through ten with arbitrary low-degree attachments |
| `bash replay.sh bridges` | Rooted terminal graphs, direct frontier recounts and polytope |
| `bash replay.sh rings` | All finite source streams for mixed rings |
| `bash replay.sh all` | Quick checks and all streams |

The larger runs are CPU-intensive. [Parallel instructions for order ten](ATTACHMENTS.md#parallel-replay-at-order-ten) split the largest component run four ways. The census command compares all output rows to [census.tsv](census.tsv). It streams connected simple graphs up to isomorphism from `geng -c`. Orders 1–10 are unrestricted, order 11 uses m ≤ 22, then come separate degree-restricted streams as listed in [replay.sh](replay.sh). These streams overlap. The representative graph6 string can depend on the generator version.

Columns are n, input count, eligible count, eligible wins, 4-regular count, other eligible ties, core count, core Φ violations, all Φ violations, then the best eligible D/i, best Φ overall and best Φ on a core. For maxima we omit 4-regular graphs, and for Φ and cores also omit K₆. Core means bridgeless with degrees in {4,5,6}, after those exclusions. Each maximum is `graph6,m,D,i,multiplicity`, or a dash for an empty category.

The [shared enumerator](graph.hpp) used by [census.cpp](census.cpp) branches on including or excluding one vertex for independent sets. For D it enumerates the complement T of S. Each chosen v must have at most deg(v)−4 neighbors in T. The recursion starts with all vertices of degree at least four available. Adding v removes the remaining neighbors of each vertex that just reached its allowance, including v itself when saturated. This never removes a feasible extension because the counts only increase. Each feasible T is visited in increasing vertex order exactly once. Comparing scores uses integer cross-products throughout.

## Other checks

| Family | Scope | Replay instructions |
| --- | --- | --- |
| All connected 5-regular graphs except K₆ | Second implementation with explicit exterior vertices and a Bernstein basis | [Separate replay](REGULAR.md#separate-replay) |
| Arbitrary low-degree attachments | Each component induced by degree-at-least-four vertices has order at most ten. Maximum local Q was 9800/10201. | [Component counts](ATTACHMENTS.md) |
| Arbitrary trees with small end graphs | Each added terminal graph has at most ten vertices and one attachment edge. | [Bridge invariant](BRIDGES.md) |
| Cyclic assemblies of cut edges | Mixed rings of any length using the stated finite source classes, arbitrary 4-regular sources and cycles of length at least six. | [Transfer matrices](TRANSFER.md) |

These restrictions are separate sufficient conditions. The reductions to
finite computations are given in the linked notes. Their census portions
assume complete graph generation by nauty. Use `export PATH="$(dirname "$GENG"):$PATH"`
after the build above for the commands that invoke `geng` by name.
