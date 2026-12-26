# Connected Taletskii search at k = 4

This study tests the unweighted connected problem in [#354](https://github.com/Foundation-0/math0/pull/354) at [9f578e68](https://github.com/Foundation-0/math0/tree/9f578e68c4e0a492eeeb9e21f6b722c867882bd0/studies/taletskii-general-k-fugacity/connected_k4_lean). It is separate from that PR.

For a nonempty connected simple graph with n vertices and m edges, D counts subsets S such that every vertex outside S has at least four neighbors in S. Write i for the number of independent sets. We seek **m ≤ 2n and D > i**.

## A bound for every connected 5-regular graph except K₆

[The local certificate](REGULAR.md) gives Φ < 1 on this entire core class, including graphs with bridges. It interpolates between independent and dissociation sets and uses edge reversal to bound the logarithmic derivative. Run `python3 -I -B -W error regular.py` to verify every coefficient with standard-library integers. This computer-assisted argument is independent of the direct census. Mixed-degree cores remain open.

## Direct census

No such example occurred among **91,627,205** eligible graphs up to isomorphism through n = 11. All 350 ties were 4-regular. At n = 11 alone, 88,311,907 graphs qualified, with 265 ties. The best non-4-regular ratio there was 67/80. This is a finite computational result, conditional on the generator and implementation. The unrestricted question remains open here.

For the denser cores, we tested the stronger diagnostic Φ = 2^(2n−m) (D/i)². A violation on an over-budget graph would only be a lead. Excluding K₆ (which has Φ > 1) and 4-regular ties, no Φ > 1 occurred in these streams. In particular the n = 11 degree-4-through-6 stream contained 9,036,163 bridgeless graphs after those exclusions. Its maximum was 131²/(8·49²). The n = 12 degree bands {4,5} and {5,6} overlap at the 7,848 connected 5-regular graphs. The direct census **does not** cover the full mixed band at n = 12.

At n = 14 we checked all 3,459,383 connected 5-regular graphs, including one with a bridge. The maximum Φ was 981²/(128·127²), attained once. The last stream in `replay.sh` can instead be generated in two parts with `geng -cqd5D5 14 0/2` and `geng -cqd5D5 14 1/2`. Concatenate both graph6 streams before running `census`.

## Reproduction

Use GCC with unsigned 128-bit integers, Bash and nauty 2.8.9. From this directory run the following in a clean build location or set GENG to an existing executable.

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

The script compares all output rows to [census.tsv](census.tsv). It streams connected simple graphs up to isomorphism from `geng -c`. Orders 1–10 are unrestricted, order 11 uses m ≤ 22, then come separate degree-restricted streams as listed in [replay.sh](replay.sh). Do not add overlapping streams. The representative graph6 string can depend on the generator version.

Columns are n, input count, eligible count, eligible wins, 4-regular count, other eligible ties, core count, core Φ violations, all Φ violations, then the best eligible D/i, best Φ overall and best Φ on a core. For maxima we omit 4-regular graphs, and for Φ and cores also omit K₆. Core means bridgeless with degrees in {4,5,6}, after those exclusions. Each maximum is `graph6,m,D,i,multiplicity`, or a dash for an empty category.

[census.cpp](census.cpp) branches on including or excluding one vertex for independent sets. For D it enumerates the complement T of S. Each chosen v must have at most deg(v)−4 neighbors in T. The recursion starts with all vertices of degree at least four available. Adding v removes the remaining neighbors of each vertex that just reached its allowance, including v itself when saturated. This never removes a feasible extension because the counts only increase. Each feasible T is visited in increasing vertex order exactly once. Comparing scores uses integer cross-products throughout.

## Other checks

| Family | Scope | Replay instructions |
| --- | --- | --- |
| All connected 5-regular graphs except K₆ | Second implementation with explicit exterior vertices and a Bernstein basis | [Separate replay](REGULAR.md#separate-replay) |
| Arbitrary low-degree attachments | Each component induced by degree-at-least-four vertices has order at most nine. Maximum local Q was 9800/10201. | [Component counts](ATTACHMENTS.md) |
| Arbitrary trees with small end graphs | Each added terminal graph has at most ten vertices and one attachment edge. | [Bridge invariant](BRIDGES.md) |
| Cyclic assemblies of cut edges | Mixed rings of any length using the stated finite source classes, arbitrary 4-regular sources and cycles of length at least six. | [Transfer matrices](TRANSFER.md) |

These restrictions are separate sufficient conditions. The reductions to
finite computations are given in the linked notes. Their census portions
assume complete graph generation by nauty. Use `export PATH="$(dirname "$GENG"):$PATH"`
after the build above for the commands that invoke `geng` by name.
