# The three held weights at order 180

[The order-180 inventory](https://github.com/waydelyle/weighing-matrices-order-180/blob/499e173c62e99017129baccd0a43702bf91bc7e0/README.md#summary-of-order-180-classification) listed weights 148, 160 and 164 as held for doubling from order 90. They are a separate category from the six reported gaps. Each of the following generators gives a direct construction, removing any dependence on order-90 existence. Use the ordering and four-block Goethals-Seidel array of [the other order-180 generators](../group/NOTES.md).

| Generator | Common row support size | Four row sums | Trials to hit | Compressed joins |
|---|---:|---|---:|---:|
| [148](n148_hits) | 37 | 5, 7, 7, 5 | 19,124 | 1 |
| [160](n160_hits) | 40 | 8, 4, 4, 8 | 4,078 | 1 |
| [164](n164_hits) | 41 | 3, 11, 3, 5 | 145,870 | 42 |

Specifically use index x+3y+9z on G = C₃ × C₃ × C₅. Each word has fibers (c,u,v,v,u) in the last coordinate. All u and v are signs. The common set of holes affects only c. For weight 148 omit c away from (0,0), for 160 omit it everywhere on the coordinate axes, and for 164 omit it on the axes except at the origin. The projected entries are 0, ±4 at a hole and ±1, ±3, ±5 elsewhere. [support180.cpp](support180.cpp) enumerates the compressed words and calls the shared exact lift. The accompanying [check.py](check.py) recomputes every group displacement, expands each array and checks the entire integer row Gram.

## Literature and order 90

Accessed 2026-12-29 UTC. Koukouvinos and Seberry give W(90,80) by [Lemma 10, part 6](https://documents.uow.edu.au/~jennie/WEB/WEB99/2circ-Wn.pdf#page=16) and [Table 6](https://documents.uow.edu.au/~jennie/WEB/WEB99/2circ-Wn.pdf#page=18). Thus W(180,160) was already known by tensoring with the order-two Hadamard. [Definition 1](https://documents.uow.edu.au/~jennie/WEB/WEB99/2circ-Wn.pdf#page=8) puts 74 and 82 in Y, and [Table 5](https://documents.uow.edu.au/~jennie/WEB/WEB99/2circ-Wn.pdf#page=17) leaves those order-90 two-circulant cases unresolved. The downloaded PDF has SHA-256 `fe520cc8ff358742fa60c5fda98cc12fb51cc1b33667740fea9ae85311782a49`. The [2012 update, Theorem 2 and Remark 3](https://documents.uow.edu.au/~jennie/WEB/WEB12/2012_02.pdf#page=3) includes W(90,85) and gives neither of these two weights at order 90. The [padding construction](../padding/NOTES.md) supplies 148 and 164 at order 180 from published inputs. They are classified as derived.

The separate [two-row search](pair.cpp) considered words on C₄₅ and G, with common automorphisms and at most 18 orbits. It matched integer fingerprints and would check the 45 exact correlations before accepting a match. [The log](pair_log) records weight, action tag, number of orbits, distinct lag orbits modulo sign off zero, row visits, stored fingerprints and hits. There were 36,896,553 row visits at 74 and 9,080,398 at 82, including repeats, with no hit. These misses give no nonexistence result.

## OBSTRUCTION for two reflected rows at weight 82

Take two ternary functions on G of combined support 82, invariant under reflection in the last coordinate after independent translations. Suppose all off-origin correlations sum to zero. The row sums have squares adding to 82, hence both are odd. Each row has an even number of holes. The total number of holes is eight.

For a pure last-coordinate shift t = 1 or 2 the involution z ↦ −z−t pairs equal summands except for a square. Replacing signs by +1 preserves the correlation modulo 4. Thus 90−16+Z(t) is zero modulo 4, where Z(t) counts overlapping holes in each row summed over rows. Each zero pattern in a fiber has form (a,b,c,c,b) in bits. Enumerating multisets of nonempty patterns of total size eight with both overlaps 2 modulo 4 gives just two possibilities for the fibers missing their center. Either none are missing it, or four are missing it with hole counts 1,1,1,3.

Project each row to its fiber sums on H = C₃ × C₃. Their correlations still add to zero at nonzero displacements. If no center is missing, each projected entry is odd. Along any direction the nine points split into three cycles of length three. Three odd numbers give a cyclic sum of pair products 3 modulo 4, so the combined correlation is 18 modulo 4, impossible.

In the remaining case let the two sets of missing centers be S and T in H. Their sizes are even. Reducing the projected equation modulo 2 shows that the total overlap of S and T with their respective translates is even for every nonzero displacement. Among the 126 four-subsets of H none has this property individually. Thus both sets have size two and their two points have the same difference up to sign. At the corresponding displacement the four cycles avoiding S and T contribute 12 modulo 4. In the two remaining cycles there are four even entries and two odd entries. Three of the evens are multiples of four, and the other is ±2. Those cycles therefore contribute 2 modulo 4, again impossible. The two finite enumerations are in `reflection_exclusion`. This only excludes the stated two-row family.

## Replay

Run from this directory.

```sh
python3 -I -B check.py
g++ -std=c++17 -O3 -march=native support180.cpp -o replay180
for w in 148 160 164
do
    ./replay180 "$w" > trial.txt
    cmp trial.txt "n${w}_hits"
done
g++ -std=c++17 -O3 -march=native pair.cpp -o replay90
./replay90 18 2> trials.txt
cmp trials.txt pair_log
```
