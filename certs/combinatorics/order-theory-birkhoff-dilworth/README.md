# Finite poset and lattice certificates

This repository certifies 62 finite orders on 960 points in total. Each order
comes with a Hasse diagram, witnesses for both dualities and two partitions.
For 32 lattices it also records both operation tables and the map to ideals of
the join-irreducibles. The Boolean family tests use exact rational arithmetic.

## Reproduce the checks

Use Python 3.10 or later, Make, `sha256sum`, `cmp` and a C11 compiler with
target attributes, AddressSanitizer and UndefinedBehaviorSanitizer on Linux.
The Python programs use only the standard library.

```sh
make check
make bench
```

`make check` sets `OMP_NUM_THREADS=1`, checks [SHA256SUMS](SHA256SUMS),
regenerates every JSONL file under `build/` and compares the bytes. It runs
the Python checks under `-I -B`, `-I -O -B` and `-I -B -W error` and requires
identical reports. It then runs optimized and sanitized C builds with
`-std=c11 -Wall -Wextra -Werror -Wpedantic`. Use `make generate` to replace the
tracked data and hashes deliberately. `make clean` removes build products.

The producers and checkers share no project code. The checkers read the
records and reconstruct the mathematical objects from their definitions.
[export.py](export.py) only serializes inputs for the native reader.

## Orders and dual partitions

[orders.jsonl](data/orders.jsonl) uses zero-based indices into `labels`.
Bit $j$ of `up[i]` means $i \le j$. Bit $j$ of `covers[i]` means $i \prec j$.
Each record has the following two certificates.

| Quantity | Witness | Partition |
| --- | --- | --- |
| Width | `antichain` of size $w$ | `chains` with $w$ blocks |
| Height | `chain` of size $h$ | `levels` with $h$ blocks |

An antichain meets a chain in at most one point. Thus each partition bounds
the size of the opposite witness from above. Equality proves both optima.
The generator uses bipartite matching on strict comparisons for Dilworth and
longest paths for Mirsky. [verify_orders.py](verify_orders.py) checks all pairs
in each witness and block, disjointness, coverage and both zero gaps. Level
$i$ means a longest chain ending there has $i+1$ points, even for orders with
maximal chains of different lengths.

For example, the first record ($B_2$) has maximum antichain `[1,2]` and
chain partition `[[0,1,3],[2]]`. The maximum chain `[0,1,3]` meets each
level of `[[0],[1,2],[3]]` exactly once.

The checker verifies reflexivity, antisymmetry and transitivity. It tests
every strict interval for an interior point, then recovers the original
relation by traversing the supplied covers from each vertex. The 2,035 covers
recover all 6,870 ordered pairs including the diagonal.

| Family | Cases |
| --- | --- |
| Boolean and divisor lattices | $B_2$ through $B_6$, divisors of 12, 24, 30, 36, 60 |
| Chain products | Eight rectangles and three boxes of shapes $2×2×3$, $2×3×4$, $3×3×3$ |
| Young intervals | Partitions in $2×3$, $3×3$, $3×4$ rectangles and two intervals with nonempty lower endpoint |
| Free distributive lattices | Two and three generators without named constants, of sizes 4 and 18 |
| Obstructions | $M_3$, $N_5$, partitions of four points and subspaces of $\mathbb F_2^3$ |
| Crowns and standard examples | Two levels of size 3, 4, 5, 6, 8 or 12. Each lower point sees two cyclic neighbours in a crown and all but its partner in a standard example |
| Other orders | Nine alternating fences, five ordinal sums of equal antichains, two series-parallel orders and two irregular diagrams |

### When the Erdős–Szekeres bound is tight

The chain partition gives $|P| \le wh$. Equality holds in 24 records.
For a coordinatewise product $[a] × [b]$, put $m=\min(a,b)$. The shorter
side counts the parallel chains in a partition, and an antidiagonal has
$m$ points. A longest chain increases the coordinate sum by one per step,
so $h=a+b-1$. Consequently

$$wh-|P| = m(a+b-1)-ab = m(m-1).$$

Only one-dimensional rectangles attain equality. In `Grid2x2` the four
points have width 2 and height 3. For a tight example with both dimensions
large, `Layers8x8` orders eight antichains of eight points so that every
earlier layer lies below every later one. It has $64=8\cdot8$.

## Birkhoff representation and obstructions

For each lattice the checker certifies every meet as a greatest lower bound
and every join as a least upper bound. `irr` lists the indices with exactly one
lower cover. A bit in `ideals` or `phi` refers to a **position in this list**.
The producer forms unions of principal ideals. The checker tests all 6,725
candidate subsets across the 32 lattices for downward closure and finds 659
ideals.

For the 28 distributive lattices, $\Phi(x)=\{p\in\mathrm{Irr}(L):p\le x\}$
maps onto the complete ideal list exactly once. The checker confirms order
reflection, intersection for meet and union for join on all 12,203 ordered
pairs. All 469,695 ordered triples satisfy
$x\wedge(y\vee z)=(x\wedge y)\vee(x\wedge z)$.

The other four records have the following failure counts. The modular test
checks the implication with premise $x\le z$ on every ordered triple. The
last column counts pairs where $\Phi$ fails to preserve join.

| Lattice | Size | Irreducibles | Ideals | Distributive failures | Modular failures | Join failures |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $M_3$ | 5 | 3 | 8 | 6 | 0 | 6 |
| $N_5$ | 5 | 3 | 6 | 2 | 1 | 2 |
| $\Pi_4$ | 15 | 6 | 64 | 522 | 12 | 114 |
| $L(\mathbb F_2^3)$ | 16 | 7 | 128 | 588 | 0 | 140 |

In the diamond, $a\wedge(b\vee c)=a$ while
$(a\wedge b)\vee(a\wedge c)=0$. All 125 modular implications hold.
In the pentagon, $a<c$ and $a\vee(b\wedge c)=a$ while
$(a\vee b)\wedge c=c$.

Each `embedding.points` lists the bottom, $a,b,c$ and top of a closed
sublattice. The checker verifies both ambient operations on all 25 pairs.
The embedded diamonds have indices `[4,1,2,3,0]` in `Pi4` and `[0,1,2,3,4]`
in `F2^3`. Partition labels give canonical block numbers in first-occurrence
order. A subspace label is a mask over the eight binary vectors.

## Sperner and LYM

In [families.jsonl](data/families.jsonl), bit $s$ of `mask` selects the set
whose membership mask is $s$. `fraction` stores a reduced numerator and
denominator. `scaled` uses the least common multiple of all binomial
coefficients in row $n$ as its denominator.

| $n$ | Tested antichains | Inclusion-maximal | Mixed ranks | Maximum size |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 6 | 3 | 0 | 2 |
| 3 | 20 | 7 | 3 | 3 |
| 4 | 168 | 29 | 72 | 6 |
| 5 | 7,581 | 376 | 5,470 | 10 |
| 6 | 2,347 | 939 | 1,847 | 20 |

The enumeration is exhaustive through $B_5$. The checker independently
counts up-sets by splitting truth tables into two nested slices. The $B_6$
sample contains every layer, the empty family, each singleton, all 1,351
incomparable pairs and their greedy maximal extensions. Fifteen additional
families contain comparable sets and serve as controls.

[verify_families.py](verify_families.py) builds every maximal chain of
prefixes of a permutation. A $k$-set occurs on $k!(n-k)!$ such chains. The
chains hit by distinct members of an antichain are disjoint. Counting them
and checking the result with `fractions.Fraction` gives

$$\frac{|\mathcal A|}{\binom n{\lfloor n/2\rfloor}}
\le \sum_{A\in\mathcal A}\frac{1}{\binom n{|A|}} \le 1.$$

All 25 full layers have mass one. The seven middle layers attain the
size bound, counting the two middle layers separately for each odd $n$.
All 7,392 tested mixed-rank antichains have strictly smaller mass. For
example, mask 5186 in $B_4$ selects the singleton containing 1 and all
pairs from the other three coordinates. This maximal family has mass $3/4$.

The strictness for mixed ranks also follows from the chain argument. If
the mass is one, every permutation chain meets the family exactly once.
Swapping adjacent entries changes only one rank of the chain, so the rank
of the unique hit stays fixed. Adjacent swaps connect all permutations,
and every set occurs as a prefix. The family must be a full layer.

## Failure witnesses

[invalid.jsonl](data/invalid.jsonl) uses pairwise comparability in either
direction for the chain test. A reflexive two-cycle violates antisymmetry
and still has both equalities. A directed five-cycle with loops violates
transitivity. Its largest chain and antichain both have size 2, both minimum
partitions need 3 blocks and $5>2\cdot2$. Doubling one edge also violates
antisymmetry and preserves these gaps. Exhaustive subset and colouring
checks establish the optima on these three relations.

[drift.jsonl](data/drift.jsonl) records the binary32 word after rounding
the reciprocal and then each addition to nearest, ties to even. Both middle
layers of $B_5$ and the middle layer of $B_6$ sum to `0x3f800001` instead of
one. In $B_{17}$ the full rank-eight layer followed by the set of the first
nine elements has mass $24311/24310$ and sums to `0x3f7ffa37`, below one.
The producer uses binary32 packing. The checker reconstructs the bits with
integer division and rounding. Floating point plays no role in deciding LYM.

## Native verification and timing

The C reader accepts unsigned decimal fields from `build/input`. It
rechecks the order axioms, covers, witnesses, operation tables, irreducible
order and ideal lists. An order has at most 64 vertices. Lattices have at
most 12 join-irreducibles, which permits a full subset scan. The native
Boolean checks cover dimensions 2 through 6. With scale $L$ the largest
possible scaled sum is $(n+1)L \le 420$, within signed 64-bit arithmetic.

[scalar.c](native/scalar.c) implements the reference kernels.
[simd.c](native/simd.c) uses target attributes and runtime CPU feature
checks to run every supported implementation. Each engine must reproduce
every expected word, including nonzero failure masks.

| Kernel | Output |
| --- | --- |
| Closure | Reflexive transitive closure rows from covers |
| Antichain and chain | Vertices with a forbidden partner in the proposed block |
| Partition | Missing or repeated points, with all bits set for an empty block |
| Distributivity | One 64-bit mask per $(x,y)$, with bit $z$ marking a violation |
| Ideal | Missing predecessors |
| LYM | Scaled integer sum and the comparison with $L$ |

The operation tables have 64 byte entries per padded row. AVX2 uses byte
shuffles and AVX-512F uses 32-bit permutations. The other vector kernels
operate on four or eight 64-bit lanes.

The Python checkers reject 58 semantic mutations independently of hashes.
The native runs include 32,761 probes across the seven kernels. They cover
deleted edges, forbidden pairs, incomplete and overlapping partitions,
corrupted joins, nonideals and toggled empty-set membership. A separate
[test](test_native.py) injects 30 corruptions into the serialized stream
and requires a clean rejection for each one.

`make bench` verifies the inputs before timing the same batches, including
probes, on each supported engine. It reports median microseconds per sweep
over five calibrated samples and speedup relative to scalar. Parsing and
preparation of expected masks are outside the timed region. Automatic
loop vectorization is disabled for the benchmark build.

## License

[Apache-2.0](LICENSE)
