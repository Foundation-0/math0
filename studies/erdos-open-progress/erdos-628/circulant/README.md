# Odd-order circulants through order 43

**Finite theorem.** For each odd $11\le n\le43$, every simple undirected circulant on $\mathbb Z/n$ is six-colourable or contains two vertex-disjoint induced subgraphs of chromatic number at least four. These alternatives need not be exclusive. Together with the [even-order argument](../SYMMETRIC.md#what-a-general-obstruction-would-require), there is no $(4,4)$ counterexample among circulants through order 43, or at *any* even order.

For the remaining small odd orders $n\le9$, a noncomplete circulant misses some nonzero distance $d$ (apart from the trivial one-vertex case). In its complement the step $d$ gives $g=\gcd(n,d)$ cycles, each of odd length at least three. Match all but one vertex per cycle, assigning one colour per matched pair and per unmatched vertex in the original graph. This takes $(n+g)/2\le2n/3\le6$ colours. Complete graphs are inadmissible.

For the census the bit $d-1$ denotes distance $d$, $1\le d\le\lfloor n/2\rfloor$. Every one of the **4,194,272 labelled distance sets** at the 17 odd orders is covered. This is not a count up to graph isomorphism. Exactly **221,591** are four-clique-free. The finite proof uses three sorts of evidence:

- Six distances realised by a four-clique, not necessarily distinct, certify a split on every supermask by the reflection argument. Translating one clique vertex to zero suffices to find all such masks.
- A `C` row gives a six-colouring. Its mask consists of *all* distances not realised by any pair of like-coloured vertices. The row proves six-colourability on every submask.
- A `W` row gives a support mask and a set $W$ disjoint from $-W$. Exact rejection of a three-colouring on that support certifies two disjoint reflected copies on every supermask. The witness vertices need not be a consecutive interval. A failure to find a witness is never accepted as evidence of nonsplitting.

The frozen `n11.cert` through `n43.cert` contain 4,346 colour rows and 958 reflection rows. `search.py` constructs covers; its short colouring budget selects which proof to try next, not which graphs to discard. The replay uses no budget as a colouring verdict and does not trust the generator's counts.

**An eligible graph, not a counterexample.** On $\mathbb Z/29$ take distances $\{3,6,7,11,13,14\}$. Both oracles give $\chi=7,\ \omega=3$. One seven-colouring has classes

```
{0,5,9,17}     {3,4,8,12,13}   {2,6,7,11}      {1,20,21,25}
{10,14,15,19}  {18,22,23,27}    {16,24,26,28}
```

The set $W=\{6,8,10,12,14,20,22,24,26,28\}$ is not three-colourable even on support mask `13408`, a submask of the graph's `13412`. Its negative consists of odd residues disjoint from it; $W$ and $-W$ give the split. This is why testing just one half-interval and recording failure would have been wrong. This graph passes the required chromatic and clique hypotheses; the explicit split is what eliminates it.

## Verification

`oracle_a.py` and `oracle_b.py` share no project code. They read the same certificates and independently derive graph edges, clique supports, chromatic decisions, and coverage. A closes the two directions of the Boolean lattice with bit operations and checks non-colourability by backtracking on vertex colours. B builds clique supports from the four clockwise gaps, visits four-clique-free distance sets by increasing generators, and checks non-colourability by exact covers with independent sets. They also verify the order-29 example and independently test the two Schrijver embeddings on 60 parameter triples ($2\le r\le5$, $2\le s\le t\le6$); those finite tests are not the argument for arbitrary rank.

Run `bash replay.sh` from the problem directory. It compares the two complete outputs and the negative-control results in isolated normal, optimised, and warnings-as-errors Python, all with `-B`. The negative controls corrupt real input files in memory, including removal of an essential cone, a monochromatic edge, a reflected collision and a three-colourable proposed witness. No compiled helper, worker pool, or solver daemon is used; each replay interpreter runs synchronously under `timeout -k 5`. To regenerate a particular certificate, e.g. at order 29, delete `n29.cert` and run `timeout -k 5 480 python3 -I -B search.py 29` here; the script refuses to overwrite a certificate that differs. Neither a timeout nor an uncovered mask is a proof.

The [replay transcript](../logs/replay.txt) exited zero. Both readers agreed on each of the 17 order counts, the eligible example and the packing tests in **3/3 modes**. Both rejected **38/38 distinct corruptions**; the source and directory audit found zero core floats, bare assertions, or bytecode artifacts. Independent agreement refers to these finite results only.

There is no unrestricted proof, no certified nonsplitting graph, and no Lean formalization of a full resolution. Representing an arbitrary graph *inside* a Kneser graph would go in the wrong direction: the two shorter Schrijver copies must be present in the graph being split, not just in a host. The finite search leaves odd circulants of order 45 and above untreated unless a structural argument already supplies a split. It does not enumerate general seven-chromatic graphs even below order 43.
