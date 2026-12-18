# Cayley graphs on dihedral, $C_m\times C_2$ and binary groups

Write **good** for a vertex set containing no globally maximal clique of order at least two. An open neighbourhood is good, as is a good set of any induced subgraph. If a triangle-free spanning subgraph keeps an edge of every required clique, its independent sets are good. In particular, a partition into two triangle-free induced graphs suffices. Keep all internal edges and all globally lone edges (those lying in no triangle). Every triangle has an internal edge and no triangle survives.

The [Small Ramsey Numbers survey, revision 18, Tables Ia and IIa](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf) supplies the lower bounds used here. For orders through 90 put
`h = #{j : L_j <= n}` with `L = (1,3,6,9,14,18,23,28,36,40,47,53,60,67,74,82,92)`. We use 60 at index 13 conservatively. Thus H(n) ≤ h. Also H(128) ≤ 21 by R(3,22) ≥ 131. All degree cutoffs below use these upper targets.

## Dihedral groups through order 90

**Result.** The bound holds for every simple undirected Cayley graph on the dihedral group of order 2m and on C_m × C₂, for 2 ≤ m ≤ 45.

With rotations and reflections labelled by x and y in Z/m, respectively, an inverse-closed generating set specifies two identical layers of internal differences R = −R excluding zero and cross edges y−x in S for arbitrary S. The direct product is included by imposing S = −S. We allow disconnected graphs. If |R|+|S| ≥ h the neighbourhood bound applies. Otherwise put s = h−1−|R|. Multiplication by units on both layers allows reduction to one representative of each R orbit. Independently translating the second layer allows reduction of S up to translation.

Let T be the differences of R participating in internal triangles. For each fixed R the set of internal differences participating in mixed triangles is exactly U = R ∩ (S−S), on both sides. Every edge of such a difference lies in a mixed triangle. It suffices to consider reverse-closed U of size ≤ s(s−1).

The records in `certificates.txt.gz` use integer masks with bit x for residue x. The following rules explain the checks.

* T empty, marked `T`, gives two triangle-free layers.
* A one-layer witness `I` has h vertices. Every nontrivial maximal clique it contains in the layer must be a pair with difference in U. Such a pair extends across layers. Before U is specified no exception is allowed.
* `C` supplies a symmetric subset of R containing U. That subset and its complement in R both give triangle-free graphs. Keep the subset within each layer plus all globally lone edges. This hits every internal triangle by the complement condition, and every mixed triangle by U.
* In case `Q`, T ∪ {0} is a subgroup and U ⊆ T. Its cosets in each layer are cliques meeting every triangle in at most two parts. Apply the [clique-partition lemma](../proofs/REDUCTIONS.md#clique-partitions).
* `F` lists direct witnesses `W S X Y` of order h with X,Y the two layer masks. The checker uses Bron–Kerbosch inside the witnesses and requires an outside extender for each nontrivial maximal clique there. It verifies W coverage by counting translations containing zero without repetition and independently counting all S containing zero satisfying the cap and the exact difference constraint. Empty S is counted separately. It checks U coverage by binomial counts and R coverage by expanding unit orbits and comparing with the exact number of symmetric sets under the degree cutoff.

Across all orders there are **252,983,918,725,159,565,016** choices of (R,S), of which **29,678,865,769,906** are below the degree cutoff. These totals follow by summing 2^(m+⌊m/2⌋) and, respectively, the coefficients of degree below h in (1+z)^m (1+z²)^⌊(m−1)/2⌋ (1+z)^[m even]. These are labelled generator choices.

`summary.txt` records m, h, R orbits, T-empty cases, initial I cases, U patterns, C, Q, further I, F, W, unresolved. `verification.txt` records m, h, R orbits, expanded R count, W. The 193,275 R orbits account for 1,843,461 sparse R sets. There were 77,336 U patterns, of which 50,210 used C, 907 used Q, 19,053 used I and 7,166 used F. All 4,242,565 W rows passed.

## The binary group of order 128

**Result.** Every Cayley graph on V = F₂⁷ satisfies the bound.

Let D ⊆ V minus zero be the directions, d = |D| ≤ 20. Choose a hyperplane H minimizing a = |D ∩ H|. By averaging, a ≤ 63d/127 < 10. For every linear functional u on V, the sum of (−1)^u over D is at least 2a−d. Any linear functional on H has two extensions to V, and averaging their sums gives its sum over A = D ∩ H. Thus every such sum on A is at least 2a−20.

The rank r of A is at most six. Its span has 2^r vertices and splits H into 64/2^r identical components. Relabel a basis in A as the standard basis. The empty case is immediate. The independent checker `check_binary.py` considers every normalized A of size at most nine. If its layer is triangle-free we have two triangle-free halves. If any character sum is below 2a−20 we may discard it. If there is a good set of size at least 21·2^r/64 in its component, taking copies yields 21 good vertices. The checker verifies each displayed set by enumerating cliques and intersecting open neighbourhoods. Of 49,859 patterns, 9,476 are triangle-free, 38,686 fail the character test, 1,682 have witnesses, and 15 are exceptional.

For an exception r = 6, a = 8. The three directions on triangles are the nonzero vectors of a plane P. The remaining five directions Y sum to zero. By rank, any four of Y form a basis of a complementary space B. Thus the layer graph has K₄ fibres over B and five remaining directions, the Clebsch graph on B. **Every minimizing hyperplane must be exceptional** if the inequality fails.

No y in Y can lie on a global triangle. Otherwise its edges cease to be maximal pairs. In B the other four directions form a basis, whose parity classes each have eight vertices. In each of the four B cosets indexed by P take a parity class, choosing each parity twice. The resulting 32 vertices contain no full K₄ fibre and no edge in the other four directions. The only other possible internal maximal pairs have direction y and extend globally, a contradiction. Thus precisely three of the eight directions in every minimizing hyperplane occur on global triangles.

Now choose a nonzero functional on P and a functional on B taking value one on exactly four members of Y. There are 3·5 choices, since the sum relation is the only dependence on Y. The combined functional has sum −4 on A. Hence d = 20, and **both** its extensions have sum −4 on D. Their kernels are minimizing hyperplanes. Each contains just two directions of A, one from P and one from Y. Exactly one of these lies on global triangles. Each kernel therefore contains exactly two globally triangular directions outside H. The two extensions split all outside directions between their kernels, so exactly four outside directions are globally triangular.

For any nonzero x in P choose the functional on P vanishing on x. In each new kernel the three triangular directions sum to zero. Consequently the four outside triangular directions are paired under addition by x. This holds for every such x, so they form one P-coset. All globally triangular directions together are therefore the seven nonzero vectors of a three-dimensional subspace. Its cosets are disjoint cliques containing every triangle internally. Retain one edge in each coset plus every lone edge. The resulting triangle-free subgraph meets every required clique, finishing the proof.

## Files and replay

* `summary.txt` and `verification.txt` (columns described above) and the binary-group witnesses `binary.txt` (rows `rank, mask of A, witness mask`), with [binary-tally.txt](binary-tally.txt) the per-rank tally printed by `cubes.cpp` on standard error (columns: rank, sets enumerated, triangle-free, with a witness, no witness found, excluded by minimality).
* [check_binary.py](check_binary.py) is the independent checker for the binary group; it runs in [../replay.sh](../replay.sh) and reproduces [checked-binary.txt](checked-binary.txt).
* The dihedral certificate stream `certificates.txt` (98 MB uncompressed, 25 MB gzipped) is omitted. `bash ../regenerate.sh cayley` rebuilds it with [layers.cpp](layers.cpp), checks it against [../OMITTED.sha256](../OMITTED.sha256), runs [verify.cpp](verify.cpp) on it and compares with `verification.txt`, and reruns [cubes.cpp](cubes.cpp) against `binary.txt`. The log is [../logs/regenerate.txt](../logs/regenerate.txt).

These finite results give no general reduction to Cayley graphs.

## Smaller binary groups

The same bound holds at every binary order below 128. For $N=2^r$ with $1\le r\le 6$, the degree test lets us assume $d<H(N)$. The Ramsey bounds above give $d\le12$, and for $N\le16$ even $d\le4$. Choose a minimizing hyperplane as before. For $d>0$, its internal directions $A$ number strictly less than $d/2$ by averaging, hence at most five, or at most one if $N\le16$. Case $d=0$ is immediate.

Without a triangle inside this layer, use the two triangle-free layers. Otherwise there is a plane $P$ with its three nonzero vectors in $A$. We produce a functional on the hyperplane whose kernel meets $A$ only in directions lying on triangles, and contains no whole triangle of directions. Its kernel then gives $N/4$ good vertices. Indeed it contains no maximal pair of the layer and no triangle. This suffices at $N=32,64$ by $H(32)\le8$ and $H(64)\le13$.

If $A$ has two vectors outside $P$ summing into $P$, these form another triangle of directions with that sum. Every direction is now on a triangle. Choose a functional taking value one on the sum. It meets both planes nontrivially, and these are the only triples of distinct directions summing to zero since a triple with one outside vector is impossible. Otherwise the at most two outside vectors are independent modulo $P$. Give each value one and choose any nonzero functional on $P$, extending linearly to the whole hyperplane. This gives the required kernel. The trivial group also satisfies the inequality.
