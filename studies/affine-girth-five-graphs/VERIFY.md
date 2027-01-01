# How to check the graphs

Run these commands in the study directory. The graph checks use Python 3.10 or later, a C++17 compiler with the GNU standard library and no third-party Python packages. The proof uses Lean 4.37.1 and imports only Init.

```sh
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 LEAN_NUM_THREADS=1
sha256sum -c SHA256SUMS
python3 -I -B audit.py
```

The audit compiles the reconstruction and the independent walk counter with optimisation level 3. It uses a temporary directory inside the study. It reconstructs all 35 edge lists, checks their digests, decodes the formal graph inputs, checks the two controls in the construction note and compares the three graph readers. It also replays all AlphaEvolve derived comparator witnesses from the extracted source edges and checks the reported differences (including ties and losses).

## Formal statements

```sh
cd lean
lake build --wfail
lake env "$HOME/.local/bin/leanchecker" --fresh -v Girth
cd ..
```

The statements run from `N186.bound` through `N220.bound`. The statement `Witness graph n m` fixes the vertices to the integers from 0 to $n-1$. It proves that every entry is in range and each neighbour occurs once, that no vertex is adjacent to itself, and that the relation is symmetric. The sum of degrees equals $2m$.

Every row lists a degree, then pairs of bytes. A pair names a neighbour and the position of the return edge in its row. The checker requires that the return points back and that its position is unique. The audit converts these rows back to the canonical edge files and compares every byte.

For each start vertex $i$, a table labels every direct neighbour with $i$. Every two-edge path from $i$ through $j$ to $k$ with $k$ distinct from $i$ must instead label $k$ with $j$. A triangle would give two different labels, as would a four-cycle. Each graph also supplies five distinct vertices joined in a cycle.

The theorem `certify` proves that these checks imply the stated properties. The kernel evaluates the checks. The build prints an axiom report for this theorem and for every bound. The [build log](checks/build.log) and [fresh check](checks/fresh.log) record the results. The formal proof does not certify literature comparisons or the limits of the search.

## Independent readers

A file starts with the order and size. Each following line gives the smaller and larger endpoint of one edge, in lexicographic order. Numbers use decimal digits with one space between them. Every line ends in a single newline.

* `walks.cpp` squares the adjacency matrix to count common neighbours. In the absence of triangles and quadrangles, the trace of its fifth power counts each pentagon ten times.

* `layers.py` grows two layers from every vertex. A repeated discovery outside the root detects a forbidden cycle. Edges inside the second layer count pentagons through the root.

* `paths.py` takes the least vertex of each potential cycle and checks the paths between pairs of its neighbours. It counts each pentagon once.

The three programs share no graph code. Each reports order, size, girth, minimum degree, maximum degree and number of pentagons. [Counts](checks/counts.txt) gives one line per graph. The two scripts each run under `-I -B`, `-I -O -B` and `-I -B -W error`.

For every graph the audit closes a two-edge path and a three-edge path. It repeats both changes with a compensating deletion elsewhere. It also tries a duplicate edge, a loop, an invalid endpoint and a truncated file. All seven runs rejected all 280 cases. Five-cycles are allowed here. See the [audit log](checks/audit.log).

## Reconstruct the search

Each row of `masks.txt` starts with $n$, followed by 11 line masks and 11 point masks. Bit $b$ means label $b$ survived. The reconstruction visits the groups and their surviving labels in increasing order. Its four output columns give the order, edge count, gain over the best restrictions of full patterns, and gain over the fixed patterns.

```sh
mkdir rebuilt
g++ -O3 -std=c++17 replay.cpp -o rebuilt/replay
rebuilt/replay masks.txt rebuilt
g++ -O3 -std=c++17 search.cpp -o rebuilt/search
rebuilt/search > rebuilt/found.txt
cmp masks.txt rebuilt/found.txt
```

The optional search makes 300 passes per range. It uses 94,000 swap proposals per order from 176 to 193 and 80,000 from 194 to 220. Each range starts with seed 38973. Only the retained orders appear in the output. The [repeat run](checks/search.log) reproduced every mask here. Library implementations of shuffle and exponential functions can vary. Reconstruction from masks uses only integer operations.

## Compare adjacent orders

This optional check uses the four zip files listed under Goedgebeur and the archive under Pullagurla in [sources.json](sources.json). With those five files in a directory called `archives`, run the following from the study directory.

```sh
g++ -O3 -std=c++17 nearby.cpp -o nearby
python3 -I -B corpus.py archives/*.zip | ./nearby > compared.txt
cmp checks/nearby.txt compared.txt
```

Two old vertices can both neighbour a new vertex if they are at distance at least three. A set of pairwise compatible vertices is a clique in this compatibility graph. The search bounds its size by greedy colouring and branches on each possible last vertex. Deleting a vertex of minimum degree gives the best result in the other direction.

The [output](checks/nearby.txt) gives the order, input count, largest input size, best extension from the order below and best deletion from the order above. Zero in a result column means missing input. Some papers give only counts, so this test covers just the specified files.
