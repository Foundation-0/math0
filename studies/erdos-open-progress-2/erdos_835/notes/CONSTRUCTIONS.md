# Cyclic constructions at $k=16$

Both constructions here use the only transitive symmetry left by [SYMMETRY.md](SYMMETRY.md). Write the ground set as $M\cup F$ with moving points $M=\mathbb Z/17$ and fixed points $F=\{17,\dots,31\}$. Translation $x\mapsto x+1$ on $M$ fixes $F$ pointwise, and we require it to shift every colour by one: $c(B+1)=c(B)+1$. Every 16-set has a free translation orbit, so a full solution is a choice of one representative per orbit for colour 0 such that the 17 translates of this family cover every 15-set exactly once. As an exact-cover instance this has 601,080,390 candidate rows, 35,357,670 orbit constraints and 565,722,720 incidence constraints. It was **not** attempted. Everything below concerns partial domains.

Write $c_I(T)$ for the colour of $(F\setminus I)\cup T$, where $I\subseteq F$ is the set of omitted fixed sites and $T\subseteq M$ has $|T|=|I|+1$. Translate the labels so that $c_\varnothing(\{x\})=x$.

## 1. Derived systems and their join (5,474 blocks)

Fix $16-b$ sites of $F$ inside a block and delete them. For $b=2,3,4,5$ what remains is $M$ together with $b-1$ further fixed sites. On these $16+b$ points a cyclic colour-0 family must contain exactly one $b$-set from each translation orbit and cover each $(b-1)$-set exactly once; translating it produces the other 16 disjoint systems. This cyclic derived approach also appears in the [Bertram report](https://github.com/dennisonbertram/erdos-835-conjectural-resolution).

[`orbit_search.cpp`](../search/orbit_search.cpp) is an integer-only dancing-links Algorithm X. For extra local symmetry it can also impose invariance of colour 0 under multiplication by $3^{16/s}\bmod17$ on $M$, $s\in\{2,4,8,16\}$, with a specified permutation of the $b-1$ remaining fixed sites (its cycle lengths are the digits in the file names). A row is then a whole multiplier orbit of blocks; it is discarded if it repeats a constraint and otherwise covers whole orbits of constraints. These even-order symmetries are imposed **only on derived designs**, and a local design need not keep them in any full extension.

| Search | Outcome (all files in [`data/derived`](../data/derived)) |
|---|---|
| Plain cyclic, $b=2$ | Found: nine representatives, 9 nodes (`derived2.txt`). The checker expands all 153 edges on 18 points and verifies all 18 rainbow stars. |
| Plain cyclic, $b=3,4,5$ | Node budgets 1,000,000 / 300,000 / 300,000 reached; maximum depths 50 of 57, 137 of 285, 205 of 1,197 (`derived3-5.txt`). |
| Multiplier sweep with alternate site permutations | 32 runs (`a{b}_{s}_{cycles}.txt`): 1 found, 27 exhausted with no cover for that action, 4 budget-limited ($b=3$: $(1,11)$ at 3,000,000 nodes; $b=4$: $(2,21)$; $b=5$: $(2,22)$, $(4,4)$ at 300,000). |
| $b=3$, $s=2$, the two fixed sites interchanged | **Found** 57 representative triples in 33 multiplier bundles after 1,350 nodes (`a3_2_2.txt`). Independent expansion verifies all 969 triples on 19 points and all 171 rainbow two-point stars. |
| Lift of that triple system to $b=4$ | `ext3_cyclic.txt`: 3,933 rows, 1,425 columns, 4,000,000 nodes, depth 162. `ext3_reflect.txt`: 1,645 bundle rows, 744 columns, 4,000,000 nodes, depth 110. Neither decided whether the lift exists. |

A node budget is not an unsatisfiability certificate. "Exhausted" means no cover exists **under the imposed multiplier action** on that derived design.

**The outer layer.** Blocks with exactly two moving points omit one fixed site $i$. For each $i$, the moving pairs of colour 0 form a perfect matching on $M\setminus\{0\}$: at the star obtained by adjoining $x$ to $F\setminus\{i\}$, the block with one moving point $x$ already has colour $x$. Each matching must contain one edge of each undirected difference $1,\dots,8$, so that its translates partition the edges of $M$, and over the 15 sites the matchings must be pairwise disjoint because blocks with the same moving edge and different omitted sites are adjacent. This is an exact cover of 120 edges by 15 matchings drawn from 3,857 candidates. An unseeded cover (`outer.txt`) took 1,591 nodes. The two matchings prescribed by the verified triple system also extend to such a cover (`join.txt`, 166 nodes).

**The join.** Assign the other 13 fixed sites to the remaining matchings of `join.txt`. The triple system then colours every block containing those 13 sites, and adding complements gives a domain of
$$2\Bigl(17+15\binom{17}{2}+\binom{17}{3}\Bigr)=5{,}474$$
blocks on which the two constructions agree. [`check_local.py`](../checks/check_local.py) rebuilds the join from tuples of points, checks colours on the overlap and tests every adjacent pair in the domain through its common 15-set. Exactly 528 of the touched 15-set stars already carry all 17 colours; every other touched star has distinct colours. Its 30 negative controls delete or duplicate an edge in each of the 15 matchings of `outer.txt`.

## 2. A cyclic partial colouring with 43,384 blocks

This assignment starts afresh and is not claimed to extend the triple system of Section 1.

**Pairs.** Put $a_i(d)=c_i(\{0,d\})$. For each $d\ne0$ the 15 values $a_i(d)$ are distinct and avoid $0,d$. For each $i$ the 16 values $a_i(d)$ are distinct and nonzero. Since $a_i(-d)=a_i(d)-d$, the edges $\{-a_i(d),d-a_i(d)\}$, $d=1,\dots,8$, form a perfect matching of the 16 nonzero elements, and over all sites these matchings partition the 120 edges. This is the same matching structure as in Section 1, with the same 3,857 candidates.

**Triples.** [`extend_triples.py`](../search/extend_triples.py) starts from one compatible pair layer with a full table for $T_1=\{0,1,2\}$ ([`seed.txt`](../data/partial/seed.txt)) and adds one translation orbit of moving triples at a time. For a representative $T$ it assigns a colour to each of the 105 omitted pairs $\{i,j\}$, excluding the three colours already present at each site and conflicts with translates already coloured. The bounded search obtained 11 of the 40 orbits ([`triples.txt`](../data/partial/triples.txt)) and stopped with 29 absent. Taking all translates and complements gives
$$2\Bigl(17+15\binom{17}{2}+11\cdot17\binom{15}{2}\Bigr)=43{,}384$$
blocks, 2,552 of each colour. The unsuccessful extension attempts do not show that any omitted orbit is impossible, and there is no assignment on the layers with 4 through 13 moving points. The domain leaves 601,037,006 blocks uncoloured.

Two exact checkers with no shared code verify it:

* [`verify_stars.py`](../checks/verify_stars.py) expands bit masks by translation and indexes all 15-subsets of assigned blocks: 300,952 touched stars, 3,197 complete, no repeated colour.
* [`verify_tops.py`](../checks/verify_tops.py) enumerates sorted moving sets, decodes them by orbit lookup and indexes all containing 17-sets: the same 300,952 touched tops, 3,197 complete, no repeated colour, 2,552 blocks per colour.

Each rejects 30 deliberate collision mutations.

## 3. Additive tables are rare in cyclic colourings

For a direction $d\ne0$ let $T_d=\{0,d,2d\}$. Call its table *additive* if
$$c_{ij}(T_d)=h(z_i+z_j)\qquad(i\ne j)$$
for some permutation $h$ of the colours and weights $z_i\in\mathbb F_{17}$, both allowed to depend on the direction. Translates have the same property, so $d$ and $-d$ give the same test.

**Computational proposition.** In a translation-equivariant colouring at most one of the eight undirected directions has an additive table. The test uses only the pair layer and the tables in the two directions concerned, and makes no claim that a full colouring must use such formulas.

*Proof and enumeration.* Normalise one direction by dividing colours by $d$, and put $a=a_i(d)/d$, $b=a_i(2d)/d$. The three colours missing from row $i$ of the normalised table are $\{a,a+1,b\}$: they are the colours of the three blocks omitting only $i$ and containing two points of $T_d$, and they and the 14 row entries lie in one 17-set. The pairs through 0 in directions $\pm d$ and $\pm2d$ also give $\{a,a-1\}\cap\{b,b-2\}=\varnothing$.

If the table is additive, the weights are distinct (compare entries with a common third site), and they miss two field elements, which an affine change absorbed into $h$ normalises to $0,1$. The missing triples are then the images under $h$ of the 15 triples $E_z=\{z,z+1,2z\}$, $z=2,\dots,16$. In these the labels $0,1,2$ occur once each and all others three times, and the same holds for the actual missing colours because $a$ avoids $0,1$ and $b$ avoids $0,2$. So $h$ permutes $\{0,1,2\}$. In the order $a=2,\dots,16$ the pairs $\{a,a+1\}$ form the path $2,3,\dots,16,0$, whose preimage under $h$ is a path through 16 vertices using one pair from each $E_z$; its ordered endpoints are two of $0,1,2$. The involution $x\mapsto2-x$ maps $E_z$ to $E_{1-z}$, so one endpoint pair from each of three orbits suffices. The search in [`cyclic_restriction.py`](../checks/cyclic_restriction.py) finds 66, 34 and 34 paths for endpoints $(2,0),(0,1),(1,0)$, and imposing $b-a\notin\{-1,0,1,2\}$ leaves eight possible functions $a\mapsto b$.

For two directions, scale to $1$ and $r$ with $2\le r\le8$. For each of the $8^2$ pairs of functions, the script discards matchings violating either, groups the rest by $a_i(1)$, and searches exhaustively, with no budget, for one matching per group with no shared edge. For all seven ratios all 64 cases fail. The script then recomputes the single-direction cover and checks that it reproduces `seed.txt`.
