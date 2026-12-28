# What survives a change of problem?

The [mathematics directory](https://jacobbudnitz.com/mathematics) lists 626 results in 104 fields. This catalogue gives each a source, a mathematical claim, a proof operation and the author's verification label. Five independent checks test the constructions most relevant to incidence and coding theory.

The distinction between pairs and triples matters twice. Two sets can have identical difference counts and disagree on arithmetic progressions. Those same counts suffice for commuting parity checks. A separate question remains about which vectors those checks leave undetected.

## Coverage

The directory's individual pages load a [shared proof reader](https://jacobbudnitz.com/math-proof.html). The 626 directory identifiers match its 626 sections one to one. Every result has a route. There are 617 paper links and nine results presented in the reader itself. The snapshot began on 27 December 2026, US Central time.

| Public target | Distinct addresses | Outcome |
| --- | ---: | --- |
| Direct directory links, including navigation and styles | 661 | All returned 200 |
| Archive host at all depths | 2,783 | 2,778 returned 200, five returned 404 |
| Repository host links | 121 | All returned 200 |
| Entire collection, including the above | 4,256 | 4,098 returned 200, including one empty body |

The collector followed page links and source, paper and verification attributes. It resolved relative references, removed fragments and visited each address once in the traversal. It also read manuscript link annotations, source bibliographies and further archive pages. The home page and third-party destinations were endpoints. Transport errors received a limited retry.

The [link ledger](data/portal/links.jsonl) records status, size, checksum and redirect. It omits one temporary signed query. The 158 other outcomes include 55 unavailable responses, 50 refusals, 16 withdrawals, 13 missing pages, 13 transport failures, eight accepted requests, two transformed responses and one server error. An HTTP status alone cannot verify a paper. No login or challenge solving was used.

The [repository inventory](data/portal/repository.json) lists 1,738 files in the public record at tree `2dcff3af4f435ed062fb24d6fa718850861f0090`. Computing the repository object identifier from each archive download matched 880 paths representing 869 distinct objects. These include the graph, array and two Ramsey source bundles. The remaining paths have no match established here.

## Reading the catalogue

Each line of [catalog.jsonl](data/portal/catalog.jsonl) represents one listing. Its `operator` gives the operation and `result` the claim it supports. The entries follow directory order. Treat a numerical search limit as part of the claim. For instance, entry 339 excludes a value on 21,019 tested boards. It leaves the existence question open.

The [catalogue check](results/portal_catalog.json) counts 1,221 ranges covering theorem statements, associated propositions, corollaries and fallbacks. Each has a source digest, a start byte, an exclusive end byte and a range digest. The catalogue includes 7,595 mathematical expressions. A short entry may rely on definitions or conditions in the cited range. The expressions alone do not specify those conditions.

The ranges cover 600 source texts, 17 paper text extractions and nine reader sections. Each range matched its downloaded source. The sources stay with the author. The catalogue reader `portal_catalog.py` checks the inventory offline by default. Its optional `--show 527` retrieves entry 527 and prints its ranges only if the checksums agree. Layout extraction may depend on the reader version.

The directory marks 372 entries for formal verification. The [author's verification notes](https://jacobbudnitz.com/math-proof-lean.html) distinguish full results from parts of a proof. A source bundle containing proof files can still leave steps to prose. The counts below describe the reader's labels. Only the separate checks below ran here.

| Scope reported by the archive | Listings |
| --- | ---: |
| Main theorem | 327 |
| All stated results | 38 |
| Exact native replay, including one infinite result | 7 |
| Partial formal proof | 164 |
| Named results, including one singular label | 28 |
| Homology formula | 1 |
| Certificate or native witness replay | 2 |
| Written proof | 51 |
| Computational evidence | 8 |

## Independent checks

The checker `portal_audit.py` reads numerical data only. The [results](results/portal_audit.json) give graph distances, girth, edit counts and coverage counts per array. It rejects a generator list containing the identity, an edge added to the 44-vertex graph and an array missing a required pair. Priority claims and the historical ranking of bounds remain outside these tests.

### 33. Short products in a noncommutative group

The [Cayley graph paper](https://jacobbudnitz.com/mathematics/degree-diameter-nonabelian-cayley/) gives 17 graphs. For integers modulo $a,b$, use $(x,y)(z,w)=(x+r^y z,y+w)$ with $r^b=1\pmod a$. Encode the pair by $xb+y$. Each generator set excludes zero and contains inverses. Breadth-first search from zero measures the whole diameter because left translation preserves every edge.

| Diameter | Degrees in order | Corresponding vertex counts |
| ---: | --- | --- |
| 3 | 10 through 20 | 420, 506, 657, 756, 981, 1050, 1281, 1456, 1791, 1870, 2223 |
| 2 | 18, 19, 20, 26, 27, 36 | 208, 240, 240, 424, 432, 728 |

A non-tree edge closes a walk through the root. The minimum sum of its endpoint depths plus one bounds girth from above. Translate a shortest cycle to the root. Some edge of it lies outside the tree, and its two depths sum to at most the cycle length minus one. Hence the bound is exact. The orders 1791 and 2223 both have girth five.

### 213. Coverage in selected columns

In a [covering array](https://jacobbudnitz.com/mathematics/covering-arrays-cliff-extensions/) every choice of $t$ columns must contain all $v^t$ words on the alphabet. For each column and letter, store the set of row indices giving that letter. Intersecting $t$ such sets answers whether a word occurs.

All 26 arrays passed all 435,969,758 tests. Nine have strength two, sixteen strength three and one strength four. The largest single count is $\binom{158}{3}5^3=80,619,500$. This proves the submitted sizes suffice. Minimality would require separate lower bounds.

### 585 and 586. Saturation under both edge edits

In [the 44-vertex example](https://jacobbudnitz.com/mathematics/ramsey-44/), use two copies of the residues modulo 22. Their internal differences are $A=\{\pm7,\pm10,11\}$ and $C=\{\pm4,\pm5,11\}$. The directed differences between layers are $B=\{0,1,3,9\}$. The graph is triangle-free with independence number 11. Each of 748 additions creates a triangle. Each of 198 deletions exposes an independent 12-set.

The [eleven smaller examples](https://jacobbudnitz.com/mathematics/ramsey-seven-examples/) have independence number six. All 1,705 additions and 689 deletions pass the corresponding tests for triangles and independent seven-sets. To rule out a larger independent set, branch on its first vertex and remove its neighbours. To check a deletion, force both endpoints and search among their common non-neighbours.

For each vertex, count vertices with exactly $k$ common neighbours with it. Count how often the answer equals $l$. At order 21, $(k,l)=(2,6)$ gives seven distinct counts, 0, 5, 10, 15, 4, 6 and 12. At order 22, $(1,4)$ gives 8, 6, 11 and 10. This proves pairwise inequivalence within each order. It leaves catalogue completeness and uniqueness at order 20 untested.

The [formal checks](lean/Portal.lean) verify the residue exclusions and coverings for the 44-vertex graph, plus one deletion witness per edge orbit. The independence upper bound here uses the separate exhaustive search. The same formal file checks generator conditions and diameter three at orders 420 and 981.

### 527. Equal differences can hide a progression

The [six-point classification](https://jacobbudnitz.com/mathematics/homometry-and-progressions/) asks when two sets in $\mathbb Z/n$ have identical counts of ordered differences while exactly one contains a three-term progression of distinct points. The orders are 16, 18, 19, 20, 21, 23, 24 and every integer at least 26.

For $6\le n<26$, translate one member of each candidate set to zero. The checker compares full multiplicity vectors and progression flags among all such subsets until a collision or exhaustion. Smaller groups cannot hold six points.

For $n\ge26$, take $A=\{0,1,2,6,10,13\}$ and $B=\{0,2,8,9,12,13\}$. Their integer difference counters agree, hence so do all reductions. The first set contains 0, 1, 2. In the second, every defect $|x+z-2y|$ on distinct entries lies between 1 and 25. Reduction cannot turn any into zero.

## Which operations transfer?

The script `portal_maps.py` produces [exact values and witnesses](results/portal_maps.json). Each argument specifies what the operation preserves and where a stronger inference fails.

### Commutation and logical dimension

Why do equal differences help? Stack all translates of the two six-sets in circulants $U,V$. Each entry in $UU^T$ is a difference count. Therefore $H=[U\ V]$ satisfies $HH^T=0$ over the binary field. At modulus 26 take both check matrices equal to $H$. Compare this with repeating the first circulant, $[U\ U]$. The integer row Gram matrices coincide. Both checks have rank 24 and row weight twelve.

The repeated pair gives **[[52,4,2]]**, with logical support $\{0,26\}$. The mixed pair gives **[[52,4,8]]**, with support $\{0,3,11,19,26,33,41,49\}$. Each word works in both sectors. Even the entire row Gram matrix and the binary rank together fail to determine distance.

To prove the two minima, group all subsets of size at most four by syndrome, the vector of checks that fire. Equal syndromes give a cycle by symmetric difference. Test each such cycle for row membership by binary elimination. Every set of size at most eight splits into two parts of size at most four, so this search sees every logical through weight eight.

Why can a noncommutative group work? Left and right multiplication commute by associativity. Use order 240 from entry 33 with $(a,b,r)=(5,48,2)$. Put ones in row $u$ of $L$ at $xu$ for $x\in\{171,213,72\}$ and of $R$ at $uy$ for $y\in\{216,169,71\}$. Then $[L\ R][R^T\ L^T]^T=LR+RL=0$.

Both ranks are 238, so the quotient of undetected vectors by check rows has dimension $480-476=4$. Each check has weight six and each column has weight three per matrix. Replacing right shifts by left shifts gives 3,840 odd overlaps. The original graph diameter controls word length in a generating set. It gives no lower bound for the support of a nonzero quotient class.

### Affine planes and graph invariants

Why does the common-neighbour test lose power? In the affine plane of order seven, select four of eight directions. The union of their nonzero vectors gives 24 neighbours per point. Every adjacent pair has 11 common neighbours, every other distinct pair 12. Thus the invariant from entry 586 cannot distinguish any of the 70 choices.

Extend intersection to four neighbourhoods. Translation fixes one point at the origin without changing the maximum. It is four in 28 cases and five in 42. With $i^2=-1$ and generator $2+i$, exponent classes modulo eight give Paley directions 0,2,4,6 and Peisert directions 0,1,4,5. The maxima are five and four respectively. Each chosen direction already contains a clique of size seven.

### Distinct differences and coverage

Why does the cross-layer set $B$ from entry 585 lift? Its twelve directed nonzero differences modulo 22 identify their ordered endpoints. Replace mark $b_j$ by $b_j+22(tj\bmod 5)$ for $t=0,\ldots,4$. Equality modulo 110 first fixes both endpoints. The remaining equation fixes $t$ because distinct indices differ by a unit modulo five. Five rulers give scope 97 and 60 distinct differences.

A row of the 136-row array of strength two on 31 columns with nine letters selects one point from each of 31 groups. These 136 blocks cover every pair across groups. No pair lies in one group. Combine up to three entire groups at a time, padding to 31 points. Eleven extra blocks cover the remaining pairs, giving $C(279,31,2)\le147$. All 38,781 pairs occur. Some occur eleven times, so this is a cover only.

### Self-distributivity

Conjugation $x*y=xyx^{-1}$ distributes over itself on the left because conjugating a product conjugates its factors. The test checks 8,000 triples from the generators and identity. On the diagonal, all 240 elements satisfy $x*x=x$. A Laver table of order at least two has $1*1=2$. Any homomorphism to this conjugation system therefore identifies 1 and 2. The successor rule then collapses the entire image.

### Matrix multiplication and collision entropy

The [cut entropy calculation](https://jacobbudnitz.com/mathematics/coalitional-entropy/) uses a matrix with a zero corner. For symmetric three-by-three multiplication, put the 36 ordered products of the six symmetric basis matrices into columns of a nine-row matrix $F$. Use output 11 and input pair $(E_{22},E_{22})$ at the corner. The remaining row and column are $r^T,c$, leaving block $C$.

Expand $\|F^TF\|_F^2$ as $\|r\|^4+\|c\|^4+\|C^TC\|_F^2+2\|C^Tc\|^2+2\|Cr\|^2$. The terms are 9, 1, 69, 4 and 4. Their sum is 87. Since $\|F\|_F^2=27$, Cauchy-Schwarz gives real rank at least $27^2/87=243/29>8$. The binary rank is independently nine. Each rank-one tensor contributes at most one matrix rank. This proves a lower bound of nine, with no upper bound on tensor rank.

### Lucas return grids

The [cyclicity criterion](https://jacobbudnitz.com/mathematics/arithmetical-cyclic-classification/) measures the extra nullity of a matrix modulo a prime. Why extra? Each free summand of its integer cokernel contributes one null direction at every prime. Each torsion factor contributes another exactly when that prime divides its order.

For $M=A^n-I$ with $A=\left(\begin{smallmatrix}m&1\\1&0\end{smallmatrix}\right)$, take $m\ne0$. There is no free summand. The first invariant factor $g_n$ is the gcd of all entries, also the gcd of the second column by the recurrence. Hence $p\mid g_n$ iff the modular nullity is two. In the graph calculation with one free summand, the corresponding threshold is three.

Across $1\le|m|\le4$, $1\le n\le32$ and primes 2, 3, 5, 7 and 11, the modular test agreed with both invariant factors in 1,280 cases. At $m=1,n=24$ the factors are 144 and 720. A rank test modulo a prime detects divisibility. It cannot by itself recover the exponent of that prime.
