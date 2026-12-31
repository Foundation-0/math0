# Search scope

The host is a complete graph. The numbers under comparison are the ordinary Ramsey numbers in revision 18. The search covered families of structured colourings. Only the checks on the retained matrices exhaust all possible forbidden copies. An unsuccessful search gives no bound on other constructions.

## Complete bipartite targets

Section 3 ends with §3.3.2 on page 24. The book and wheel tables are in §§5.3 and 5.2. In §3.3.1, pages 22 and 23 give the exact diagonal values 25 for $K_{3,4}$ and 33 for $K_{3,5}$. The interval for $K_{4,4}$ is 33 to 49.

The four lower endpoints in §3.3.1(k) examined here are 38, 42, 54 and 54 for $K_{3,6},K_{3,7},K_{3,9},K_{5,5}$. The paragraph has no individual upper endpoints. The other four triples in that paragraph were excluded. Those other targets are $K_{3,8},K_{4,5},K_{4,6},K_{4,7}$.

The [Paley scan](explore/paley.txt) lists clique size and the largest common neighbourhood for sets of size two through five, for every prime $p\equiv1\pmod4$ below 128. These counts test all requested larger diagonal thresholds up to $K_{3,12},K_{4,12},K_{5,10}$. The survey gives no individual entries for the larger parameters beyond the listed triples.

For mixed targets, the same row tests $K_{3,3}$ against $K_{3,t}$ or $K_m$ by comparing the triple count with 3 and the other threshold with the triple count or clique size. The Paley graphs have the same statistics in the two colours. Page 24 gives asymptotic references for bicliques against cliques. Section 4.2, Table Vb, page 28 gives individual square versus clique entries.

## Repeating the searches

The [exploration script](explore/run.sh) repeats the searches below separately from the certificates. The files use a C++17 compiler with 128-bit integers, the GNU standard library and hardware bit operations. The random searches use fixed seeds. Floating point choices may differ across platforms.

* [Cayley search](explore/cayley.cpp) tests 19 biclique targets and 32 clique or missing-edge targets. The first list covers the open pairs in Tables IVb and IVc, the square against $K_{2,19}$ and the five diagonal cases above. The signed list uses a negative order for a graph with one edge deleted.

* The group is a product of two cyclic groups. The search combines differences related by sign or an invertible multiplier. It tries up to 19 orbits on orders 19 through 67 for bicliques and up to 17 on orders 28 through 126 for clique targets. It restricts the first degree and the order range for each target. Neither run returned a witness above its input threshold.

* [Block search](explore/block.cpp) changes edge orbits under simultaneous cyclic shifts within blocks. The [results](explore/block.txt) give both pairs of part sizes, order, block size and smallest penalty seen. A positive value records a failed search. The penalty sums squared excesses in common neighbourhoods with one representative per block.

* [Circulant tests](explore/screen.txt) list the two targets, order and a success bit. They include the wheel intervals on page 35, book cases on page 36, the square versus a star on page 21 and cycle versus clique cases on page 28. In this file B means a book and S a star. Each of the last four rows gives the multiplicities of squares and six-cycles in a four-colour test.

* [Multicolour search](explore/anneal.cpp) tries up to 400 restarts of 3,500 proposals per order. The [scores](explore/scores.txt) give the least penalty seen. T, C, J and K denote the triangle, square, $J_4$ and $K_4$. B, D and X denote $K_{2,3},K_{2,4},K_{3,3}$. The two largest successes for the latter targets are included in the formal study.

The seven survey improvements came from extending the affine polar graph and the Paley product. The construction data reproduce them directly. The exploratory programs do not exhaust arbitrary edge colourings, all general formulas or every unlisted graph pair.
