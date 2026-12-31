# Seven Ramsey lower bounds from six colourings

Six explicit edge colourings raise seven lower bounds in the [18th revision of Small Ramsey Numbers](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf). Four extend a graph on 64 vertices. Two use the same set of 30 edges on 17 vertices to prevent a four-clique when adding new vertices.

Write $J_m=K_m-e$ for a complete graph missing one edge. The Ramsey number $R(G_1,\ldots,G_r)$ is the least order at which every colouring of a complete graph with $r$ colours contains some $G_i$ in colour $i$. Copies need only contain the required edges. A clique of order $m$ therefore also contains $J_m$.

## Comparison with the survey

The first five intervals come from §3.1, Table IIIa, page 16. The last two come from §6.3.3(a), page 64. Each matrix has one fewer vertex than the certified lower bound. The upper endpoints come from the survey.

| Target | Published interval | Certified lower | Gain | Matrix |
| --- | ---: | ---: | ---: | --- |
| $R(J_5,J_8)$ | 66 to 91 | 67 | 1 | [66 vertices](j58.txt) |
| $R(J_6,J_7)$ | 66 to 124 | 67 | 1 | [66 vertices](j67.txt) |
| $R(J_5,K_8)$ | 69 to 117 | 71 | 2 | [70 vertices](k8.txt) |
| $R(J_5,J_9)$ | 69 to 136 | 71 | 2 | Same 70 vertices |
| $R(J_5,K_9)$ | 75 to 169 | 76 | 1 | [75 vertices](k9.txt) |
| $R(C_4,K_4,K_4)$ | 52 to 66 | 53 | 1 | [52 vertices](square.txt) |
| $R(C_4,C_4,K_4,K_4)$ | 87 to 177 | 88 | 1 | [87 vertices](double.txt) |

The 70-vertex result counts twice because every $J_9$ contains a $K_8$. The [literature review](SOURCES.md) found no matching or stronger published lower bound for these seven entries. Priority remains unconfirmed.

## Complete bipartite graphs

Three colours give $R_3(K_{2,3})\ge20$ on [19 vertices](pair.txt) and $R_3(K_{3,3})\ge32$ on [31 vertices](triple.txt). Neither has a separate numerical lower bound in the cited survey entries. Both are proved here and excluded from the seven gains.

The search found no improvement to the remaining diagonal entries in §3.3.1(i,k) or to the intervals in Tables IVb and IVc. The [construction notes](WHY_PEEL.md) explain why adding one vertex fails for several of the finite field colourings. The [search record](SWEEP.md) gives the parameter ranges and the limits of this comparison.

## Reading the certificates

The diagonal is `x`. In each two-colour matrix 0 means red and 1 means blue. The 52-vertex matrix uses 2 for the square and 0 and 1 for the cliques. The 87-vertex matrix uses 0 and 1 for squares and 2 and 3 for cliques. Permuting the colours and their targets together leaves the Ramsey number unchanged.

A copy of $J_m$ exists precisely when some clique of size $m-2$ has two distinct common neighbours. A $K_m$ needs one common neighbour of an $(m-1)$-clique. A $K_{s,t}$ needs $t$ common neighbours of an arbitrary set of $s$ vertices. The square is $K_{2,2}$.

The [counts](counts.txt) give the matrix, order, colour, target, number of eligible sets and largest common neighbourhood. A label such as `B23` means $K_{2,3}$. The two blue tests on 70 vertices use the same 4,608 seven-cliques. All 22 tests report zero violations.

## Reproduction

From a clean extraction, run [replay.sh](replay.sh) with a C++17 compiler supporting the GNU standard library, Python 3 and the pinned Lean 4.37.1 toolchain. The script specifies where it expects the separate proof checker. It checks the manifest before creating build files.

The [builder](reconstruct.cpp) reproduces all eight matrices. The [audit](audit.py) also compares every matrix bit with the packed data used in the proofs. The [C++ verifier](check.cpp) uses bit masks. The two Python programs [intersect sets](sets.py) and [count incidences](faces.py) independently.

The [formal statements](lean/Ramsey.lean) exhibit colourings and exclude forbidden copies on the specified vertex sets. Each theorem uses the kernel and imports only the initial library through the local modules. All nine print zero axiom dependencies. The [verification log](verification.txt) includes the fresh replay and the checks on corrupted inputs.
