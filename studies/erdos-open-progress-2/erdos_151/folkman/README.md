# Induced subgraphs of the Dudek–Rödl graph $G(941,5)$

Let $J$ have vertex set $\mathbb Z/941$, with differences the nonzero fifth powers. This is the graph $G(941,5)$ in [Dudek and Rödl, Table 1](https://rucinski.home.amu.edu.pl/tra/zima11/DR.pdf). Its role as a $K_4$-free graph in which every two-edge-colouring produces a monochromatic triangle motivates testing it. The proof here does not require its arrowing property.

**Claim.** Every induced subgraph on $476\le m\le941$ vertices satisfies Erdős #151. This also holds for every graph on $m$ vertices containing such a subgraph as a spanning subgraph.

Let $A$ be the adjacency matrix of $J$. Its degree is 188. Both checkers prove
$\lambda_{\min}(A)>-2418/100$. Decompose the indicator of an $m$-set as $(m/941)\mathbf 1+w$ where $w\perp\mathbf 1$ and $\|w\|^2=m(941-m)/941$. Its quadratic form divided by $m$ gives an average induced degree strictly greater than
$$
B(m)=\frac{18800m-2418(941-m)}{94100}.
$$
For $m=941$ this is an equality instead. Hence at least one degree is at least $1+\lfloor B(m)\rfloor$ for $m<941$, and is 188 for $m=941$. Adding edges only increases the available degree. The neighbourhood of such a vertex is good in the resulting graph.

## Two spectral checks

* **Quotient.** Partition into zero and the five multiplicative cosets of the fifth powers, ordered by their least members $0,1,2,3,4,6$. The computer checks that every vertex in cell $i$ has the same number $Q_{ij}$ of neighbours in cell $j$. On the cell-constant subspace the matrix of $A$ is $Q$. This restriction sees every eigenvalue. Indeed, translate a nonzero eigenvector so it is nonzero at zero and average over multiplication by fifth powers. The resulting eigenvector is constant on cells and retains its nonzero entry. Equivalently the polynomial annihilating the restriction annihilates the basis vector at zero and hence its translates. The restriction is symmetric in the normalized cell basis, obtained by diagonal similarity using square roots of cell sizes. This preserves leading principal minors. All six leading minors of $100Q+2418I$ are positive, proved by integer elimination. The checker also evaluates the characteristic polynomial at seven distinct points.
* **Walks.** Equivalently the connection set consists of all $x$ with $x^{188}=1$ modulo 941. Every nonzero fifth power is such a root by Fermat, and there are 188 distinct fifth powers by direct count. With
$$
p(t)=t^6-187t^5-564t^4+74565t^3-742321t^2+2542931t-2870948
$$
the second checker applies Horner's rule using convolution by the connection set. It obtains $p(A)e_0=0$ and thus $p(A)=0$ by translation. All coefficients of $p(-2418/100-x)$ are strictly positive after clearing denominators. Thus there is no eigenvalue at or to the left of $-2418/100$. This checker also tests the displayed minors by expansion over permutations.

## Comparison at every order

The triangle-free building blocks have (order, independence upper bound) equal to $(2,1),(5,2),(91,16),(105,18)$. The last two come from the Ramsey Graph Repository's [91-vertex graph](https://www.ramseygraphs.org/graph/3-17-91-1/adjacency.txt) and [105-vertex graph](https://www.ramseygraphs.org/graph/3-19-105-1/adjacency.txt). The complete cyclic distances used in the proofs are in [certificate.json](certificate.json). Both programs construct and validate those graphs. No Ramsey lower bound on this list is taken on trust.

For the first program, if there are $k$ independent cyclically ordered points, subtract $n/k$ from each of their clockwise gaps. Start just after a maximum prefix sum of this zero-sum sequence. Rotate the starting vertex to zero. Point $j$ for $1\le j<k$ must now be at most $\lfloor jn/k\rfloor$. The recursion exhausts all such ascending choices, removing neighbours of selected points. The second program independently searches for a clique in the complement containing zero. It greedily colours the remaining candidates. When processing vertices in reverse colour order it need only branch while the number of remaining colours is at least the number of vertices still needed. A clique uses at most one vertex of each colour. These two arguments exclude independent sets one above each stated cap.

Disjoint union adds orders and independence numbers. Deleting excess vertices preserves triangle-freeness and cannot increase independence. One program minimizes the cost to cover $m$ vertices from these blocks by the recurrence
$$
U(0)=0,\qquad U(m)=\min_{(r,b)}\{b+U(\max(0,m-r))\}.
$$
The other maximizes available order for each budget. They confirm $H(m)\le U(m)\le 1+\lfloor B(m)\rfloor$ throughout the range, with $U(941)\le162<188$ directly from nine copies of the last block. No sharpness at 476 is asserted.

## Checks

[quotient.py](quotient.py) and [walkcheck.py](walkcheck.py) share only their input [certificate.json](certificate.json); each prints `PASS induced orders 476..941`. [controls.py](controls.py) runs both on altered copies of the certificate, and both reject each of 52 corruptions: 37 additional distances on the 91-vertex block that create a triangle, six changed determinants, seven changed polynomial coefficients, a false independence bound for the pentagon, and an insufficient list of comparison blocks. All three scripts run in [../replay.sh](../replay.sh) under `python3 -I -B`, `-I -O -B` and `-I -B -W error` with identical output. The checks certify this induced-subgraph result only.
