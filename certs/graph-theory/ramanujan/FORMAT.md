# Certificate format

A `.rc` file encodes one labelled graph and optionally its selected double cover. It is ASCII with one space between tokens and one LF after each line, including the last. Integers use canonical decimal notation. Only a negative integer has a sign. There are no comments, blank lines or ignored fields. The [smallest lift example](certs/K4.rc) has a complete second graph record.

## Graph record

| Line in order | Contents following the tag |
|---|---|
| `graph` | Order $n$, degree $d$, size $m$, signing flag $s$ |
| `edges` | Exactly $m$ pairs $i,j$ with $0\le i<j<n$ in increasing lexicographic order |
| `incidence` | Component count $c$, bipartite component count $b$, unsigned incidence rank $n-b$ |
| `kernel` repeated $b$ times | $n$ entries of one alternating vector, zero off the component, value $+1$ at its least vertex. Components ordered by least vertex |
| `blocks` | Number of nonempty squarefree blocks after removing trivial factors |
| Four lines per block | The fields below, in strictly increasing order of multiplicity |
| `verdict` | $m-n$, Ramanujan bit, graph RH bit, positive-definite $Q$ bit, bit for $\lambda_{\min}(Q)\ge d-2\sqrt{d-1}$ |
| `floor` if $d\ge3$ and the gap bit is set | $(d-2)^2$, $2d$, number of distinct signless eigenvalues at or below their ratio (must be zero) |
| `signing` if $s=1$ | The fields in the next section |
| Second graph record if $s=1$ | Actual cover with signing flag zero |

Each block begins with `factor j h` followed by the $h+1$ coefficients of $f_j$ in descending powers, including the leading one. Then come the following three lines.

- `sturm` gives the numbers of distinct roots below $-\rho$, at $-\rho$, at $\rho$, and above $\rho$, in that order, where $\rho=2\sqrt{d-1}$.
- `bass` gives the $2h+1$ coefficients of $D_{f_j}(u)$ in **increasing** powers of $u$.
- `jury` gives one bit, equal to one exactly when every normalised Bass quadratic for this block passes the closed Jury test.

Together these lines specify complete polynomials without expanding repeated powers. With $r=d-1$,

$$
p_A(x)=(x-d)^c(x+d)^b\prod_j f_j(x)^j,
$$

$$
\zeta_G(u)^{-1}=(1-u^2)^{m-n}
[(1-u)(1-ru)]^c[(1+u)(1+ru)]^b\prod_j D_{f_j}(u)^j.
$$

The integer factors on the `floor` line are written as specified even when the ratio reduces. The file contains the graph itself. To authenticate the identity of a particular graph or require signing evidence, compare the returned graph and mode to the intended input, as in [the replay](tests/run.py). A valid spectral record alone makes no signing claim.

## Signing line

All polynomial vectors on this line have length $n+1$, descending with leading one. Concatenate the following in order.

1. Total number of signings, number passing the one-sided upper test, number passing both sides, and selected edge mask.
2. Matching polynomial, then characteristic polynomial of the signed adjacency.
3. Four distinct-root counts for that signed polynomial in `sturm` order.
4. $m-n+2$ conditional mean polynomials from the root to the chosen leaf, inclusive. The first and last repeat the matching and signed vectors. This binds the path to its endpoints.

A greedy spanning tree scans the sorted edge list and adds each edge joining two current components. Its signs are positive. Reveal the remaining $m-n+1$ signs in the original edge order. Bit $k$ of the mask equals one for a negative edge at zero-based index $k$. Choose the smallest such mask for which the entire path passes the upper bound and the leaf passes both bounds. Vertices $i$ and $i+n$ are the two copies. A negative edge crosses sheets.

## Acceptance limits

The Python analysis function uses arbitrary-size integers. The exchange format has $3\le n\le180$, $2\le d\le32$, block degree at most 32, and a Python read limit of one MiB. A signing record requires a connected Ramanujan base with $4\le n\le14$, $d\ge3$, $m\le21$ and cycle rank at most ten. The search rejects if it finds no eligible path. The Python matching and census routines outside the format are exponential.

The standalone C reader additionally requires decimal magnitudes below $2^{127}$, representable checked intermediates and a squarefree reduction of the radical at the specified prime. These are sufficient proof conditions. Even inside the size limits a valid Python record can exceed native arithmetic capacity. In that case native rejection gives no conclusion about the graph. A native success checks the entire input through EOF. The program returns zero with `verified` on stdout for success and one with `rejected` on stderr for rejection.
