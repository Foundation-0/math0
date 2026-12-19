# The smallest worst peak at order 16

For a real Hadamard matrix $H$ let
$$
\Lambda(H)=\max_{i,\ |z|=1}\left|\sum_{j=0}^{15} H_{ij}z^j\right|^2.
$$
Column order and signs are free. Row order and signs have no effect. Every row has mean square 16.

**Theorem.** Write $T_s(\cos\theta)=\cos(s\theta)$ and
$$
w=(-1,0,3,0,-1,0,3,0,1,0,-3,0,-3,0,1).
$$
Then the minimum over all real Hadamard matrices of order 16 is exactly
$$
\lambda=\max_{-1\le x\le1}\left(16+2\sum_{s=1}^{15} w_s T_s(x)\right),
\qquad
\frac{31591075}{10^6}<\lambda<\frac{31591076}{10^6}.
$$
There are four minimisers up to row permutations and row signs. All four also minimise the worst fourth moment. Their worst peak-to-mean power ratio is $\lambda/16<2$.

To recover all four matrices, start with these eight rows and choose one line from each of the two pairs below. An integer $a$ encodes row entry $(-1)^{\lfloor a/2^j\rfloor}$ in column $j$, starting at column zero. This puts the first sign in the **low** bit, the reverse printing convention to [the orbit census](orbits.md).

```text
common   8494 11998 18658 29828 31604 33908 35716 53726

A1       4792 18248 47074 60856
A2       4834 18616 47032 60898

B1       7442 47176 56878 57874
B2       7496 18194 47122 57928
```

## Proof by exact enumeration

Fix the first sign positive. There are $2^{15}$ words. If $C_s$ are the aperiodic correlations then the squared modulus on the circle is $R(x)=16+2\sum C_s T_s(x)$ at $x=\cos\theta$. Let the endpoints of the displayed enclosure be $l,h$. The following checks suffice.

1. Exactly 148 words have maximum strictly below $h$. Among them only 11998, 31604, 33908 and 53726 have maximum at least $l$.
2. Their correlation vectors are $w,w,-w,-w$. Since only odd frequencies occur, reflection $x\mapsto-x$ interchanges the two polynomials. The value for $w$ at $x=-866897/10^6$ exceeds $l$ by direct substitution.
3. Join two of the 148 words when their Hamming distance is eight. The sixteen-cliques are precisely the four sets above. All contain all four distinguished words. This proves the theorem on the peak, since any potential competitor with maximum at most $\lambda$ is in this graph. Each winning word has energy 40. The numbers of distinct nontrivial pairwise row products up to sign in the four matrices are $27,15,15,27$ in lexicographic order of the choices. The [energy census](orbits.md) gives the fourth-moment assertion.

For step 1, `peak.py` changes variables to $x=2t-1$ and expands the difference between the proposed bound and $R$ in the degree-15 Bernstein basis. A power $t^j$ has control values $\binom{i}{j}/\binom{15}{j}$ for $0\le i\le15$ by the binomial theorem. Positive control values imply strict positivity, and a nonpositive endpoint refutes it. Otherwise subdivide at the midpoint. Repeated adjacent averaging gives the two sets of control values by the binomial theorem, with the denominators cleared by powers of two. The program fails if a comparison remains undecided.

Independently, `peak_oracle.py` rejects words by exact samples and certifies the remaining intervals by linear interpolation. Its Horner evaluation reduces $z^2$ to $2xz-1$ and uses $|a+bz|^2=a^2+2abx+b^2$. On an interval of length $s$ the interpolation error is at most $s^2\sup|R''|/8$. One may use $2\sum_j|C_j|j^4$ for the second derivative bound. Indeed $T'_j(\cos\theta)=j\sin(j\theta)/\sin\theta$ is $j$ times the sum of $j$ exponentials with frequencies $j-1,j-3,\ldots,1-j$. Taking real parts gives $\|T'_j\|_\infty\le j^2$. Differentiating the resulting sum of Chebyshev polynomials once more gives $\|T''_j\|_\infty\le j^4$. These inequalities extend to the endpoints. The oracle also fails on unresolved comparisons.

For step 3 the two programs extend a clique by a vertex and intersect the candidates with its neighbours, using opposite orders to avoid repetitions. A branch terminates if it cannot reach sixteen vertices even before further orthogonality tests. The machine-readable result lists every winning set.
