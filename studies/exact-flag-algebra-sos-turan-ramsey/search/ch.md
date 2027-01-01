# A five-vertex certificate for directed triangles

Every simple oriented graph on $N\ge 1$ vertices with minimum outdegree at least $aN$, where $a=344359/1000000$, has a directed triangle. This **N0** result improves the older $0.3465$ benchmark but falls short of subsequent six-vertex results in the [dated comparisons](../prior_art/flags.md).

## Certificate identity

Encode the arcs on each pair $i<j$ by a ternary digit, with 0 for no arc, 1 for $i\to j$ and 2 for $j\to i$. Lexicographically earlier pairs have lower place value. Use the smallest encoding under relabeling, fixing the ordered roots of flags. For each of the 317 triangle-free oriented hosts $H$ on five positions, average over its 120 orderings $X=(x_1,\ldots,x_5)$. Let $U(X)$ be the first four positions rooted at the first. For each type $\sigma$ on $t\in\{1,3\}$ ordered roots, use the first $t$ positions as roots and split the remaining positions in half. Write $i,j$ for the resulting flags and $T$ for the labeled type of the roots. The verifier checks

$$
1+\mathbb E_X\left[
w_{U(X)}\left(\mathbf1_{x_1\to x_5}-a\right)
+\sum_\sigma\mathbf1_{T=\sigma}Q_\sigma[i,j]
\right]+s_H=z<1.
$$

The 105 weights and all slacks $s_H$ are nonnegative. The seven rational blocks have dimensions 14, 27, 24, 22, 21, 22, 20 and strictly positive LDL pivots. The stored margin $1-z$ is $12367344913/150000000000000000$.

## Finite conclusion

Suppose a counterexample exists. Sample five independent uniform vertices **with replacement** and pull back arcs to the five positions. Repeated vertices become nonadjacent twins, so the resulting host has no directed triangle. Exchangeability permits averaging the identity above. Conditional on the first four draws, the degree term has expectation $w_U(d^+(x_1)/N-a)\ge 0$. Conditional on the ordered root draws, the two extensions are independent with a common flag distribution $v$. Each matching block therefore contributes $v^TQ_\sigma v\ge 0$ in expectation. The left side is at least one, a contradiction. This argument has no finite-size error.

## Search

From the repository root run `python -B search/ch.py` with NumPy and CSDP available and the CPU limits in the staging notes. CSDP minimizes $z$ at the selected rational $a$ with $\sum w_U\le 100$ to fix a scale. The generator rounds the weights and blocks, verifies positive pivots, and recomputes $z$ as the exact maximum before saving any result. The independent verifier enumerates all $3^{10}$ labeled arc patterns up to isomorphism and reconstructs both the rooted degree contributions and the flag products.
