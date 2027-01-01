# Binary matroid circuit splitting in all ranks

Every simple binary matroid has a basis of dependencies, each supported on at most two more points than the size of its largest independent flat. The [manuscript](MANUSCRIPT.md) proves this in every rank and gives an inequality for the dimensions of the short-dependency spans.

Matroid theory begins with Whitney's 1935 abstraction of linear dependence. Tutte characterized binary matroids by a symmetric-difference property of circuits, and Oxley's *Matroid Theory* is the standard reference. The splitting argument here is a local form of that binary circuit arithmetic.

## Definitions and theorem

Let $S$ be a set of $n$ distinct nonzero vectors spanning $\mathbb F_2^r$. A flat is a subset $I$ with $S\cap\operatorname{span}(I)=I$. An independent flat is a flat whose vectors are linearly independent.

Write $s$ for the largest size of such a flat. A dependency is a vector in $\ker(A)$, where $A$ has the points of $S$ as its columns. Its support is the set of columns with nonzero coefficient.

A circuit is an inclusion-minimal nonempty dependent set.

For each integer $k\ge 1$, let $D_k$ be the span over $\mathbb F_2$ of dependencies with support size at most $k+1$. Set $b_k=n-\dim D_k$. For an integer threshold $t$, define the functional

$$
\Phi_t(S)=\sum_{k=1}^{r-1}\max\{0,t-b_k(S)\},
\qquad \Phi(S)=\Phi_{2r}(S).
$$

Empty sums are zero. For every $S$, every circuit of size at least $s+3$ is the sum over $\mathbb F_2$ of two shorter circuits with one common point. Consequently $b_k=r$ for $k\ge s+1$, while $b_k\ge r$ for all $k$.

The inequalities are

$$
\Phi_t(S)\ge \max\{0,r-1-s\}\max\{0,t-r\},
\qquad \Phi(S)\ge r(r-1-s).
$$

There is no point-count hypothesis. When $n=3r$, the threshold $2r$ equals the nullity $n-r$. The general threshold bound also applies at $t=n-r$.

## Reproduce the checks

Requires Python 3.10 or later and its standard library. Run from the bundle directory.

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --check
sha256sum -c SHA256SUMS.txt
```

The primary verifier, `verify_matroid_splitting.py`, uses bit-mask elimination. The independent oracle, `independent_oracle.py`, shares no code with the primary verifier and uses dense binary row reduction.

They check all 4 rank-two subsets of full rank, all 92 rank-three subsets of full rank, and 36 coordinate-change classes covering 31,232 rank-four subsets of full rank. Both also check all 455 twelve-point subsets in rank four directly.

The certificates include 31 named configurations, including full projective and affine geometries, graphic matroids of complete graphs, the Fano matroid and its dual, and punctured Reed-Muller configurations.

The programs also compute two nonbinary examples directly over $\mathbb F_3$ and $\mathbb F_7$, verify where the binary splitting step fails there, and check 1,891 chord patterns. The manuscript explains how coordinate symmetries account for the full geometries.

`CERTIFICATES.json` records point sets, flat sizes, circuit counts and the filtration values. `BUNDLE_RECEIPT.json` records the coverage and the live mutation, crash and guard outcomes. `SHA256SUMS.txt` covers the other eight files. The check mode can run from a read-only copy, with temporary work outside the bundle.
