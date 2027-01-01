# Global rigidity of complete multipartite graphs

This study gives graph theorists a test for when edge lengths determine a generic placement up to congruence. It works in every positive dimension. In a complete multipartite graph, two vertices share an edge exactly when they belong to different parts.

## The test

Sort the part sizes from largest to smallest. Write $N$ for their sum and $m=N-d-1$ for the number of independent affine relations in dimension $d$ when $N>d+1$. For $N\le d+1$, only complete graphs pass. Otherwise the largest part must have size at most $m$ and all three scores in [Theorem 1](PROOF.md) must be negative. With two parts, omit the triangle score.

An equilibrium stress assigns weights to the edges so the forces at each vertex balance. Its matrix can have rank at most $m$ when $m>0$. For parts of sizes 12, 9, 6 and 2 in dimension 13, the star and triangle scores tie. The triangle gives rank 4. Using the star alone would give 6.

## Attribution and scope

The earlier local study [Math0 #625](https://github.com/Foundation-0/math0/pull/625) already states the generic rigidity-rank deficiency formula `delta = max(0, mu, sigma, theta)` in all dimensions and for any number of parts. This study also derives the dimension bound, and its proposed additional contributions concern maximum stress rank, global rigidity, coloops and the Hendrickson classification. The geometric arguments remain claims for review, without any claim of priority between the studies.

## Evidence

The manuscript proves the geometric claims and identifies every edge whose weight vanishes in every stress. The formal file checks the integer decisions and seven modular matrix certificates. The geometric argument remains a paper proof.

The direct check solves the equilibrium equations for 1,051 small cases and 11 named examples. The independent check uses affine relations to recover stresses on ten examples. It also counts cubic polynomials vanishing on four subspaces in 252 cases.

Lean 4.37.1 compiled all 33 theorems in 8.749 seconds with warnings treated as errors. The kernel replay with `leanchecker --fresh` took 40.787 seconds. Both times include the resource guard.

Both scripts use only the standard library. Their finite field calculations test examples and cannot establish genericity over the reals.

Run `sha256sum -c SHA256SUMS.txt` from this directory to verify the Lean source, manuscript, README and both scripts.
