# Conductance, spectral gaps and mixing in finite Markov chains

Join two complete graphs on eight vertices by a single edge. Each half
has stationary mass $1/2$, yet a walk started in equilibrium on one
side crosses the bridge on its first step with probability only $1/57$.
That one number already gives a lower bound on the mixing time. Even
after 14 steps the total variation distance is at least $29/114$, just
above $1/4$. For the lazy walk the same bound holds after 28 steps.

[Reproduce the checks and timings](VERIFY.md) · [Proofs](PROOFS.md) ·
[Graph certificates](certs/graphs.json) · [Counterexamples](certs/examples.json)

## Finding the bottleneck

For each of 32 walks the search visits every nonempty proper subset.
Of the 279,064 subsets, 163,595 have stationary mass at most one half.
Both sides count when the mass is exactly one half. On the graph above,
only the two halves attain the minimum.

| Family | Sizes checked | Eligible subsets | Minimum conductance |
| --- | --- | ---: | --- |
| Complete graph $K_n$ | 2–10 and 16 | 40,390 | $\lceil n/2\rceil/(n-1)$ |
| Cycle $C_n$ | 3–12 and 16 | 43,920 | $1/\lfloor n/2\rfloor$ |
| Two cliques of size $m$ joined by an edge | 2–6 and 8 | 39,272 | $1/(m(m-1)+1)$ |
| Hypercube $Q_d$ | Dimensions 1–4 | 39,376 | $1/d$ |
| Petersen graph | 10 vertices | 637 | $1/3$ |

The minimising cut gives a rational Rayleigh quotient. Independently,
the characteristic polynomial gives an enclosure for the spectral gap.
For every walk the two calculations meet in the same inequality,

$$
\frac{\Phi^2}{2}\le 1-\lambda_2\le
\frac{\Phi}{1-\pi(A)}\le 2\Phi,
$$

where $A$ is a minimiser and $\Phi$ is its conditional probability of
leaving in one step. Rational eigenvalues are exact. The remaining
roots have rational brackets of width at most $2^{-48}$.

## What the gap leaves open

Twelve of the walks are bipartite. Their spectral gap is positive, but
the eigenvalue $-1$ keeps a point start on alternate colours forever.
Holding with probability one half removes that mode. A lazy walk on a
connected graph contracts total variation strictly over a block as long
as the graph diameter. One step can still leave the distance unchanged.
On the six-cycle the certificate gives $1/6,1/6,1/8,3/32$.

Two other examples show how much depends on the hypotheses. A directed
triangle preserves uniform mass while carrying a current of $1/3$ round
the cycle. Its two non-trivial eigenvalues are complex. On a symmetric
three-state chain every input is exactly representable in binary32, yet
four successive products lose row normalisation and reverse the order
of the two smallest exit probabilities.

## Verification

The rational oracle, an independent determinant and cut calculation,
and the native batch verifier share no implementation code. The C11,
AVX2 and AVX-512F paths check ten integer quantities per subset.
[Verification notes](VERIFY.md) give the data layout, arithmetic bounds,
fault tests and seven-trial CPU timings.

[Apache-2.0](LICENSE) · [Checksums](SHA256SUMS) · WEIGHTS=0
