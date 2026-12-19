# Proof dependencies and scope

This study adds written proofs and exact finite checks. No kernel verification is claimed. Each row identifies what a formal proof would still need. The finite routines are in [the second verifier](verify_second.py) except where the first is specified.

| Conclusion | Written dependency to formalise | Finite evidence and boundary | Scope in this change |
|---|---|---|---|
| All-size strip | Face monotonicity after multiplication by $D^s$, integral tail, analytic minimum set, convex perturbation | `strip` checks the two faces at $7/4$ and the failed sign at $3/2$ | Existence, no global maximum |
| Small exponent | Real implicit inversion of the complex moments, uniform first derivatives, positive Schur complement | Written proof only | Neighbourhood depends on $N$ |
| Four examples | Entrywise derivative enclosure and contraction criterion | `polygons` squares both power bounds, checks edges and minors | 26 disjoint boxes within their respective rows |
| Exclusion at 555 | Harmonic minimum principle, full arc coverage, integral character inversion | `bern`, `prove`, `disk` check both cut limits and every admissible count orbit | Arbitrary complex repeated atoms allowed |
| Construction and next lower bound | Root count under reversal, formal logarithms, harmonic extension | `disk` checks four gaps and the six-entry Rayleigh vector | 558 attained in both orders, 2195 only a lower bound |
| Projection coefficient | Character orthogonality, forest independence, pair injection, fourth-root triangle inequality, deletion of bad triples | `fourth` checks the gap on a finite grid, the arithmetic of the constants, and both exact rate comparisons. It does not check the probability step for exactly one growing fibre, which is unproved | General inequalities proved in writing. Sharpness refers to the stated rules |
| Size 21 | Coverage by puncturing and relabelling, independent sets versus clique covers | `balanced_test`, with the absent-letter branch restored | Only the fully balanced case survives |
| Carry criterion | Multiples split, product expansion and coefficientwise divisibility | `carry` compares the recurrence, integer constant and original sum through the stabilising height | All heights for the checked pairs. No prime density theorem |
| Connected swaps and Hessians | Subset potential, transfer and quadratic-form arguments in [the first proofs](PROOFS.md) | [First verifier](verify.py), `path_proof` and `thresholds` | Previous results retained |

## Local identities worth checking separately

* The pure coefficient of degree $k$ in the scaled complex field has factor $\prod_{j=1}^k(1+\alpha/(2j))$. Its consecutive ratio tends to one. The first conjugate coefficient survives because $\alpha\eta/(2\delta^{d-1})=1$.
* For a Bernstein row of degree 16, $16!/\binom{16}j=j!(16-j)!$. The subdivision shifts clear exactly the denominators from adjacent averages. All five parametrisations have coordinate numerators and denominators of degree at most two, so the eighth power fits.
* A pair survives projection with probability $3^{-d}$ under the tilted omission law. The forbidden-letter box probability is $2^{-d}$. Their ratio supplies $(2/3)^d$. The two exponential comparisons for the lower example have opposite signs because $7/9<81/100<5/6$.
* In the carry recurrence $w_1=2$ and $w_j/w_{j-1}=(2j-1)(j-1)/(2j^2)$. Every denominator is a unit in the range used. At $sj=p$ a multiple enters, so only $sj<p$ belongs in the constant term. The endpoint $s=p$ is handled before differentiation.

The two studies of signs use the same four-character transform on two binary coordinates. Integral inversion in the disk does not impose trifference on triples. Likewise, the face sign is a sufficient condition for existence of a well. Its failure has no implication for the eight-sector inequalities or for the loss of the well itself.
