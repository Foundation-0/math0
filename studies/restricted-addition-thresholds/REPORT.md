# Research report on restricted addition

The new construction raises the explicit lower bound for the number of distinct terms needed to get bounded gaps. At ordinary order eight the earlier formula gives 2,049. The constructed basis needs 1,908,230,138 distinct terms. That many suffice to cover every sufficiently large integer, even after any finite change to the basis.

## Comparison with earlier work

[Hegyvári, Hennecart and Plagne](https://www.cmls.polytechnique.fr/perso/plagne/Erdos-Burr.pdf) ask about the growth of $k(h)$ after Conjecture 2. Their Theorem 3 gives $2^{h-2}+h-1$. Their blocks separate repeated use of a large term from single use of that term.

Cinna Davis and collaborators combined those blocks with Leo Gao’s denominations in [the bounded gap construction](https://github.com/1337isnot1337/solved-conjectures/blob/5b4563d39f1938839d44b79bfbc80c0679dbee07/results/hhp-restricted-sumset-gaps/PROOF.md). At $h=5+m$ their displayed lower bound is $2^{2^m+m}+1$. Their leading result on the scale of two logarithms remains unchanged.

[Gao’s separate construction for restricted order](https://erdosproblemaday.com/submission/npeqxy) gives a lower bound of $2^{2^m+m+1}$ for the convention allowing up to a given number of terms. The new lower bound exceeds that expression too. Any uniform bound in [Erdős problem 338](https://www.erdosproblems.com/338) for bases of finite restricted order must be at least $K_m$ at $5+m$.

| Ordinary order | Original paper | Earlier block bound | This family |
| ---: | ---: | ---: | ---: |
| 5 | 12 | 3 | 35 |
| 6 | 21 | 9 | 386 |
| 7 | 38 | 65 | 62,162 |
| 8 | 71 | 2,049 | 1,908,230,138 |

The comparison uses the published formulae as written. The small cases show why both earlier columns matter. The [proof](FINDINGS.md) gives an exact threshold for each constructed set. The maximum over all sets may be larger. Searches of the local results, the formal problem statements and public references did not establish priority.

## What changes in the construction

**Optimise the difference between coverage and weight.** For a finite set of denominations, take the first missing payment at a fixed budget and subtract the sum of the denominations. On adding a digit of radix $r$, the coverage scales by $r$. The extra digits cost $r(r-1)/2$. This gives an exact optimisation at every step.

**Account for the displaced term.** A large term replaces a term already allowed in a distinct sum. Charging just the difference adds the number of denominations to the threshold. The proof of coverage pairs each large term with a different small offset. Swapping between the two keeps the number of terms fixed.

**Allow finite changes.** A sufficiently late block lies beyond every changed integer. Padding with terms from another intact block gives the upper bound. The lower bound already treats all earlier terms as small. This also allows the proof to reserve any fixed number of terms for higher orders.

## Search and verification

The search fixes denominations 1 through 5 and adds any four distinct integers from 6 through 52. All 178,365 choices were scored at a budget of four coins. Only the choice of 7, 14, 38 and 46 gives the maximum surplus 26. This is an exhaustive result for that finite class.

The [C++ search](src/search.cpp) adds the pair sumset to itself. The [integer check](src/integers.py) advances one term at a time by shifts of a bit vector. It checks every target below the width through order seven and generates the 29 intervals used for the seed.

The [rational check](src/rationals.py) instead fixes the multiplicities of the four large coins and merges intervals. It verifies the payment certificate by set addition, computes minimum coin counts and reconstructs the total weight using exact fractions. Each program discovers the optimum independently.

At order eight the width is 85,720,776,768. Both checks use the digit decomposition at that size. The kernel checks the general proof for arbitrary orders without enumerating all those targets. The finite search establishes uniqueness within the search range. The formal proof of the infinite family needs only the winning witness.

## Source inventory and related methods

The [ranked catalogue](portal/RANKED.tsv) lists 343 entries in the source snapshot. The [full directory index](portal/ALL.tsv) covers 564 directories, including partial results. The bounded gap estimate is a partial result. The ranked entry on monotonicity of gaps concerns a different conjecture.

The [twenty most recent commits](portal/LOG20.txt) include many merges. The [history excluding merges](portal/NONMERGES.txt) identifies the mathematical changes. Several use related counting arguments.

| Source | Reduction |
| --- | --- |
| Fast Johnson–Lindenstrauss | A strict doubling constraint on integer exponents becomes an attainable recurrence $a' = 2a-1$. |
| Plagne on exact order | A collision between sumsets propagates to later lengths. Disjoint sets of differences must fit in a finite group. |
| Erdős 789 | Reduction modulo each group’s modulus kills outside terms. Large additive order forces equal signed counts inside. |
| Erdős 425 | Cross two factors to form ratios. Around a cycle they cancel, and distinct colours force distinct original integers. |
| Erdős 609 | Tensor products of half dimensional spaces convert control of overlaps into a dimension bound. |
| Primitive sets | Couplings with fixed marginals turn proper divisibility into a finite optimisation over nonnegative weights. |

Only the growing blocks and the digit construction enter the proof. The [source licence](portal/LICENSE) covers the catalogue material.
