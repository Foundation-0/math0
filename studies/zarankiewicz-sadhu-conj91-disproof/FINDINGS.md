# Findings

## The conjecture and its failure

The source paper is Ankan Sadhu, "A congruence obstruction to Roman's bound for Zarankiewicz numbers", Discrete Mathematics 350 (2027), 115552, arXiv:2608.07607v2 (https://arxiv.org/abs/2608.07607v2).

Write z(m, n; s, t) for the maximum number of ones in an m by n binary matrix with no all-one s by t submatrix. With columns viewed as row subsets, every s-subset of rows may occur in at most t-1 columns. Put T = (t-1) * C(m, s) / (s+1).

Conjecture 9.1 of that paper predicts, for odd s in the situation of its Theorem B, with 1 <= c <= sT/(s+2), c congruent to (s+1)/2 modulo s, and the corresponding s-(m, s+1, t-1) design available, that z(m, T-c; s, t) = Rom(m, T-c) - 1, where Theorem A gives Rom(m, T-c) = (s+1)(T-c) + floor(2c/s).

## Exact counterexample parameters

At (m, n, s, t) = (10, 61, 3, 6) every quoted hypothesis holds:

| Hypothesis | Required | Actual | Verdict |
|---|---|---|---|
| s odd, s >= 3 | yes | 3 | holds |
| t >= 2 | yes | 6 | holds |
| m >= s+2 | yes | 10 >= 5 | holds |
| T integral | (t-1)C(m,s)/(s+1) | 5*120/4 = 150 | holds |
| c range | 1 <= c <= sT/(s+2) | 1 <= 89 <= 90 | holds |
| residue class | c = (s+1)/2 mod s | 89 mod 3 = 2 | holds |
| Theorem B(7): 1 <= sigma(r) < d | d = gcd(3, 6) = 3 | sigma(2) = 2 | holds |
| Theorem B(7): m*mu != s*sigma(r) | mu = 5*C(9,2) mod 3 = 0 | 0 != 6 | holds |
| design available | simple 3-(10, 4, 5) | exists, 150 blocks | holds |

Theorem A then gives Rom(10, 61) = 4*61 + floor(178/3) = 244 + 59 = 303, so the conjecture predicts z(10, 61; 3, 6) = 302. The verified value is 301, one below the conjectured equality.

## Verified results

- z(10, 61; 3, 6) = 301. A 61-column witness with 301 ones and maximum triple multiplicity 5 gives the lower bound; a universal counting argument gives the upper bound 301.

- z(10, 61+36j; 3, 6+3j) = 301+180j for every j >= 0. Each extension block adds 36 columns, 180 ones, and exactly three occurrences of every row triple.

- 119 <= z(10, 25; 3, 3) <= 121 < 122, a second counterexample in the symmetric case. The exact value among 119, 120, 121 is undetermined.

- The hypothetical 302-one profile (5 columns of size 4, 54 of size 5, 2 of size 6) satisfies the triple budget and every applicable Davies-Gill-Horsley linear constraint. The refutation needs an additional local obstruction: saturation forces 3a + 6b + 10c = 36*(t-1) at each row, which modulo 3 forces every row to lie in a multiple of 3 six-columns, while only two six-columns exist.

## Hypothesis audit verdict

All hypotheses of Theorem A, Theorem B, and Conjecture 9.1, as quoted in the source report, were checked against the primary text on arXiv and by exact arithmetic. They all hold at (10, 61, 3, 6) and at (10, 25, 3, 3). The counterexample stands under the strict simple-design interpretation for those two cases.

Caveats, stated as facts:

- A simple 3-(10, 4, lambda) design needs 30*lambda distinct quadruples out of 210, so lambda <= 7. For family members with j >= 1 the design hypothesis of the conjecture fails under the simple-design reading (lambda >= 8), so those members refute the predicted equality only if designs with repeated blocks count. The source report makes the same restriction.

- The full primary text of Conjecture 9.1, the sigma(r) formula, and the definition of admissible m could not be fetched in full during this audit (the retrieval tool truncates long documents). The audit relies on the fetched Theorem A and Theorem B text plus three independent secondary renderings of Conjecture 9.1, which all agree with the source report's quote.

- Worldwide priority is not established. No indexed refutation of the conjecture was found, but a comprehensive MathSciNet and zbMATH review remains outstanding.
