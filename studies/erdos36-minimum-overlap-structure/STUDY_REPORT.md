# Erdős Problem 36, minimum overlap constant μ: report

**No record.** Our bounds are 0.3806 < μ < 0.380882362. The public table (read 31 December 2026) has 0.38076031 < μ < 0.380854837.
The provisionally identified results are on the structure of lower-bound proofs: Theorems 2, 5, 6 and 7 of `MANUSCRIPT.md`.

## Results

| Theorem | Statement | Tag |
|---|---|---|
| 1 | μ > 0.3806; 45 certificates, 203 leaves, five moments | N0, independent proof |
| 2 | ∫f cos πx = 0 implies max M_f > 0.41; this covers f(x) + f(−x) = 1 | N1_prov |
| 3 | max M_f ≤ 0.38089 implies E ∈ [0, 0.006], a₂ ∈ [0.375, 0.403], b₂ ∈ [−0.0075, 0.015], up to symmetry | N0 in kind |
| 4 | μ < 0.380882362; 1200 equal steps, not even. Our best even function: below 0.380907440 with 160 steps | N0, own witness |
| 5 | Random sets: V_n = 3/4, 1, 47/36, 27/17, 411/218, 991/452, 2333/936 for n = 2,…,8, all with dual proofs | N1_prov |
| 6 | Objective max_k 𝔼M_k. n = 5: pairs with semidefinite covariance allow 111089/70000 < 27/17, triples force 27/17, so triples give a strictly stronger lower bound for this objective (this does not compare feasible sets). n = 6: triples allow 111/59 < 411/218 | N1_prov, cuts N0 |
| 7 | Let B be the box of half-width 10⁻⁶ around (E, a₂, b₂) = (0, 0.3898434, 0). Every convex set of pairs (f, M) that contains (f, M_f) for all admissible f with moments in B contains a pair with sup M < 0.38072 | N1_prov |

No result has the tag N2_prov. Nothing has been refereed. N1_prov means that a short search did not find the result.

## Comparison with other bounds

Upper bounds are rounded up, lower bounds are rounded down. Sources are listed in Section 7 of `MANUSCRIPT.md`.

| | Lower | Upper |
|---|---|---|
| This study | 0.3806 | 0.380882362 |
| Haugland 1996, printed as 0.382002… | | 0.382003 |
| White 2022 / Haugland 2016 (reported upper bound 0.3809268534330870) | 0.379005 | 0.380927 |
| Georgiev, Gómez-Serrano, Tao and Wagner 2025 | | 0.380924 |
| Wetch 2026, recorded by MathWorld | 0.380627425 | |
| Public table, 31 December 2026 (marked provisional there) | 0.38076031 | 0.380854837 |

## What Theorem 7 says, and what it does not say

It obstructs a single convex relaxation that is valid throughout B, projections of larger convex sets included. Conditions on pairs, triples
and all higher correlations do not change this, because they also hold for averages. Without any case distinction the same argument gives
2333/7488 < 0.3116 (Theorem 5).

It says nothing about proofs in which no single convex case contains all the functions used. Examples are cases by other moments, cases with a
boundary through B, a separate proof for each exact triple of moments, and arguments that are not convex. Neither 2333/7488 nor 0.38072 is
claimed to be the exact infimum over the convex hull.

## Verification

106 checks pass, and 204 mutants are killed: 0 survivors, 0 misattributed, 0 exception-only, 0 invalid. The mutants include seventeen changes
from two independent reviews that earlier versions of the verifier had accepted. The verifier gives identical output in three interpreter
modes. It uses integers and fractions only, and it checks its tables, coefficients and integrals against a second computation.
Errors of computed moments are propagated through the tests of the certified inequalities and of B. `run_r4.py --check` repeats everything and compares each
printed bound, in its own row or statement, with its fraction or its noted source value.

## Limits

* Clean room: no code or data from other projects. Public pages were read for numbers and credits only.
* The search for earlier work was short. A public ceiling result from a mixture of even functions is close to Theorem 7 and is credited.
* Not done: the convergence exponent for N steps.

## Next steps

1. Find the moments that lower the obstruction of Theorem 7 fastest, and compute it for boxes in four and five moments.
2. Decide whether the gap between the two bounds for n = 5 in Theorem 6 remains for n → ∞.
3. Even minimiser: shrink the box of Theorem 3 in E and b₂.
