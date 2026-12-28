# Findings

All statements below are theorems in Lean unless a line says otherwise. Names in code style are theorem names.

## Continued fractions

For quotients `a₀, a₁, ...` the product of the matrices `(aₖ 1; 1 0)` is `(pₙ pₙ₋₁; qₙ qₙ₋₁)` (`mat_quotients`). Its determinant gives `pₙ qₙ₋₁ - pₙ₋₁ qₙ = (-1)ⁿ⁻¹` (`convergent_det`), so each convergent is in lowest terms (`convergent_coprime`) and neighbours differ by exactly `1/(qₙ qₙ₋₁)` (`convergent_gap`).

Let `x` be a finite continued fraction and `n` an index before the last one.

- Convergents of even index lie below `x` and those of odd index lie above (`even_convergent_le`, `odd_convergent_ge`).

- If `0 < s < qₙ₊₁`, then `|s x - r| ≥ |qₙ x - pₙ|` for every integer `r` (`best_approximation`).

- If `r/s` is strictly closer to `x` than `pₙ/qₙ`, then `2 s > qₙ₊₁` (`closer_needs_larger_denominator`). The value `2 s = qₙ₊₁ + 1` occurs (`barrier_sharp`).

- A fraction strictly between two neighbouring convergents has denominator at least `qₙ + qₙ₊₁` (`semiconvergent_barrier`), and the mediant attains this (`mediant_between`).

If `√d = [a₀; w, 2a₀, ...]` with `w` a palindrome, the convergent before `2a₀` satisfies `p² - d q² = (-1)^(|w|+1)` (`palindrome_pell`). The kernel confirms the palindrome law for every nonsquare `d < 200` (`periodCheck_below_200`).

## Pell equations

Composition of solutions follows the Brahmagupta-Bhaskara identity (`brahmagupta`) and makes them a commutative group. One solution with `x > 1` and `y > 0` yields solutions beyond every bound (`pell_infinite`).

- Every solution with `x > 0` and `y ≥ 0` is a power of the least one (`solutions_are_powers`).

- Every positive solution of the negative equation is an odd power of the least one (`negative_solutions_are_odd_powers`).

- Squaring the least negative solution gives the least positive solution (`fundamental_of_negative`).

The last statement settles `d = 61`. The kernel checks `29718² - 61 · 3805² = -1` and scans the 3804 smaller values of `y`. Squaring then proves that `(1766319049, 226153980)` is the least solution of the positive equation, with no search up to that size (`pos_61`).

| d | Least solution, norm 1 | Least solution, norm -1 |
| --- | --- | --- |
| 2 | (3, 2) | (1, 1) |
| 3 | (2, 1) | none |
| 5 | (9, 4) | (2, 1) |
| 6 | (5, 2) | none |
| 7 | (8, 3) | none |
| 10 | (19, 6) | (3, 1) |
| 11 | (10, 3) | none |
| 13 | (649, 180) | (18, 5) |
| 14 | (15, 4) | none |
| 17 | (33, 8) | (4, 1) |
| 19 | (170, 39) | none |
| 21 | (55, 12) | none |
| 29 | (9801, 1820) | (70, 13) |
| 41 | (2049, 320) | (32, 5) |
| 46 | (24335, 3588) | none |
| 53 | (66249, 9100) | (182, 25) |
| 61 | (1766319049, 226153980) | (29718, 3805) |

Every "none" follows from the second obstruction below, because each of these `d` has a prime factor `3 (mod 4)`.

The equation `x² - d y² = -1` has no solution when `4` divides `d` (`no_negative_pell_of_four_dvd`) or when a prime `q ≡ 3 (mod 4)` divides `d` (`no_negative_pell_of_prime`).

## Quadratic reciprocity

The law holds for all distinct odd primes (`quadratic_reciprocity`). The proof pairs residues for Wilson's theorem and Euler's criterion, counts sign changes for Gauss's lemma, and counts lattice points in a rectangle for the final step (`lattice_count`).

Three consequences are stated as conditions on `p`. For an odd prime `p`, `-1` is a square exactly when `p ≡ 1 (mod 4)`, and `2` is a square exactly when `p ≡ ±1 (mod 8)`. For a prime `p > 3`, `-3` is a square exactly when `p ≡ 1 (mod 3)`.

## Sums of squares

Rounded division leaves a remainder with `2 N(r) ≤ N(b)` in the Gaussian integers (`gaussian_division`) and `4 N(r) ≤ 3 N(b)` in the Eisenstein integers (`eisenstein_division`). There are four Gaussian units and six Eisenstein units.

- A prime stays irreducible in the Gaussian integers exactly when it is `3 (mod 4)` (`gaussian_irreducible_iff`).

- A prime stays irreducible in the Eisenstein integers exactly when it is `2 (mod 3)` (`eisenstein_irreducible_iff`).

- A positive integer is a sum of two squares exactly when every prime `3 (mod 4)` divides it to an even power (`sum_two_squares_iff`).

- A positive integer has the form `a² + a b + b²` exactly when every prime `2 (mod 3)` divides it to an even power (`loeschian_iff`).

- The two positive squares that add to a prime are unique up to order (`two_squares_unique`).

- No number `4^a (8 b + 7)` is a sum of three squares (`three_square_obstruction`).

## Statements that needed a correction

| Common form | Problem | Form proved here |
| --- | --- | --- |
| Denominators grow strictly | `q₀ = q₁ = 1` when `a₁ = 1` | Never decreasing, and strict from `q₁` on |
| A closer fraction has `s > qₙ` | `1/1` is closer to `2/3` than `0/1` | `2 s > qₙ₊₁` always, and `s > qₙ` when `qₙ < qₙ₊₁` |
| No Pell solutions for `d = m²` | `d = 0` allows every `y` | Only `(±1, 0)` when `m ≠ 0` |

The two obstructions do not decide the negative equation. The number `34 = 2 · 17` passes both tests, and `x² - 34 y² = -1` still has no solution (`no_negative_pell_34`). The proof compares a supposed least negative solution with the least positive solution `(35, 6)`. The Python search finds that the only such nonsquare `d` below 200 are 34, 146, 178 and 194.

## Agreement of the two checkers

`check_sound` proves that every accepted certificate establishes its claim. The refusal `notPrime` is also proved truthful (`notPrime_truthful`).

The stored suite has 143 certificates: 83 accepted and 60 tampered or malformed. It covers all 30 fault codes. The 1200 random mutants are distinct from each other and from the stored suite, and they reach 29 of the 30 codes; `evenPrime` occurs only in the stored suite. 82 mutants are accepted, because some changes give another valid certificate.

The Python verdicts are written into Lean as data. The theorems `suite_agree` and `mutants1_agree` to `mutants6_agree` make the kernel evaluate the Lean checker on all 1343 rows, including the exact fault code. One changed verdict stops the build. The control `suite_control` confirms that no row agrees after every verdict is altered.

## Audit

The Lean sources contain 352 theorems. 40 use no axiom at all, and the others use only `propext`, `Classical.choice` and `Quot.sound`. The kernel certificates use `decide +kernel`, which adds no axiom.

Python repeats the main results by direct search. The ranges are reciprocity for all odd primes below 200, best approximation for all fractions with denominator below 40, the palindrome law for `d < 200`, and the square forms for `n ≤ 2000`.

## Limits

- The theorems are classical. The contribution is a self-contained formal proof in one small package.

- Lean proves that a Pell solution exists for every nonsquare `d < 200` (`pell_solvable_below_200`). Existence for every nonsquare `d` is not proved here.

- The palindrome identities assume a palindromic period. The general theorem that every `√d` has one is not proved, only the cases `d < 200`.

- Lean proves that `4^a (8 b + 7)` is never a sum of three squares. The converse is checked by Python up to 2000 and is not proved.

- Values `x` in the approximation theorems are finite continued fractions, so they are rational.

- JSON parsing happens in Python. The Lean checker sees a value that is neither an integer nor a list of integers as one constructor, `other`, and every unknown kind as `unknown`.
