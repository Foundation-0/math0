# Findings

Notation: `A_m` is the table with `2^m` elements, and `0` stands for `2^m`. The period of `a` is the first `b ≥ 1` with `a * b = 0`. All Lean names are in the namespace `LaverTablesTower`.

## Results for every `m`

### Existence and uniqueness

- `A.exists_unique`: exactly one operation on `2^m` elements satisfies left distributivity and `a * 1 = a + 1`.

- `A.isLaver_iff_isRec`: given `a * 1 = a + 1`, the case `c = 1` of the law implies the whole law.

- `cyclicLD_exists_iff`: a left distributive operation on `N > 0` cyclic elements with `a * 1 = a + 1` exists exactly when `N` is a power of two.

- `A.zero_mul`, `A.mul_zero`: `0 * x = x` and `x * 0 = 0` for every `x`.

### Periods

- `per_two_pow`, `laverMul_eq_zero_iff`: the period is a power of two, and `a * b = 0` exactly when the period divides `b`.

- `laverMul_strictMono`, `top_mono`: inside one period the entries increase strictly, and the last one is `2^m`.

- `per_eq_top_iff`, `per_le_half`: only `0` has period `2^m`. Every other period is at most `2^(m-1)`.

- `per_dvd_zeros`: the period of `a` divides two to the number of zeros among the `m` binary digits of `a`.

### The tower

- `A.red_mul`, `A.red_unique`: reduction modulo `2^m` is a homomorphism, and the only one that sends `1` to `1`.

- `A.lift_mul`, `A.red_lift`: `a ↦ a + 2^m` on `1` to `2^m` embeds `A_m` in `A_{m+1}`, and reduction undoes it.

- `per_dvd_succ`, `per_dichotomy`: the old period divides the new one, and the new one is equal to it or twice as large.

- `threshold`, `threshold_unique`: one old period of a lifted row is the old row, with `2^m` added after a single position `t`.

- `threshold_doubles`: the period doubles exactly when `t` is the whole old period.

### Composition

The operation is `a ∘ b = a * (b + 1) - 1`. It is the only `c` with `c * x = a * (b * x)` for all `x`, so it is defined from `*` without constants (`A.isComp_iff`, `A.succ_comp`).

- `A.comp_assoc`, `A.zero_comp`, `A.comp_zero`: it is a monoid with unit `0`.

- `A.comp_exchange`: `a ∘ b = (a * b) ∘ a`.

- `A.mul_comp`: `a * (b ∘ c) = (a * b) ∘ (a * c)`.

- `A.idem_iff`: its idempotents are exactly `2^m - 2^k` for `0 ≤ k ≤ m`. The case `k = m` is the unit.

### The action on positions

Write `e_k` for `2^m - 2^k`, the code of position `k`. Every row sends codes to codes (`A.mul_code`), so each `a` acts on positions by `a * e_k = e_(act a k)`.

- `A.le_act`, `A.act_strictMono`: positions never move down, and the action increases strictly until it reaches `m`.

- `A.act_eq_top_iff`: `act a k = m` exactly when the period of `a` divides `2^k`.

- `A.act_exact`: if `2^k` is the exact power of two in `b`, then `2^(act a k)` is the exact power in `a * b`, as long as `act a k < m`.

- `A.act_comp`, `A.act_red`: composition becomes composition of actions, and reduction cuts the action off at `m`.

This is the finite counterpart of an elementary embedding moving its critical points.

### Definability

The formulas use one binary operation and equality. The same formulas work in every `A_m` and in the limit, because both are instances of one structure, `Reading`.

| Notion | Formula | `A_m` | Limit |
|---|---|---|---|
| `c = a ∘ b` | `∀x, c*x = a*(b*x)` | `A.isComp_iff` | `Lim.isComp_iff` |
| `j ≤ k` | `e_j = e_j ∘ e_k` | `A.le_iff` | `Lim.le_iff` |
| next position | least larger idempotent, unit allowed | `A.next_iff` | `Lim.next_iff` |
| `2^k` divides `x` | `e_k = e_k ∘ x` | `A.divides_iff` | `Lim.divides_iff` |
| digit `k` of `x` is 1 | `e_k ∘ x = e_(k+1) ∘ x` | `A.digit_iff` | `Lim.digit_iff` |
| `x = 2^k` | its only digit is `k` | `A.pow_iff` | `Lim.pow_iff` |
| `i + j = k` | a split into two maximal masks | `A.add_iff` | `Lim.add_iff` |

As a consequence neither structure has a nontrivial automorphism (`A.rigid`, `Lim.rigid`).

### Masks without carries

- `A.comp_extends`: every binary digit of `a` is still a digit of `a ∘ b`.

- `A.code_comp_val`: `e_k ∘ x = e_k + (x mod 2^k)`, an addition with no carries.

- `A.maximal_iff_per`: call `a` maximal if `a ∘ u` reaches every number whose digits contain those of `a`. This holds exactly when the period is two to the number of zeros of `a`.

- `A.per_mul_per`: if `a + b = 2^m - 1`, the product of the two periods divides `2^m`. It equals `2^m` exactly when both are maximal.

- `A.partition`: for every `i + j = m` such a split exists, with periods `2^i` and `2^j`. This is how addition of positions is encoded.

## Results in the limit

- `Lim.mul_leftDistrib`, `Lim.mul_one`: coordinatewise multiplication is left distributive, and `x * 1 = x + 1`.

- `Lim.proj_mul`, `Lim.proj_surjective`, `Lim.lift_unique`: projections are surjective homomorphisms, and the limit has the usual universal property.

- `Lim.digits_bijective`: digit expansion is a bijection with infinite binary sequences, the standard digit form of the 2-adic integers.

- `Lim.comprehension`: every set of positions is the digit set of exactly one element.

## Certified finite values

| `m` | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|---|---|
| period of `1` | 1 | 1 | 2 | 4 | 4 | 8 | 8 | 8 | 8 | 16 |
| maximal masks (Python only) | 1 | 2 | 4 | 8 | 14 | 24 | 38 | 58 | 84 | |

The Lean values come from a stored table evaluated by the kernel. `rows_spec` proves that the stored table agrees with the real one. The full first rows for `A_3` to `A_9` are `first_row_three` to `first_row_nine`.

## Rigidity and failures

- `A.violates`: for every `m`, a different table with `a * 1 = a + 1` breaks the law on some triple `(a, b, 1)`.

- `A.mutate_not_LD`: for every `m`, changing one entry outside the column of `1` breaks the law.

- `A.mutate_two`, `A.mutate_three`: in `A_2` and `A_3` this also holds for the column of `1`.

- `A.cyc_fails`: for `m ≥ 1`, addition modulo `2^m` fails on `(1, 1, 1)`.

- `A.flat_fails`: for `m ≥ 1`, the table `a * b = a + 1` fails on `(0, 0, 0)`.

## Statements that needed correction

1. **The position codes are `2^m - 2^k`, not `2^k`.** The element `2^k` does not have period `2^(m-k)`: in `A_3` the elements 1, 2 and 4 all have period 4 (`per_powers_three`). The code of `k` has period exactly `2^k` (`per_code`). The element `2^k` itself is still definable through its digits.

2. **Composition is not `a * b`.** The correct formula shifts by one on both sides.

3. **The top digit needs care in a finite table.** If the unit is not allowed as the next position, the digit formula is true for every element at position `m - 1` (`A.digitNum_top`). In the limit this problem does not occur, since every position has a next one.

4. **Single changes in `A_1` can keep the law.** Exactly two do, both in the column of `1` (`A.mutate_one`). The claim is true from `A_2` on for the tables checked: Lean covers `A_2` and `A_3`, and Python also covers `A_4`.

5. **Strict increase needs the convention that `0` means `2^m`.** With the residue `0` read as zero, the last entry of each period is a drop.

## The gap between finite tables and the limit

- In `A_m` addition of positions is partial. If `i + j > m`, no idempotent codes the sum (`A.add_overflow`). In the limit it is total (`Lim.add_total`).

- In `A_m` every row sends some code to the unit. In the limit, `1 * (-2^k)` is never the unit if and only if the periods of `1` in the tables are unbounded (`Lim.period_one_unbounded_iff`).

The second item is the point where the elementary theory stops. Laver derived unbounded periods from a large cardinal axiom. Dougherty and Jech showed that primitive recursive arithmetic cannot prove it. Dougherty also gave an enormous lower bound for the first table in which the period of `1` is 32. None of these three facts is proved or used here.

## Limits

- **Grade N0** (known mathematics): existence, uniqueness, periods, the tower, composition, idempotents and the classification of maximal masks. See Laver (1992, 1995), Dougherty and Jech (1997), Drápal, Dehornoy's book on braids and self-distributivity, and Biane's work on binary partitions.

- **Grade N1** (at most a new form): the Lean development, the single set of formulas valid in finite tables and in the limit, and the product law as stated. No literature search was made for this study, so no priority is claimed.

- Multiplication of positions is not defined here. A full interpretation of second-order arithmetic needs it, and also a translation in the other direction.

- The bijection with the 2-adic integers is a bijection of sets, compatible with residues modulo every `2^m` and with adding 1. No claim is made that `*` is a polynomial or a ring operation.

- The rigidity statement for the column of `1` is proved for `A_2` and `A_3` only.

- Python alone supports the counts of maximal masks, the case `A_4` of the single change test, and the direct evaluation of the formulas for `m ≤ 4`.

## Evidence

- 373 public theorems, of which 346 are stated as theorems and 27 are generated from structures (fields and extensionality). Of the 373, 27 use no axioms. The rest use only `propext`, `Classical.choice` and `Quot.sound`.

- The Python program does not read the tables from Lean. It uses a recursion on the numbers `1` to `2^m`, then compares the result with the mask recursion used in Lean for `m ≤ 9`.

- The distributive law is checked on all triples up to `A_8`, which has 256 elements.

- 41 corrupted tables or claims are given to the checks. All are rejected.
