# Findings

## Finite groups

A subset is a yes or no question about elements, and `order` counts the elements of a subgroup. Quotients are built from cosets.

- `lagrange`: `|H| [G : H] = |G|` for every subgroup.

- `orderOf_dvd_size` and `pow_size`: the order of an element divides `|G|`, and `g ^ |G| = 1`.

- `isCyclic_of_prime` and `prime_order_iso`: a group of prime order `p` is cyclic, and isomorphic to the integers modulo `p`.

- `first_isomorphism`: `G / ker f` is isomorphic to the image of `f`. The second isomorphism theorem writes `HN / N` as the image of `H` in `G / N`.

- `correspondence_unique`: each subgroup of `G / N` comes from exactly one subgroup of `G` that contains `N`. The match keeps inclusion, normality and index.

- `normal_of_index_two`: a subgroup of index 2 is normal.

## Actions and the Sylow theorems

`orbit_stabilizer`, `burnside` and `class_equation` hold for every finite group. The class equation sums the indices of the centralizers over one representative for each class outside the center.

If a group of order `p^k` acts on a finite set, then the size of the set and the number of fixed points agree modulo `p` (`card_fixed_mod`). Four results follow from this.

- `dvd_order_center` and `one_lt_order_center`: a group of order `p^k` with `k ≥ 1` has a center whose order is divisible by `p`. `abelian_of_prime_sq` shows that groups of order `p^2` are abelian.

- `cauchy`: rotate the lists of `p` elements whose product is 1. The fixed lists repeat one element `g` with `g^p = 1`.

- `exists_larger`: let `H` have order `p^k` and let `p^(k+1)` divide `|G|`. Then `H` lies in a subgroup of order `p^(k+1)`. The proof uses `[N(H) : H] ≡ [G : H]` modulo `p`, and Cauchy's theorem in `N(H) / H`.

- `sylow_two_conjugate`: a Sylow `p`-subgroup `Q` acts on the cosets of another one, `P`. A fixed coset gives the element that conjugates `P` to `Q`.

Repeating `exists_larger` gives `sylow_one`, `sylow_two_containment` and the stronger `exists_subgroup_above`: every subgroup of order `p^k` lies in one of order `p^a` whenever `k ≤ a` and `p^a` divides `|G|`.

The third theorem has three parts. `sylow_three_dvd` shows that the number of Sylow `p`-subgroups divides `m`, where `|G| = p^v m` and `p` does not divide `m`. `sylow_three_mod` shows that this number is 1 modulo `p`. `sylow_three_unique` shows that it is 1 exactly when a Sylow `p`-subgroup is normal.

## Orders below 60

`not_simple_below_60` covers all 41 composite orders. Write `n_p` for the number of Sylow `p`-subgroups.

| Reason | Orders |
|---|---|
| Prime power, so the center is not trivial | 4, 8, 9, 16, 25, 27, 32, 49 |
| For some prime `p`, the only divisor of the order that is 1 modulo `p` is 1, so `n_p = 1` | 6, 10, 14, 15, 18, 20, 21, 22, 26, 28, 33, 34, 35, 38, 39, 40, 42, 44, 45, 46, 50, 51, 52, 54, 55, 57, 58 |
| For some prime `p`, every other candidate `d` for `n_p` has a factorial that the order does not divide, so a map to the permutations of `d` points has a kernel | 12, 24, 36, 48 |
| Counting elements of prime order | 30, 56 |

The middle two rows are one test, `sylowTest`. `counting_needed` proves that 30 and 56 fail it for every choice of primes, so the counting argument cannot be dropped from this proof.

General theorems cover whole families of orders for distinct primes `p`, `q`, `r`: `not_simple_pq`, `not_simple_p2q`, `not_simple_pqr` and `not_simple_prime_pow` for exponents of at least 2. `not_simple_pow_mul` covers `p^v q` when no `p^j` with `0 < j < v` is 1 modulo `q`.

`exists_normal_of_not_dvd` is the statement about kernels: if `|G|` does not divide `[G : H]!`, then `H` contains a normal subgroup of `G` other than the trivial one.

## The alternating groups

The sign is a homomorphism from the permutations of `n` points to the group with two elements, and `A_n` is its kernel. `size_perm_fin` gives `n!` permutations.

`classSizes_A5` computes the conjugacy classes of `A_5`. Besides the identity there are classes of 15, 20, 12 and 12 elements. A normal subgroup is a union of classes. `noDivisorSum_A5` checks that 1 plus some of these sizes divides 60 only for the sums 1 and 60. This gives `simple_A5`. `generated_A5` shows that the cycles of length three generate `A_5`.

`derived_A5` shows that `A_5` equals its own derived subgroup, so it is not solvable. For smaller groups, `solvable_below_60` uses induction. A nontrivial group of order below 60 is cyclic of prime order, or has a normal subgroup `N` with both `N` and `G / N` smaller. `solvable_of_extension` puts the two parts together.

So 60 is the smallest order of a group that is not solvable (`minimal_nonsolvable`), and the smallest order of a nonabelian simple group (`minimal_simple_nonabelian`).

`A_4` has a normal subgroup of order 4 (`normal_V4`, `order_V4`), so it is not simple. It has no subgroup of order 6 (`no_order_six_A4`): such a subgroup would have index 2 and would contain every square, but `A_4` has 9 squares.

## Small groups

`minimal_lagrangeConverse_failure` proves that 12 is the smallest order of a group that lacks a subgroup for some divisor of its order.

`minimal_nonabelian` proves that groups with at most five elements are abelian and that the permutations of three points are not.

`Q_8` and `D_4` both have 8 elements. The first has one element of order 2 and six of order 4 (`spectrum_Q8`). The second has five and two (`spectrum_D4`). Isomorphic groups have the same counts, so these two are different.

## Necklaces

`polya` counts colourings up to symmetry for any finite action: the number of classes times `|G|` is the sum of `k^c(g)`, where `c(g)` is the number of cycles of `g`.

`necklace_formula` gives `n N(n, k) = sum of k^gcd(n, a)` over `a = 0, ..., n - 1`. The two bracelet formulas add the reflections, for odd and for even `n`. `necklace_table` and `bracelet_table` write out the polynomials in `k` for `n = 1, ..., 12`.

For a prime `p` the first formula becomes `p N(p, k) = k^p + (p - 1) k`. Hence `p` divides `k^p - k`, which is Fermat's little theorem (`fermat_little`). `fermat_congruence` gets it from the congruence for fixed points instead.

## Short forms that need a correction

| Short form | What holds | Lean name |
|---|---|---|
| `A_n` has `n!/2` elements | This needs `n ≥ 2`. For `n = 0` and `n = 1` the group has one element | `size_alt`, `size_alt_small` |
| No choice of class sizes of `A_5` together with 1 sums to a divisor of 60 | The empty choice gives 1 and the full choice gives 60. No other choice gives a divisor | `noDivisorSum_A5` |
| The Sylow test and the action on cosets settle every composite order below 60 | They fail for 30 and 56 | `counting_needed` |
| Orders 40 and 42 need a count of elements | The Sylow 5-subgroup and the Sylow 7-subgroup are already normal | `not_simple_below_60` |
| The converse of Lagrange below 12 needs the list of small groups | Every proper divisor of a number below 12 is 1 or a prime power, so the first Sylow theorem is enough | `divisors_below_12`, `lagrangeConverse_below_12` |

## The checker

| Kind | An accepted certificate proves |
|---|---|
| 1 | the table is a group, and it is abelian or not as stated |
| 2 | the listed elements form a subgroup of the given index |
| 3 | the subgroup is normal and the quotient is isomorphic to the second group |
| 4 | the table is a group action with `k` orbits, and the fixed points add up to `k n` |
| 5 | the number of necklaces or bracelets |
| 6 | two Sylow `p`-subgroups are conjugate by the listed element, and the number of all of them |
| 7 | the group is not simple, because of the listed normal subgroup |
| 8 | no group of order `n` is simple |
| 9 | representatives and sizes of all conjugacy classes |
| 10 | every group of order `n` with the listed class sizes is simple |
| 11 | `d` divides the order of the group, and no subgroup has order `d` |
| 12 | two groups of the same order are not isomorphic, because of their element orders |
| 13 | the group is solvable in at most `k` steps |

`check_sound` proves these statements from the general theorems. `accepted_rows_valid` applies it to every accepted row of the comparison.

The 1200 random changes start from a fixed seed and are all different. The checkers refuse 1177 of them and accept 23, which are still true. All 48 fault codes occur among them, and also among the 48 stored certificates that were changed by hand.

Python confirms the 270 accepted statements in a second way, such as listing all subgroups or all colourings. Kinds 8 and 10 are the exception: there it only compares the order with a stored list of the orders of simple groups.

## Axioms

The audit lists 531 public theorems. Of these, 506 are theorems and 25 are proof fields of structures. 79 use no axiom. The others use only `propext`, `Classical.choice` and `Quot.sound`. The audit also scans all 1973 constants of the library and finds no other axiom.

## Limits

- The mathematics is classical, and no claim of novelty is made. Attributions are from memory.

- The orders of subgroups and the number of Sylow subgroups are defined with classical logic. They are not programs that compute these numbers for a given group.

- Simplicity is proved for `A_5` only. The general theorem for `A_n` with `n ≥ 5` is not stated.

- A certificate of kind 10 does not claim that a group with the listed class sizes exists.

- Soundness of the checker is proved. Completeness is not: a refused certificate may still describe a true statement. The checker accepts tables with up to 32 elements, and orders up to 700 where no table is needed.

- The agreement of the two checkers is established on the 1495 listed rows only.
