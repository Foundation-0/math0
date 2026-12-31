# Two patterns that permutations avoid equally often

This study answers a question about permutations, and checks the answer in Lean 4 using only the Lean core library. The answer is yes: two patterns can be avoided equally often at every size without being mirror images or inverses of each other.

## The question

Write a permutation as a set of cycles. Delete some entries, then rename the remaining ones 1, 2, 3 and so on, in order of size. Any permutation you can get this way is **contained** in the original one. If a pattern cannot be reached, the permutation **avoids** it.

Two patterns are **cycle-Wilf equivalent** when, for every n, equally many permutations of size n avoid each of them.

Some equivalences are easy. A pattern is always equivalent to its inverse, and to its reverse-complement, which renames each entry i as k + 1 - i. Elizalde, Quail and Rombach ask in [Question 7.1 of their December 2026 paper](https://arxiv.org/abs/2612.29990v1) whether there are any others. They report that there are none up to size 5.

## The answer

Yes. This pair has size 6:

- σ = (1)(2,3,4,6,5)

- τ = (1)(2,3,6,5,4)

It is one case of a general rule. Take any single cycle c. Raise its entries by one and add the fixed point 1. Do the same with the reverse-complement of c. The two patterns are always equivalent.

| Statement | Lean theorem |
|---|---|
| The answer to Question 7.1 is yes | `nontrivial_equivalence` |
| The same answer, stated with sizes of sets | `nontrivial_equivalence_sets` |
| The general rule, for every single cycle c | `cav_plus_rc` |
| A nontrivial pair exists for every size k >= 6 | `nontrivial_every_size` |
| The two patterns of size 6, entry by entry | `witness_values` |

## Why it is true

Fix a permutation π. Call an entry **active** if some smaller entry lies in a different cycle of π.

1. Suppose π contains the pattern built from c. The entry playing the fixed point lies in one cycle. The entries playing c lie together in another cycle and are all larger. So every entry playing c is active.

2. Conversely, take active entries from one cycle that form a copy of c. The smallest of them has a smaller entry in another cycle, and that entry can play the fixed point.

3. Inside each cycle of π, reverse the order of the active entries: swap the smallest with the largest, the second smallest with the second largest, and so on. Leave every other entry alone.

4. This changes no cycle as a set, so the active entries stay the same. Doing it twice gives π back. It turns every copy of c among the active entries into a copy of the reverse-complement of c.

So the map pairs up the permutations avoiding one pattern with those avoiding the other, for every n.

The pair is not one of the easy cases. Taking the reverse-complement moves the fixed point from 1 to 6, so it cannot turn σ into τ. The inverse of σ is (1)(2,5,6,4,3), which is not τ.

## Earlier work

This is not the first proof. A search on 28 December 2026 found three earlier written answers, all with this pair:

- [Caleshu/math-conjectures](https://github.com/Caleshu/math-conjectures/blob/main/ResearchNotes/CycleWilfNontrivial.md), 21 December 2026, with the same rule and the same map.

- [blakestone-x/math](https://github.com/blakestone-x/math/blob/main/Cycle-Wilf-Equivalence/nontrivial-single-pattern-equivalence-4415/theorem.md), 22 December 2026, by counting instead of a map. It also covers several fixed points.

- [Matthew-Eucaristo/math-problems](https://github.com/Matthew-Eucaristo/math-problems/tree/main/problems/cycle-reflection), 26 December 2026, with a more general rule. Its Lean file checks the order reversal for a fixed choice of positions. Its text says that the link to cycles is outside the Lean proof.

We worked out the argument here before finding these. What this study adds is a complete Lean proof, from the definition of containment to the equal counts for every n. We found no other complete Lean proof, but the search was limited.

## Is the Lean statement the right one?

`CycleWilf/Defs.lean` follows the statement in [formal-conjectures pull request 12709](https://github.com/google-deepmind/formal-conjectures/pull/12709). That file uses Mathlib, so these parts had to be replaced:

| In the pull request | Here |
|---|---|
| `Equiv.Perm (Fin n)` | `Perm n`, a map with a two-sided inverse |
| `π^[t] x` | `iter π t x` |
| `y ∉ Set.range f` | `¬ ∃ l, f l = y` |
| `Fin.revPerm` | `revPerm` |
| `ncard` of the avoiding set | `cav n σ` |

`cav n σ` is the length of an explicit list. The theorem `isCard_cav` proves that this list holds each avoiding permutation exactly once, and `IsCard.unique` proves that a set has only one size. The match with the Mathlib statement was checked by reading. It is not itself a Lean theorem.

Lean counts entries from 0, so σ appears there as the list 0, 2, 3, 5, 1, 4.

## Checking it

You need Lean 4.37.1, Python 3.10 or later, and a C++17 compiler.

```sh
lake build --wfail
lake env lean AxiomAudit.lean
lake env leanchecker --fresh CycleWilf
python3 -I -B src/check_bijection.py 8
g++ -O3 -std=c++17 -o /tmp/count src/count.cpp
for i in 0 1 2 3 4 5 6 7 8; do /tmp/count 9 $i; done
```

The audit looks at every declaration in the package. It fails if any of them uses an axiom other than `propext` and `Quot.sound`, or if a proof file imports anything beyond Lean's `Init`.

The Python script tests the map on every permutation up to n = 8, for all 24 cycles of length 5. The C++ program does not use the map. It counts from the definition, and the last line above splits the count for n = 9 by the first value. Add up the columns to get this table:

| n | Permutations | Avoid σ | Avoid τ |
|---|---|---|---|
| 7 | 5,040 | 5,003 | 5,003 |
| 8 | 40,320 | 39,435 | 39,435 |
| 9 | 362,880 | 345,228 | 345,228 |
| 10 | 3,628,800 | 3,305,832 | 3,305,832 |
| 11 | 39,916,800 | 34,229,403 | 34,229,403 |

These counts are a cross-check only. The Lean proof covers every n and does not rely on them.
