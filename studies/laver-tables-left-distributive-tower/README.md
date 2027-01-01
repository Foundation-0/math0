# Laver tables: existence, uniqueness, periods and the tower

A Laver table is a finite multiplication table on the numbers `1` to `2^m`. It is the only one that satisfies `a * 1 = a + 1` (going round at `2^m`) and the left distributive law `a * (b * c) = (a * b) * (a * c)`.

This package proves the basic theory of these tables in Lean 4, for every `m`. It uses only the core library. A separate Python program rebuilds the tables with plain integers and checks the same facts.

In the code the residue `0` stands for `2^m`.

## What is proved

| Statement | Scope | Lean name |
|---|---|---|
| The table exists and is unique | every `m` | `A.exists_unique` |
| The one-step rule `a * (b + 1) = (a * b) * (a + 1)` already forces the full law | every `m` | `A.isLaver_iff_isRec` |
| A cyclic left distributive table with `N` elements exists only for `N = 2^m` | every `N > 0` | `cyclicLD_exists_iff` |
| Each row repeats with a period that is a power of two, and climbs strictly inside one period | every `m` | `per_two_pow`, `laverMul_periodic`, `laverMul_strictMono` |
| Reduction from a larger table to a smaller one is a homomorphism | every `m ≤ n` | `A.red_mul` |
| From `A_m` to `A_{m+1}` a period stays the same or doubles, and one threshold decides which | every `m` | `per_dichotomy`, `threshold` |
| The inverse limit is left distributive, projects onto every table, and is in bijection with the 2-adic integers | the limit | `Lim.mul_leftDistrib`, `Lim.proj_mul`, `Lim.digits_bijective` |
| Order, successor, divisibility, binary digits and addition of positions are defined from `*` alone | every `m`, and the limit | `A.add_iff`, `Lim.add_iff` |
| The periods of `1` in `A_0` to `A_9` are 1, 1, 2, 4, 4, 8, 8, 8, 8, 16 | these ten tables | `per_one_table` |
| Changing any single entry of `A_2` or `A_3` breaks the law | these two tables | `A.mutate_two`, `A.mutate_three` |

`FINDINGS.md` gives the exact statements, the corrections made along the way, and the limits.

## What is not proved

- Whether the period of `1` grows without bound. The only known proof uses a very large cardinal axiom. `Lim.period_one_unbounded_iff` states an exact equivalent and proves neither side.
- That the limit interprets all of second-order arithmetic. Multiplication of positions is not defined here.
- Anything about the period of `1` beyond `A_9`, except that it is a multiple of `16` from there on.

## Reproduce

You need the Lean version named in `lean-toolchain` and Python 3.10 or later.

```sh
lake build --wfail
lake env leanchecker --fresh -v LaverTablesTower
lake env lean AxiomAudit.lean | diff - lean_axioms_receipt.txt
python3 -I -B verify_independent.py | diff - verifier_receipt.txt
sha256sum -c SHA256SUMS
```

The build takes about 20 seconds on a desktop machine, and `leanchecker` about a minute. `leanchecker` ships with the Lean toolchain.

## Files

| Path | Content |
|---|---|
| `LaverTablesTower/` | the Lean modules |
| `AxiomAudit.lean`, `lean_axioms_receipt.txt` | axioms used by each of the 373 public theorems |
| `verify_independent.py`, `verifier_receipt.txt` | 19 exact checks and 41 corrupted inputs, all rejected |
| `FINDINGS.md` | statements, corrections, limits |

## Relation to the companion study

Six modules (`Row`, `Compose`, `Absorb`, `Shift`, `Bound`, `Mask`) are taken with small changes from `studies/laver-inverse-limit-second-order-arithmetic`. They give existence of the tables and the partition lemma for masks. `Idempotent` and parts of `Limit` and `Definable` also start from that study.

The other modules are new here: uniqueness, the order theorem, periods and thresholds, the tower and its sections, the action on positions, the maximal mask criterion, the finite versions of the formulas, the certified first rows, and the rigidity results.
