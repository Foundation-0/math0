# Fermat polygonal multiplicity: L(28) = 14,189,300,403,201

This study checks a claim about polygonal numbers: the smallest integer that is a polygonal number in 28 different ways is 14,189,300,403,201. This study reproduces and partially formalizes the reported witness and the first three statements. Minimality of the witness requires an exhaustive sieve whose original receipt is missing from this checkout.

## The problem in plain words

Fermat's polygonal number theorem says every integer is a sum of at most `s` polygonal numbers with `s` sides. A different question: in how many ways can one integer `N` itself be a polygonal number? Take `s` sides (`s >= 3`) and a rank `r >= 2`. Then `N` is an `s`-gonal number of rank `r` when `2N = r((s-2)r - (s-4))`. Rearranged, this says `r(r-1)` divides `2(N-r)` and `s = 2 + 2(N-r)/(r(r-1)) >= 3`. Let `A(N)` count the pairs `(s, r)` that work. `L(k)` is the smallest `N` with `A(N) = k`.

## What was checked

| # | Statement | Status | Evidence |
|---|---|---|---|
| 1 | `A(2^m) = tau(m) - 1` for `m >= 2` | verified | Lean proof for all `m`; Python for `m <= 64` |
| 2 | `A(2^m + 1) = tau(odd part of m)` for `m >= 1` | verified | Lean proof for all `m`; Python for `m <= 64` |
| 3 | density of `{N : A(N) >= k}` is at least `1/(8D^2)`, with `k = 3`, `D = 168` | verified by hand | the class is `N = 148 mod 168` (Lean) |
| 4 | `L(28) = 14,189,300,403,201` | partial replay | `A = 28` in Lean; minimality requires exhaustive C sieve and its receipt |

`tau(m)` is the number of divisors of `m`.

## Files

- `verify_hexagon_fermat.py`: exact integer checker, standard library only, no floats.
- `HexagonFermat.lean`: Lean 4 proof of statements 1, 2 and the class in 3, plus `A = 28` at the witness. No Mathlib.
- `sieve_l28.c`: the sieve that covers every integer up to the witness. The earlier author reported a 64-second run on a 16-thread CPU; the original run receipt was not committed.
- `sieve_l28_run.txt` (not included): the optional receipt for a fresh full native sieve, including a separately recorded successful exit status.
- `oeis_A063778.txt`, `oeis_A177025.txt`: OEIS data used as positive controls (the sieve recovers `L(26)` and `L(27)`).
- `WHY_PEEL.md`: why the statements hold, and what the check does not cover.

## Run it

```
python3 -I -B verify_hexagon_fermat.py
python3 -I -O -B verify_hexagon_fermat.py
python3 -I -B -W error verify_hexagon_fermat.py
```

The default Python run explicitly reports if the full native receipt is absent and checks the remaining sections, including a rank-2 positive control at N=3. The earlier output digest is not claimed for this corrected revision.

Lean 4.37.1: `lake build`, then `lake env leanchecker --fresh HexagonFermat`. The check exited 0. The theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Limits

- Minimality of `L(28)` is computational. It uses the filtering method from the paper and is not a Lean proof.
- When an actual native run receipt is supplied, the Python run validates it; it does not repeat the full sweep. Without it, the minimality claim is not independently replayed.
- The density bound is verified by hand, not in Lean.

## Credit

The witness is an upper bound that Husnain Raza added to OEIS A063778 in 2024. The statements come from Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer, [Fermat's Exact Polygonal Multiplicity Problem](https://hexagonmath.org/2612.04215v1), Hexagon 2612.04215v1 (19 Dec 2026), which already states L(28). This study is replication and partial formalization, not a new discovery.
