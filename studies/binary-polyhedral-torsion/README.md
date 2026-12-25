# Binary polyhedral torsion: which primes appear for S_4, 2T and 2O

This study asks which primes show up in a family of exact integer matrices built from three small groups, and answers it with exact integer arithmetic and a short Lean proof. The new case is the binary octahedral group `2O` at element order 8. There, every prime `p = 7 mod 8` is excluded forever on the spinor half, and no fourth obstruction is needed to explain it.

## The question in plain words

Take a finite group `G` and an element `b`. Let `S_b = P_b + P_b^(-1) - 2I` act on the integer group ring `Z[G]` (a discrete second difference along `b`). Sandwich its powers between two difference operators `D_a = P_a - I` and `D_c = P_c - I`, giving `M_n = D_c S_b^n D_a`. The Smith normal form of `M_n` lists the torsion of its cokernel. Ask which primes ever divide that torsion as `n` grows.

## Results

| Group | Order of `b` | Primes that appear |
|---|---|---|
| `S_4` (24 elements) | 4 | every odd prime (torsion `2^n - 1` and `2^n + 1`) |
| `2T` (binary tetrahedral, 24) | 3, 4 | none above 3 |
| `2T` | 6 | infinitely many; 7 never appears |
| `2O` (binary octahedral, 48) | 3, 4, 6 | same as `2T` |
| `2O` | 8, even half | every odd prime (a copy of `S_4`) |
| `2O` | 8, odd (spinor) half | infinitely many; every `p = 7 mod 8` is excluded for all `n` |

On the spinor half of `2O`, the eigenvalues of `S_b` are the two roots of `x^2 + 4x + 2`, namely `-2 +- sqrt(2)`. The torsion is built from Pell numbers. Below 1000, that half excludes 50 primes: 43 are `7 mod 8`, and 7 more (41, 313, 353, 409, 457, 761, 809) are also never hit, as observed up to 997; no proof of that sparse pattern is given here. The full group `2O` still sees every odd prime, because the even half supplies them.

## Files

- `verify_binary_polyhedral_torsion.py`: exact checker. 13,786 checks, standard library only, no floats, no bare `assert`.
- `receipt.json`: the checker's output.
- `BinaryPolyhedralTorsion.lean`: Lean 4 proof of the arithmetic core. No Mathlib.
- `WHY_PEEL.md`: why the pattern holds and where the proofs stop.

## Run it

```
python3 -I -B verify_binary_polyhedral_torsion.py
python3 -I -O -B verify_binary_polyhedral_torsion.py
python3 -I -B -W error verify_binary_polyhedral_torsion.py
```

All three modes exit 0 with byte-identical output (SHA-256 `f1b677d9f0cfe908ba736619112d6768f109a76bf5f4ee6fea0ab225ad171898`).

Lean 4.37.1: `lake build`, then `lake env leanchecker --fresh BinaryPolyhedralTorsion`. The check exited 0. No Mathlib, no `sorry`, no custom axioms.

## What the Lean file proves

- The 48 doubled unit quaternions of `2O` (coordinates in `Z[sqrt 2]`) are distinct and closed under multiplication. Their orders are distributed 1, 1, 8, 18, 8, 12 over orders 1, 2, 3, 4, 6, 8. The 24 Hurwitz units inside form `2T` and are closed as well.
- `-2 +- sqrt(2)` are roots of `x^2 + 4x + 2`, and their ratio is the unit `3 - 2 sqrt(2)`.
- The Pell identity `H_n^2 - 2 P_n^2 = (-1)^n` for all `n`.
- For every prime `p = 7 mod 8` below 200 and all `n`, `p` does not divide the torsion factor `A(n)`. For every prime `p = 3 mod 4` with `5 <= p < 200`, `p` does not divide `3 H_(2n) - 1`.
- 7 never divides the two `2T` order-6 families. Every odd prime below 200 divides some `2^k - 1`.

## Limits

- The Smith normal forms are checked in Python, not Lean.
- The exclusion of all `p = 7 mod 8` is proved in Lean for primes below 200 and checked in Python for primes up to 997. The all-primes statement follows from the Pell identity and quadratic residues (see `WHY_PEEL.md`) and is not formalized as a single Lean theorem.
- Primes are tested for `n` up to the Pell period modulo `p`, which covers every `n` by periodicity.
