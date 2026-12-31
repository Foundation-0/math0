# Glennie G8 on spin-1 triples of the Albert algebra: the global supremum is 4/27

This study proves that the Glennie degree-eight identity G8, contracted against its third argument to give a scalar Q(A,B,C), satisfies |Q| <= 4/27 on all spin-1 triples of the 27-dimensional exceptional Jordan algebra J3(O), and that the bound is attained.

Every polynomial identity, rank and inertia behind the proof is certified in exact arithmetic by an accompanying program: 102 named checks, 101 mutation kills, zero floats.

## Results

The manuscript numbers its five theorems 7, A, B, C and D. We cite them here as G1 to G5.

- **G1 (Theorem 7, factorisation).** After reduction by automorphisms, Q(A,B,C) = Im det[A,C] · Im det M_B, a product of two imaginary parts of 3x3 complex determinants in separate variables.

- **G2 (Theorem A, global supremum).** For spin-1 A, B, C, meaning spectrum {1,0,-1}, |Q(A,B,C)| <= 4/27, and equality occurs.

- **G3 (Theorem B, universal inequality).** For all A, B, C in J, |Q(A,B,C)| <= (4/27) times the product of (tr X0^2/2)^(3/2) over the traceless parts X0 of the three arguments. Q is totally antisymmetric.

- **G4 (Theorem C, Vandermonde frame bound).** |Q(A,B,C)| <= |V(A)V(B)V(C)|/54, where V(X) is the Vandermonde determinant of the spectrum of X. The constant 1/54 is sharp.

- **G5 (Theorem D, equality case).** The maximisers of |Q| form exactly two orbits of Aut(J), one for each sign of Q, and every stabiliser is trivial.

Each orbit is therefore a copy of the compact connected 52-dimensional group F4. No automorphism maps one orbit to the other; negating B and odd permutations of the arguments exchange them.

At a maximiser the Hessian of Q on the 72-dimensional space of spin-1 triples has exact eigenvalue multiplicities 1, 3, 6, 7, 3 and 52, with inertia (0, 20, 52). The kernel is the tangent space of the orbit, so Q is a Morse-Bott function near each maximiser manifold.

## Reproduce

```bash
cd studies/glennie-g8-j3o-global
python3 -I -B run_r4.py
sha256sum -c SHA256SUMS.txt
```

`run_r4.py` runs `verify_glennie_global_j3o.py` and `mutate_glennie_global_j3o.py` under three interpreter modes (`-I -B`, `-I -O -B`, `-I -B -W error`). It requires exit code 0, zero bytes of stderr, and byte-identical stdout and JSON reports across the modes.

The verifier checks a fixed list of 102 named statements and stops with a nonzero exit code at the first one that fails, is missing, is repeated or is out of order. The mutation script applies 101 deliberate errors, 73 in the mathematics and 28 in the completeness guards, and requires each to be detected by its assigned check.

Both scripts use only the standard library, integers, rationals and the fields Q(sqrt 2) and Q(sqrt 2, sqrt 3).

## Files

| File | Role |
|---|---|
| `MANUSCRIPT.md` | Full written proof with all conventions and lemmas |
| `verify_glennie_global_j3o.py` | Exact certifier, 102 named checks against a pinned manifest |
| `mutate_glennie_global_j3o.py` | 101 deliberate errors, each caught by its assigned check |
| `run_r4.py` | Parity gate across three interpreter modes |
| `verify_report.json` | Machine-readable result of the 102 checks |
| `mutation_report.json` | Machine-readable result of the 101 mutants |
| `R4_PARITY.json` | Mode-by-mode parity record with stdout and JSON hashes |
| `SHA256SUMS.txt` | Pinned SHA-256 of every file in this directory |

## Scope and novelty

Law-4 accounting. The polynomial identities, ranks, inertias and witness values are exact machine checks. The assembly of those checks into the theorems is a written proof and has not been formalised in a proof assistant.

A separate floating-point search, 96 Riemannian and 400 quasi-Newton runs whose final values all agree with 4/27 to within 10^-9, was used for exploration only. No part of the proof depends on it, and 20 of the 96 Riemannian runs stopped above the gradient tolerance.

Novelty is N2_provisional, pending a full-text literature review; no external review has taken place. For context, an earlier restricted search on a 7-parameter zero-diagonal family had already reached the value 4/27 on that family. The present results prove the bound for all spin-1 triples, extend it to arbitrary elements of J, and classify the maximisers completely.
