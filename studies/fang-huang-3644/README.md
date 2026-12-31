# Fang-Huang Question 7.1: disproof and extensions

This package disproves Question 7.1 of [Fang and Huang, arXiv:2611.27793](https://arxiv.org/abs/2611.27793v1): a connected vertex-transitive graph can have maximum H-intersecting family density strictly above 2^(-e(H)). The base example is the complement of the heptagonal prism, a connected vertex-transitive graph on 14 vertices with 70 edges.

The matching family beats the fixed-copy density at every order n >= 14 because I_14 = 2,390,480 > 2^21. The package also proves extensions: a square-of-cycle family for every order s >= 32 with least orders 14 (even) and 33 (odd) inside the matching construction, and a connected 38-regular vertex-transitive target with exponential gap (149405/131072)^a for every a >= 3.

Further results are exact spanning optima at n = h, a four-extra-coordinate upper bound for regular targets, a Fourier spectral obstruction, and a bounded census of 47,132 decisions.

## Contents

| File | Role |
|---|---|
| REPORT.md | Full write-up: hand proofs and finite checks |
| CLAIMS_SPEC.md | Claim list, exact scope and reproduction contract |
| PRIOR_ART.md | Source record and priority boundary |
| verify_fh3644.py | First exact-arithmetic checker |
| independent_recheck.py | Second checker, shares no code with the first |
| mutate_fh3644.py | Mutation harness, 185 mutants per checker |
| explore_fh3644.py | Discovery code, regenerates survey.json |
| run_r4.py | Three-mode parity runner, writes R4.json |
| survey.json | Host catalogue for the bounded census |
| witnesses.json | Witness data for the finite checks |
| R4.json | Parity receipt: 9/9 runs pass |
| SHA256SUMS.txt | Manifest of the files above |

## Verification

Run from this directory with Python 3.14. Only the standard library is needed.

```sh
python3 -I -B verify_fh3644.py
python3 -I -B independent_recheck.py
python3 -I -B mutate_fh3644.py
python3 -I -B run_r4.py
sha256sum -c SHA256SUMS.txt
```

All arithmetic uses int and Fraction. There are no floats and no bare asserts. The two checkers share no code, and mutation testing kills 185 of 185 mutants in each.

## Priority

The prism-complement disproof carries N0 priority: it already appears in the body of the [public issue](https://github.com/1337isnot1337/solved-conjectures/issues/3644) that tracks this question, opened 27 December 2026. All extensions are N1_provisional. PRIOR_ART.md gives the sources and an honest non-exhaustive prior-art disclaimer.
