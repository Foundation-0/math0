# F4 reduction of triples in J3(O) from 81 to 29 dimensions, and the sharp vector Glennie bound 8/81

J3(O) is the 27-dimensional exceptional Jordan algebra of Hermitian 3x3 octonion matrices, with automorphism group F4 of dimension 52. A triple (A,B,C) carries 81 = 3 x 27 real parameters. This study reduces triples modulo F4 to a 29-dimensional quotient, complete on every stratum, and applies the reduction to Glennie's degree-eight identity G8.

Every polynomial identity, rank and count behind the results is certified in exact arithmetic by an accompanying program: 83 named checks over 2682 items and 162 mutation kills, standard library only, no floating point.

## The reduction

Every triple is F4-equivalent to one in a normal-form slice: C diagonal with ordered eigenvalues, A in a fixed normal form, and B carried by a complex 3x3 matrix M_B. The last quotient, by SU(3), replaces M_B with the Gram matrix G = M_B M_B* and delta = det M_B, subject to the single relation (Re delta)^2 + (Im delta)^2 = det G.

The 29 quotient coordinates are coordinate-free F4 invariants of the 27-dimensional algebra: every F4-invariant polynomial restricts to a polynomial in them, unique modulo that one relation. The quotient map is continuous, proper and surjective onto the orbit space, injective on the open stratum, and the SU(3) step alone is bijective at every rank, so no extremiser is hidden on any stratum.

## Results

| Result | Statement |
|---|---|
| Reduction | 81 real parameters reduce to 29 = 81 - 52, onto on every stratum |
| Vector supremum | sup \|G8\|^2 = 8/81 on spin-1 triples (spectrum {1,0,-1}), attained |
| Equality locus | exactly two F4-orbits of spin-1 triples, with Q8 = +/-4/27; a circle of orbits among traceless normalised triples |
| Universal bounds | \|G8\|^2 <= det Gamma_2 (det Gamma_3)^2 / 2592 and Q8^2 <= (det Gamma_3)^3 / 23328 for all triples, both sharp |
| Associator | \|[A,B,C]\|^2 <= (1/4)\|B0\|^2(\|A0\|^2\|C0\|^2 - <A0,C0>^2), hence 2 on spin-1 triples, with all equality cases |

## Separating F from a binary sextic

The invariant F(A,B,C) = disc(C) + Q8(A,B,C) det(C0) has degree n = 6 in C and exact global collision multiplicity m = 1: disc has order 2 at a collision, Q8 has order 1, and det(C0) is nonzero at a non-scalar collision. So r = n - 3m = 3, and for an arbitrary binary form the count left undetermined by the six spin-1 labels is max(0, r - 2) = 1, the multiples of c1c2c3.

For restrictions of invariants this count is only an upper bound. At A = B = 0 only disc(C) remains and the restriction is Delta^2; the whole group F4 fixes the pair, so every invariant restriction is symmetric in c1, c2, c3, and a symmetric sextic divisible by Delta is a multiple of Delta^2, with value 4k at each spin-1 label. The kernel for invariants is therefore 0.

This separates F algebraically from a generic binary sextic discriminant: invariant symmetry determines F completely where homogeneity and divisibility alone leave one parameter free.

## Reproduce

```bash
cd studies/j3o-f4-reduction-g8-vector
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B run_r4.py --check --jobs 4
sha256sum -c SHA256SUMS.txt
```

`run_r4.py` applies a source gate and runs the verifier and the mutation harness under three interpreter modes (`-I -B`, `-I -O -B`, `-I -B -W error`). It requires exit code 0, zero bytes of stderr, and byte-identical stdout across the modes.

Both programs use only the standard library: integers, rationals, the field Q(sqrt 2, sqrt 3) and sparse integer polynomials, with no floating point, no true division and no assert statements.

## Files

| File | Role |
|---|---|
| `MANUSCRIPT.md` | Full written proof with all conventions and lemmas |
| `verify_f4_glennie_reduction.py` | Exact certifier, 83 named checks over 2682 items |
| `mutate_f4_glennie_reduction.py` | 162 deliberate single errors, each caught by its assigned check |
| `run_r4.py` | Source gate and three-mode parity runner |
| `R4_RECEIPT.json` | Machine-readable result: modes, summaries, file digests |
| `SHA256SUMS.txt` | Pinned SHA-256 of every file in this directory |

## Verification summary

The verifier reports 83 of 83 checks over 2682 items. The mutation harness applies 162 single errors in memory (144 in the mathematics, 11 workload, 7 guard); all 162 are killed, 0 survived, 0 misattributed, 0 killed only by an unexpected exception, and every check has at least one mutant. The three interpreter modes produce byte-identical output with empty stderr.

## Scope and novelty

The polynomial identities, ranks and counts are exact machine checks. The assembly of those checks into the theorems is a written proof and has not been formalised in a proof assistant. Novelty tags in the manuscript are provisional (N2_provisional) pending a full-text literature review.

The associator inequality follows quickly from the sectional bound of Fox (arXiv:2211.01073v3, Theorem 6.3); its equality classification is N2_provisional. The reduction shortens the G9 norm about 49-fold but does not solve its supremum.

Refs #523. Companion studies: #519 (scalar Glennie bound 4/27), #521 (thirteen mutually unbiased frames and coordinate-free Q8) and #528 (G9 supremum on spin-1 triples).
