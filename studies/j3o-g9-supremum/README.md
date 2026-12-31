# Exact supremum of ||G_9||^2 on spin-1 triples of J_3(O)

This study proves that the supremum of ||G_9(A,B,C)||^2 over spin-1 triples of the Albert algebra J_3(O) equals v = (50053 + 95489*sqrt(2329))/6718464, about 0.6933616, and that the supremum is attained. J_3(O) is the 27-dimensional Jordan algebra of Hermitian 3x3 octonion matrices, and G_9 is Glennie's degree-nine identity.

An element is spin-1 when its spectrum is {1,0,-1}, which makes it traceless with squared norm 2, so it lies on the normalized sphere. Every identity and inequality is checked by the standalone programs in this directory in exact integer and rational arithmetic, with no floating point anywhere. The full proofs are in `MANUSCRIPT.md`.

## Results

| # | Statement | Status |
|---|---|---|
| 1 | For spin-1 C and arbitrary traceless A, B: ||G_9(A,B,C)||^2 <= v*w^3 with w = (||A||^2*||B||^2 - <A,B>^2)/4. Hence sup ||G_9||^2 = v over all spin-1 triples on the normalized spheres, attained. | proved |
| 2 | The maximisers form two F_4-orbits and no others, exchanged by swapping A and B and distinguished by the sign of Q_8; each orbit has dimension 52 and trivial stabiliser. | proved |
| 3 | Each maximiser is a critical point on the product of the three normalized spheres, also in the directions that move C out of the spin-1 class, and a strict local maximum modulo F_4 there. The Hessian inertia is (0, 23, 52), or (0, 22, 28) with C fixed. | proved, computer-assisted |
| 4 | For general traceless A, B, C of squared norm 2 the exact bracket v <= sup <= 3v holds. Whether sup = v on that larger set is open. | bracket proved, equality open |

The companion study #521 proved the lower bound sup ||G_9||^2 >= v and left equality open; row 1 above proves equality over spin-1 triples.

Like the sibling study #527, this directory ships after an independent blinded audit, with its minor findings fixed here and a checksum manifest over every file.

## Verification

- `verify_j3o_g9_supremum.py`: 84 of 84 named checks pass over 2875 items, standard library only, zero float literals, zero true divisions, zero asserts.

- `mutate_j3o_g9_supremum.py`: 107 of 107 single-fault mutants killed on their assigned check across 107 distinct mutated sources, with 0 survivors and 0 misattributed; 11 baselines and 5 command-line cases also pass.

- `run_r4.py`: both programs pass under `-I -B`, `-I -O -B` and `-I -B -W error` with exit 0, empty stderr and byte-identical stdout, pinned in `R4_RECEIPT.json`.

- `sha256sum -c SHA256SUMS.txt` pins all six files of this directory.

Reproduce with:

```
cd studies/j3o-g9-supremum
python3 -I -B run_r4.py --check
sha256sum -c SHA256SUMS.txt
```

## Caveats

- The programs certify identities and scalar inequalities in exact arithmetic. The arguments that connect them, in sections 3 to 9 of `MANUSCRIPT.md`, are written proofs and have not been formalised in a proof assistant.

- Theorem 1 needs C spin-1. For general traceless C only the bracket of row 4 is proved, and sup = v remains open there.

- Novelty tags in the manuscript are provisional; no systematic literature search was made.
