# Report: twelve high-distance CSS codes with flagged syndrome extraction

Twelve CSS code candidates at distances five through eight, each with flagged syndrome extraction circuits whose exact memory distance equals the code distance.

All comparisons are snapshot records against the [qLDPC challenge board](https://github.com/unitaryfoundation/qldpc-challenge/tree/d035ab7efb4905b2c673abe3c39395bdd2158411) pinned at commit `d035ab7efb4905b2c673abe3c39395bdd2158411`, inventoried 2026-12-29T18:20:54Z. Every claim below is re-checked by `verify_independent.py` from the shipped raw files.

## 1. Code, distance and hardware results

The four distances in each row are exact. Slots count ticks that carry CNOTs in one round, and the number of rounds equals d. Data layers describe the submitted coordinate layout. Wiring counts planar subgraphs of the full interaction graph; the three-plane results are upper bounds.

| Code | w | dX/Z | Memory X/Z | Data layers | Diameter | Wiring | Slots | kd²/n | Decimal |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `111-6-8` | 5 | 8/8 | 8/8 | 2 | 7.000000 | 2 | 7 | 128/37 | 3.4595 |
| `44-2-8` | 6 | 8/8 | 8/8 | 1 | 4.000000 | 2 | 10 | 32/11 | 2.9091 |
| `79-16-7` | 7 | 7/7 | 7/7 | 2 | 6.244998 | 3 | 13 | 784/79 | 9.9241 |
| `94-6-7` | 5 | 7/7 | 7/7 | 2 | 7.000000 | 2 | 7 | 147/47 | 3.1277 |
| `53-7-7` | 7 | 7/7 | 7/7 | 2 | 5.291503 | 3 | 13 | 343/53 | 6.4717 |
| `34-2-7-b` | 6 | 7/7 | 7/7 | 1 | 4.000000 | 2 | 10 | 49/17 | 2.8824 |
| `89-18-6` | 6 | 6/6 | 6/6 | 2 | 6.244998 | 2 | 10 | 648/89 | 7.2809 |
| `79-15-6` | 6 | 6/6 | 6/6 | 2 | 6.082763 | 2 | 9 | 540/79 | 6.8354 |
| `55-9-6` | 6 | 6/6 | 6/6 | 2 | 5.291503 | 2 | 9 | 324/55 | 5.8909 |
| `62-9-5` | 5 | 5/5 | 5/5 | 2 | 5.291503 | 2 | 7 | 225/62 | 3.6290 |
| `55-7-5` | 5 | 5/5 | 5/5 | 2 | 5.291503 | 2 | 7 | 35/11 | 3.1818 |
| `47-5-5` | 5 | 5/5 | 5/5 | 2 | 4.582576 | 2 | 7 | 125/47 | 2.6596 |

Each check carries private flag ancillas, counted separately from the syndrome ancillas.

The ten two-graph splits are minimal for these incidence graphs: the simple bipartite check-to-data graph has more than 2(n + r) - 4 edges for r rows in every case, so it cannot be planar. The verifier checks the edge partition, the flags and the planarity of each plane.

A shared fixed-coordinate straight-line drawing, physical vias, routing congestion, readout timing and chip-specific noise are outside this test.

## 2. Snapshot comparison

The snapshot contains 12,119 main entries (9,229 CSS), 27 open PRs and 24 added or modified code documents (17 CSS) at the pinned commit.

[comparison.csv](comparison.csv) gives, per candidate, the strongest prior block under its own caps, the best prior entry with the locality limit dropped, the shortest prior entry reaching the same k and d, the best qualifying prior circuit, and every existing record strictly dominated on the code axes with locality. No candidate has a code or circuit blocker inside its own cell.

A CSS competitor blocks a candidate if its n and w are no larger, its k and d are at least as large, and its measured locality class is at least as tight. Ties block.

Single requires one data layer and diameter at most four, bilayer at most two layers and diameter at most seven. The circuit calculation replaces d with the lesser declared memory distance. Competitor distances were credited as declared, a stricter screen than the certified gate, and were not re-certified here.

| Candidate | Shortest prior reaching k | Best prior circuit | Direct wins | Strictly beaten slugs |
| --- | --- | --- | --- | --- |
| `111-6-8` | 112-6-8 | 60-4-8 | 4 | 112-6-7, 112-6-8, 128-6-8, 151-6-8 |
| `44-2-8` | 64-2-8 | none | 1 | 56-2-8 |
| `79-16-7` | 90-16-7 | 56-12-7 | 7 | 80-16-4, 82-14-6, 83-14-6, 84-14-6, 88-16-6, 89-16-6, 90-16-7 |
| `94-6-7` | 97-6-7 | 48-4-7 | 6 | 96-6-6, 96-6-7, 97-6-7, 98-6-7, 108-6-6, 112-6-7 |
| `53-7-7` | 56-12-7 | 42-6-7 | 0 | none |
| `34-2-7-b` | 50-2-7 | none | 2 | 34-2-7, 37-1-7 |
| `89-18-6` | 90-20-6-b | 84-14-8-b | 12 | 89-16-6, 89-17-6, 90-17-6, 96-16-6, 96-17-6, 96-18-4, 98-14-6, 112-16-6, 116-18-6, 126-18-6, 128-16-6, 146-18-4 |
| `79-15-6` | 80-17-6 | 72-12-6 | 5 | 82-14-6, 83-14-6, 84-14-6, 88-6-6, 98-14-6 |
| `55-9-6` | 56-10-6 | 48-8-6-b | 5 | 59-9-5, 60-8-6, 60-9-5, 72-6-6, 88-6-6 |
| `62-9-5` | 65-9-5 | 30-4-5 | 5 | 67-6-5, 68-6-5, 69-6-5, 70-6-5, 100-8-5 |
| `55-7-5` | 56-8-5 | 30-4-5 | 4 | 67-6-5, 68-6-5, 69-6-5, 70-6-5 |
| `47-5-5` | 56-8-5 | 30-4-5 | 0 | none |

Two qualifications. Dropping the locality limit lets 40-2-8 block 44-2-8 and lets 34-2-7 tie 34-2-7-b; both records rely on the radius-four single-layer class. The rows with no direct wins set new trade-offs, raising the maximum k at their own budgets by one without removing an existing point.

Duplicate exclusion screened every matching (n, k) pair across both code types. Local Clifford changes and coordinate permutations preserve the weight distributions of the stabilizer and the Pauli normalizer, so unequal enumerator counts prove inequivalence without relying on a peer's reported distance. Every same-(n,k) prior entry was resolved as inequivalent this way.

Markus Grassl's additive quantum code tables bound the best distance at fixed n and k without these sparse-check, locality or memory restrictions. Every submitted d lies below the corresponding published achievable lower bound, so no unrestricted additive-code record is claimed.

| Candidate | d | Achievable lower bound | Upper bound |
| --- | --- | --- | --- |
| `111-6-8` | 8 | 22 | 37 |
| `44-2-8` | 8 | 12 | 15 |
| `79-16-7` | 7 | 13 | 22 |
| `94-6-7` | 7 | 19 | 30 |
| `53-7-7` | 7 | 11 | 17 |
| `34-2-7-b` | 7 | 10 | 12 |
| `89-18-6` | 6 | 15 | 25 |
| `79-15-6` | 6 | 13 | 23 |
| `55-9-6` | 6 | 11 | 17 |
| `62-9-5` | 5 | 12 | 19 |
| `55-7-5` | 5 | 12 | 17 |
| `47-5-5` | 5 | 11 | 15 |

[benchmarks.csv](benchmarks.csv) inventories the declared circuit metrics of selected published entries for schedule comparison. Four candidates exceed the 72-12-6 score of 6: 79-16-7, 89-18-6, 79-15-6 and 53-7-7, each at the cost of more than seven CNOT slots.

## 3. Construction and search coverage

The group search tested 443,769 normalized support pairs over generated group tables of orders 8 through 28, counting trials with potentially isomorphic groups and equivalent presentations. It covered cyclic groups, Abelian products, dihedral, dicyclic and split extensions, quaternion products, A4, S4 and SL(2,3).

Two cyclic layouts reached the tighter single-layer class. For 34-2-7-b take offsets A = {0,1} and B = {0,1,4,11} modulo 17 with X translations 0 to 15 and Z translations 1 to 16. For 44-2-8 take B = {0,4,8,15} modulo 22 with translations 0 to 20 on both sides. Both mirror the translation order on the two CSS sides and use the flag sequence F,1,2,G,3,4,F,5,6,G, where letters denote private flags.

The other ten blocks descend from published parents by puncture and contraction operations. In a move S q, remove q on side S, discard opposite rows touching q, compact the indices and retain the first linearly independent rows of each type in file order. Extra low-weight logicals are promoted to checks to detect short errors. Each note gives its full operation list.

| Candidate | Parent | Operations in order | Added X/Z |
| --- | --- | --- | --- |
| `111-6-8` | 112-6-8 | contract 0,56 | 0/0 |
| `79-16-7` | 80-20-7 | X0 | 0/6 |
| `94-6-7` | 96-6-7 | X48, Z45 | 0/0 |
| `53-7-7` | 54-8-7 | Z1 | 3/0 |
| `89-18-6` | 90-20-6-b | X0 | 0/2 |
| `79-15-6` | 80-17-6 | Z32 | 3/0 |
| `55-9-6` | 56-10-6 | X38 | 0/2 |
| `62-9-5` | 64-10-5 | X0, X0 | 0/1 |
| `55-7-5` | 56-8-5 | X8 | 0/1 |
| `47-5-5` | 48-6-5 | X9 | 0/1 |

A separate product scan over 38 classical seeds found no eligible balanced product without an unrestricted CSS blocker on the initial board.

A distance-nine and distance-ten contraction screen over 17 parents found no survivor of the short-logical screen. These finite searches leave open other lifts, balanced products, layouts and gadgets. There is no claim at distance four, nine or ten, or of a one-plane circuit.

## 4. Exact code distance

All arithmetic is over GF(2). Check H_X H_Z^T = 0 and k = n - rank H_X - rank H_Z. For an X error x the distance problem asks for nonzero syndrome-free x under H_Z outside the row span of H_X; exchange X and Z for the other side. A nontrivial mixed Pauli has at least one nontrivial component with no larger weight, so the side minima determine the full distance.

Each [certificate](certs/) records SAT refutations for every weight W from 1 through d - 1 on both sides, checked with drat-trim against hashed CNFs (`verification.level` is `proof_log`), plus an independent MILP infeasibility check per logical row.

The verifier adds an independent exhaustive bound. Let a = floor((d - 1)/2) and b = ceil((d - 1)/2). Store the first error for every syndrome seen through weight a, including zero.

Stream every support through weight b, testing that each collision with a stored representative has difference in the own stabilizer span. A lighter logical would split into two such halves with equal syndrome, both equivalent to the same representative, a contradiction. This uses all support sizes below d and never assumes a nondegenerate code.

| Certificate | UNSAT W per side | Half-supports | Covered supports |
| --- | --- | --- | --- |
| `111-6-8` | 1 to 7 | 6,217,037 | 36,362,272,255 |
| `44-2-8` | 1 to 7 | 149,986 | 46,615,613 |
| `79-16-7` | 1 to 6 | 82,240 | 302,084,940 |
| `94-6-7` | 1 to 6 | 138,510 | 872,295,795 |
| `53-7-7` | 1 to 6 | 24,858 | 26,144,847 |
| `34-2-7-b` | 1 to 6 | 6,580 | 1,676,115 |
| `89-18-6` | 1 to 5 | 117,570 | 44,066,837 |
| `79-15-6` | 1 to 5 | 82,240 | 24,122,255 |
| `55-9-6` | 1 to 5 | 27,776 | 3,847,591 |
| `62-9-5` | 1 to 4 | 1,954 | 597,618 |
| `55-7-5` | 1 to 4 | 1,541 | 368,830 |
| `47-5-5` | 1 to 4 | 1,129 | 195,708 |

## 5. Exact circuit distance

Both experiments prepare data in the named basis, repeat the same flagged syndrome schedule d times and read the data in that basis. The circuits use no swaps.

Each flag is prepared and measured in the complementary basis. Each common X/Z row pair has an even number of data sites on which the X gate precedes the Z gate, so unwanted ancilla-to-ancilla transfer cancels. The noise parameter is 0.001 for reset and measurement flips, data idle depolarization and two-qubit depolarization after CX.

A fault costs one at a physical location, and a two-qubit Pauli following one CNOT costs one. A failure XORs to zero detectors and a nonzero observable vector.

The verifier uses the full, undecomposed Stim 1.16.0 detector error model: a reverse binary Pauli sweep enumerates each physical flip, three nonidentity one-qubit choices and fifteen nonidentity two-qubit choices, and its set of nonzero detector and observable columns must exactly equal the Stim set.

The upper bound flips the final data readouts at the opposite Pauli witness from section 4.

The lower bound projects every fault onto protected-check detectors over time, flag detectors per flag and all observable bits, then runs a minimum-cost recurrence over distinct signatures. Flag patterns must cancel within each check's private flags, and every flag-free local sum is replaced by a data error of at most its fault cost where one exists, which reduces the residual claim to section 4.

The three weight-six distance-six designs leave cost-two exceptions with a three-data representation; the verifier enumerates all such exception subsets against every allowed completion and finds no syndrome match with a different logical action.

| Candidate | Side | d_circ | Events | DEM | Projected | States | Residuals | Subsets |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `111-6-8` | X | 8 | 102870 | 36242 | 687 | 4992 | 0 | 0 |
| `111-6-8` | Z | 8 | 102870 | 36277 | 686 | 4968 | 0 | 0 |
| `44-2-8` | X | 8 | 59128 | 19627 | 423 | 8064 | 0 | 0 |
| `44-2-8` | Z | 8 | 59128 | 19627 | 423 | 8064 | 0 | 0 |
| `79-16-7` | X | 7 | 105137 | 30454 | 873 | 36096 | 0 | 0 |
| `79-16-7` | Z | 7 | 105137 | 30380 | 869 | 35072 | 0 | 0 |
| `94-6-7` | X | 7 | 75102 | 25927 | 570 | 4000 | 0 | 0 |
| `94-6-7` | Z | 7 | 75102 | 25915 | 570 | 4016 | 0 | 0 |
| `53-7-7` | X | 7 | 74985 | 21986 | 627 | 25344 | 0 | 0 |
| `53-7-7` | Z | 7 | 74985 | 22086 | 627 | 24448 | 0 | 0 |
| `34-2-7-b` | X | 7 | 39548 | 12978 | 323 | 6144 | 0 | 0 |
| `34-2-7-b` | Z | 7 | 39548 | 12978 | 323 | 6144 | 0 | 0 |
| `89-18-6` | X | 6 | 64414 | 19885 | 509 | 4464 | 108 | 5886 |
| `89-18-6` | Z | 6 | 64414 | 19858 | 517 | 4800 | 99 | 4950 |
| `79-15-6` | X | 6 | 56216 | 19182 | 493 | 6080 | 81 | 3321 |
| `79-15-6` | Z | 6 | 56216 | 19306 | 491 | 5824 | 99 | 4950 |
| `55-9-6` | X | 6 | 40184 | 13058 | 334 | 3232 | 69 | 2415 |
| `55-9-6` | Z | 6 | 40184 | 13049 | 329 | 2976 | 66 | 2211 |
| `62-9-5` | X | 5 | 33044 | 10677 | 349 | 2368 | 0 | 0 |
| `62-9-5` | Z | 5 | 33044 | 10660 | 348 | 2432 | 0 | 0 |
| `55-7-5` | X | 5 | 29915 | 8987 | 292 | 1544 | 0 | 0 |
| `55-7-5` | Z | 5 | 29915 | 8976 | 294 | 1600 | 0 | 0 |
| `47-5-5` | X | 5 | 25999 | 8599 | 276 | 1920 | 0 | 0 |
| `47-5-5` | Z | 5 | 25999 | 8565 | 276 | 1968 | 0 | 0 |

Distance here concerns undetected logical faults with this noise support and these detectors. It does not determine a decoder's failure rate, a threshold or the memory lifetime on a particular device.

## 6. Verification

Requirements: Python 3.13, Stim 1.16.0 and NetworkX 3.6.1. No GPU is used; `CUDA_VISIBLE_DEVICES` must be empty. The verifier imports no challenge or construction code.

```bash
export CUDA_VISIBLE_DEVICES=""
python3 -I -B verify_independent.py
python3 -I -O -B verify_independent.py
python3 -I -B -W error verify_independent.py
sha256sum -c SHA256SUMS
```

All three invocations exit 0 with `PASS 12 codes and 24 memory experiments` and print identical result lines after removing interpreter metadata.

For each code the verifier also rejects a flipped check bit, an inflated code distance, an inflated circuit distance, a missing flag coupling, a bad slot permutation and a nonplanar augmentation, so the checks bind to the shipped files rather than to their claims.

## 7. Scope and operating limits

- Code distances and circuit memory distances are exact for the supplied files, verified independently across all 12 codes and all 24 memory circuits. Each memory distance equals its code distance.

- All frontier statements are tied to the pinned snapshot of 2026-12-29 named above. Future entries, verifier changes and new measurements can change them.

- Circuit distance claims cover the supplied finite experiments under the challenge noise model only. No decoder performance, measured logical error rate, leakage or correlated faults outside that model are claimed.

- Competitor distances were credited as declared on the snapshot and were not re-certified here.

- Global priority and literature novelty are not verified.
