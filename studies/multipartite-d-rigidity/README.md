# Generic d-rigidity of complete multipartite graphs: exact classification for 2 <= d <= 16

This study decides which complete multipartite graphs K_{n_1,...,n_k} are generically rigid in R^d, for every 2 <= d <= 16, every number of parts k and every part size. A framework is rigid when no motion of its joints preserves all bar lengths except the rigid motions of the whole space.

Every rank and count behind the answers is certified in exact integer and rational arithmetic by the accompanying programs: 15,955 checks with 0 failures, 168 of 168 mutants killed, zero floating point anywhere.

## Results

- **Exact rank formula (Theorem 1).** Whenever some part has n_1 >= d+1 vertices and the remaining q = N - n_1 vertices satisfy q >= d+1, the generic rank is exactly dN - C(d+1,2) - max(0, W - n_1). Here p = q - d - 1, W sums max(0, D(n_j - p) - n_j) over the other parts, and D(x) = x(x+1)/2 for x > 0 with D(x) = 0 otherwise.

  The graph is d-rigid iff W <= n_1. This holds for every d and every k; the only case left open for general d is all parts <= d.

- **Complete classification for 2 <= d <= 16 (Theorem 3).** Call a tuple reduced when all parts are >= 2 and N >= d+2; singleton parts are first removed by coning, which lowers d by one each. A reduced tuple is d-rigid iff three exact inequality families hold: Maxwell (edge surplus s >= 0), STAR (a bound at each part) and TRI (a bound on each triple of parts).

  Dimensions 2 <= d <= 9 were classified in an earlier companion study; this package proves the criterion sufficient through d = 16.

- **Exceptions.** Reduced tuples that pass Maxwell and every pair bound yet are flexible: 0 for d <= 7, then 1, 4, 11, 22, 45, 87, 157, 256, 432 for d = 8 through d = 16.

- **Where the split tests stop being complete.** Maxwell + pair + overlap + Split-Q (all bipartition stress bounds) decides every reduced tuple through d = 14, and Maxwell + pair + overlap alone suffices through d = 12.

  The first whole-bipartition failure is K_{17,7,4,4,2} in R^15, rank 389 of 390. Allowing splits of sub-families first fails at d = 16: K_{17,8,6,5} (rank 439 of 440) and K_{20,9,5,5} (rank 487 of 488).

- **A wedge stress with no split stress.** K_{11,7,6} in R^10 passes Maxwell, every pair bound and every Split-Q bound and has no split stress at all, yet it is flexible (rank 184 of 185). Its self-stress is unique up to scale and is a wedge stress (Theorem 4); the overlap bound catches this graph.

- **Exceptions with every number of parts (Proposition 6).** For each k >= 3 there is an explicit exception in R^{4k-2} whose rank is exactly one below the target, for example K_{17,6,6} in R^10 at k = 3.

- **Gap identity (Proposition 5).** The STAR excess and the split bound F - s are compared at every centre; at d = 16 this covers 156,825 centres, of which exactly 50,447 have a nonzero truncation correction (the centre itself is never counted).

## Reproduce

```bash
cd studies/multipartite-d-rigidity
python3 -I -B classify_multipartite_rigidity.py    # rewrites multipartite_rigidity_data.json, byte-identical
python3 -I -B run_r4.py                            # verifier and mutation suite, three interpreter modes each
python3 -I -B run_r4.py --check                    # compare the parity record with the files on disk
sha256sum -c SHA256SUMS.txt
```

`run_r4.py` requires exit code 0, empty stderr and byte-identical stdout across the modes `-I -B`, `-I -O -B` and `-I -B -W error`. The verifier reports 15,955 checks with 0 failures and the mutation suite 168 of 168 kills. `scan.cpp` is a separate C++ brute-force cross-check of the window enumeration for d = 8 to 13, not part of the sealed record.

## Files

| File | Role |
|---|---|
| `MANUSCRIPT.md` | Full proofs, exception tables, novelty accounting and verification receipt |
| `classify_multipartite_rigidity.py` | Producer; Gale-matrix oracle mod 2^61-1; writes the dataset |
| `verify_multipartite_rigidity.py` | Independent verifier, no shared code; primal rigidity-matrix oracle |
| `mutate_multipartite_rigidity.py` | Mutation suite over the verifier and the dataset |
| `multipartite_rigidity_data.json` | Sealed dataset: bases, certificates and exceptions for d = 2 to 20 |
| `run_r4.py` | Three-mode parity runner; `--check` compares the record with disk |
| `R4_PARITY.json` | Parity record: exit codes, stderr bytes and stdout hashes per mode |
| `verify_multipartite_rigidity.out.txt` | Verifier stdout of the first mode |
| `mutate_multipartite_rigidity.out.txt` | Mutation suite stdout of the first mode |
| `scan.cpp` | Standalone C++ brute-force cross-check |
| `SHA256SUMS.txt` | SHA-256 of every file in this directory |

## Scope and novelty

Law-4 accounting. All ranks, counts and certificates above are exact machine checks in integer, rational and modular arithmetic; the assembly into theorems is a written proof and has not been formalised in a proof assistant.

Novelty is N2_provisional for the exact classification in d = 10 to 16, the Split-Q failure witnesses at d = 15 and d = 16, and the general rank formula for a part of size >= d+1, pending a full-text literature review; no priority is claimed.

The split-stress mechanism is Bolker-Roth 1980 (Theorem 1) with the Sun-Ye row count (Proposition 5.3), and dimensions 2 <= d <= 9 follow the companion study (PR #518); both are cited as known.

For d >= 17 with all parts <= d, sufficiency of Maxwell + STAR + TRI remains a conjecture: the producer finds no counterexample through d = 20, but the independent verifier does not cover those dimensions.
