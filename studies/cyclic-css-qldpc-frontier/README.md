# Four exact cyclic CSS codes beyond the audited snapshot

This study reports four cyclic CSS quantum LDPC codes whose logical qubit
counts strictly exceed every listed entry at the same length, distance floor
and row-weight cap inside the audited QEC Challenge snapshot. The strongest,
[[288,48,11]] at row weight 6, stores four times as many logical qubits as the
288-qubit bivariate bicycle reference, at distance 11 against 18.

All four distances are exact: each is proved by exhaustive exclusion below
the stated weight plus an explicit minimum-weight logical witness in both
sectors.

## Results

| Code | Exact [[n,k,d]] | w | kd²/n | Previous max k in slice | Protected qubits | Protected CX depth |
|---|---|---:|---:|---:|---:|---:|
| P14 | [[168,28,9]] | 6 | 13.50 | 24 | 448 | 8 |
| P17 | [[204,34,10]] | 6 | 16.67 | 28 | 1394 | 8 |
| P24 | [[288,48,11]] | 6 | 20.17 | 40 | 1968 | 8 |
| Q20 | [[160,44,10]] | 8 | 27.50 | 32 | 1600 | 10 |

Gross scores 12.00 and the 288-qubit bicycle reference scores 13.50. No
candidate reaches the Gross data distance 12, and none dominates Gross on all
of n, k and d. Every matrix, rank, witness and schedule ships under
certificates/ and replays in seconds.

## Novelty scope

The comparison slice is the [QEC Challenge snapshot](https://github.com/unitaryfoundation/qldpc-challenge/tree/0ca43ef02667d2c2b3642d8f4990c5445e5c8a29)
at commit 0ca43ef0: 1,599 CSS entries with n at most 600, listed distance at
least 9 and maximum row weight at most 8. Within that slice each code raises
the previous maximum k at its own distance floor and weight cap, classified
as N2 inside the catalogue.

Worldwide priority is unverified and no claim is made outside the snapshot.
The snapshot's listed distances include contributor upper bounds, which
favors the prior entries, and no exact (n,k,d) tuple match was found in the
slice. The bivariate bicycle and rotated surface controls are N0. Published
weight-8 codes can beat the P series when its weight cap is relaxed.

## Construction

The P codes lift a sparse 5 by 12 pair-partition base and Q20 a dense 3 by 8
base, both inferred from published period examples in the snapshot. Qubit
uP+j sits in block column u at residue j, and a base edge with voltage v maps
row (i,r) to qubit (u, r+v mod P). Paired columns share X and Z shift
differences, so every X row meets every Z row in an even overlap and CSS
commutativity holds by construction.

A spanning forest fixes row and column origins, leaving four free
coefficients on the sparse base and six on the dense one. The contribution is
the specific periods and shift assignments, not a new template or a general
construction theorem. bases.json stores the base incidences and pairings; the
certificates store the exponent arrays, row supports, gate times and layers.

## Exact distance proofs

The exclusion search in exact.cpp branches over column subsets while tracking
the XOR syndrome and a logical label built from pairings against a basis of
the dual kernel. Zero syndrome with nonzero label succeeds, and a zero-label
closed branch stops because a dependent proper subset of a minimum logical is
removable.

Translation symmetry roots the search at index zero of the first
occupied block; a second pass reverses every index and tries every root
without symmetry.

Each witness is rechecked by direct syndrome and rowspace reduction.

| Code | Excluded through weight | X calls, all roots | Z calls, all roots | Witness weight X/Z |
|---|---:|---:|---:|---:|
| P14 | 8 | 128413 | 144326 | 9/9 |
| P17 | 9 | 416731 | 462069 | 10/10 |
| P24 | 10 | 1479236 | 1673092 | 11/11 |
| Q20 | 9 | 2175516 | 2194652 | 10/10 |

verify_certificates.py replays all fifteen certificates in seconds: CSS
orthogonality, exact row weights, GF(2) ranks giving k, and each witness's
weight, zero syndrome and non-membership in the stabilizer rowspace.
verify_qldpc_codes.py re-runs the full exclusion searches and circuit proofs,
which takes hours and needs a C++17 compiler.

## Circuit distance and ancilla cost

The compact one-ancilla schedules lose distance. Their proven circuit
distance intervals are [6,8], [6,8], [8,9] and [6,8] for P14, P17, P24 and
Q20.

Separate protected circuits recover the exact data distances 9, 10, 11 and
10, at 448, 1394, 1968 and 1600 total qubits with CNOT depths 8, 8, 8 and
10. All four protected interaction graphs admit thickness two. The compact
Tanner thickness minimum for Q20 remains unresolved between two and three.

## Noisy memory performance

The matched-seed sweep ran 29,883,000 shots with normalized min-sum and OSD-0
on every code. With perfect checks at 2% independent X and Z noise, P24 failed
223 blocks in 100,000 trials against 695 for Gross. The circuit-level picture
reverses: over three noisy compact rounds at 0.2% per component, P24 failed
231 times in 5,000 trials against 47 for Gross, and with protected extraction
P24 failed 1,244 in 3,000.

The extra ancillas and noisy gates cost more than the data-code gain in
these finite simulations, and no asymptotic threshold is established.

At 3.6% capacity noise the per-data-qubit sample failure rates of P24 and Gross
coincide exactly, 6,854 over 288 versus 3,427 over 144 in 100,000 shots each;
the population crossing is unknown. Full counts, Wilson intervals and
sign-change records are in benchmark.csv, comparisons.csv and crossings.json.

## Prior art

No listed table matches any of the four triples. The [bivariate bicycle
paper](https://arxiv.org/pdf/2308.07915), the [Wang and Mueller
tables](https://arxiv.org/pdf/2408.10001), the [Voss et al.
tables](https://arxiv.org/pdf/2406.19151) and the [Lin and Pryadko
enumeration](https://arxiv.org/pdf/2306.16400) all miss them; the Lin and
Pryadko group-order limits exclude P17 and P24 by length.

The closest method is the
[Okada and Kasai catalogue](https://kasai.ict.eng.isct.ac.jp/pair_partition_cpm_css_codes_20260714.html),
whose period-31 example supplies the Q20 base. comparison.csv retains the
full audited slice.

## Reproduction

```sh
python3 -I -B verify_certificates.py
python3 -I -O -B verify_certificates.py
python3 -I -B -W error verify_certificates.py
sha256sum -c SHA256SUMS
```

The certificate replay takes seconds and needs only Python 3.10 or later.
Verification raises explicit errors rather than relying on Python
assertions, so results are identical under -I -B, -I -O -B and -I -B -W
error. The full reproduction below takes hours and needs a C++17 compiler:

```sh
python3 -I -B discover_qldpc.py
python3 -I -B verify_qldpc_codes.py
python3 -I -B prior_art.py
python3 -I -B bench_qldpc_decoder.py --jobs 8
python3 -I -B analyze.py
```

Optional checks are separate: stim_check.py with Stim 1.16, and
verify_qldpc_codes.py --rebuild-rotations with NetworkX. verification.json
summarizes every replayed result, and search.json records the exploratory
group screens, whose witnesses are upper bounds only.
