# Equal-point leagues and quadratic-field torsion

**N1: Exact extension.** The 11-team count is **16892685077134956432626821285067206614729**. An integer recurrence and two disjoint sets of three 64-bit primes agree on every score. The first ten terms agree with the eight-term OEIS snapshot and the two supplied benchmarks. No prior publication of the 11-team number was found in the sources checked. Priority is unestablished.

**N0: Rank matches.** The certificates match six of the ten targeted unconditional rank lower bounds and three other entries in Dujella's table. No strict improvement is claimed. Here N0 denotes replication or a source baseline. N1 denotes an extension of the supplied sequence or a designated partial search certificate. Neither tag establishes priority.

## A: What was counted

[OEIS A380592](https://oeis.org/A380592), revision 35, fetched 2026-12-29, defines the sequence as "Number of ways that a European soccer league tournament with n teams can complete with all teams having the same number of points." The [JSON](sources/oeis.json), [HTML](sources/A380592.html) and [b-file](sources/b380592.txt) retain the source. Each ordered pair of distinct teams gives one fixture. A win earns 3, a draw 1 to each team and a loss 0. Teams and fixtures are labelled. Match dates play no role. [Jehn, Habermann and Lavrov](https://arxiv.org/abs/2503.14509) describe the calculation through eight.

| n | Exact count | Evidence |
|---:|---:|---|
| 1 | 1 | N0 OEIS |
| 2 | 3 | N0 OEIS |
| 3 | 27 | N0 OEIS |
| 4 | 1083 | N0 OEIS |
| 5 | 296081 | N0 OEIS |
| 6 | 696779523 | N0 OEIS |
| 7 | 16503494334993 | N0 OEIS |
| 8 | 3439079361325736243 | N0 OEIS |
| 9 | 6939097800033895442470737 | N0 supplied value reproduced |
| 10 | 121040215950296718995771508111153 | N0 supplied value reproduced |
| 11 | 16892685077134956432626821285067206614729 | N1 computed here |

The polynomial is \(F_n=\prod_{i<j}(x_i^3+x_ix_j+x_j^3)^2\). Sum the coefficients of \((x_1\cdots x_n)^s\) from \(s=2(n-1)\) to \(3(n-1)\). Removing the fixtures of a single team leaves a smaller league. Grouping equally demanding opponents by their outcomes and restoring the multinomial multiplicities keeps the original labels. [All 66 integer coefficients](tournament/scores.txt) and the [proof](tournament/PROOF.md) specify the calculation. Literal enumeration ran through four teams and [fixture-by-fixture backtracking](tournament/backtrack.txt) through eight.

Independently, the finite-field program evaluates the polynomial on four scaled grids of 31st roots of unity. Fourier projection leaves a polynomial of degree at most three in the 31st power of the scale. Its constant term is the desired count. This avoids using the integer recurrence. Each CRT product exceeds the entire outcome space \(3^{110}\). Both sets use the same grid algorithm. [Modular data](tournament/totals.json) and [raw bins](tournament/grids.txt) support reconstruction. The program checks parity by a 2-group action and every prime-size cyclic congruence. For 11 teams the total is 1 modulo 11 and odd. The no-draw count 69280070663388783890248448 agrees with [A007080](https://oeis.org/A007080).

| Set | Prime | a(11) mod prime |
|---|---:|---:|
| A | 9772811191393976321 | 5662692486384608852 |
| A | 14240382021745508353 | 392781049963455761 |
| A | 14379993610193993729 | 11490958327123368084 |
| B | 14659216787090964481 | 360086210640165118 |
| B | 10261451750963675137 | 6371098982844499050 |
| B | 13751741462175809537 | 2428753958140698318 |

## B: Rank evidence and search limits

[Dujella](https://web.math.pmf.unizg.hr/~duje/tors/torsquad.html) writes "We define B(T) as the supremum of the ranks of elliptic curves defined over any quadratic field and having torsion group T". The [snapshot](inventory/torsquad.html.txt) and [complete inventory](inventory/README.md) give all 26 unconditional lower bounds, all four parity-conditional extensions, the fields and references. [Machine-readable records](inventory/records.json) expand each long radicand. The table rows have no attached curve files. The [link audit](inventory/links.json) records 25 requests, including two HTTP 403 responses. Some results are cited as private communications. Listing a rank does not independently verify it.

Here \(C_m\) is cyclic of order \(m\). The search column covers the 390-input C11 search alone. The best certificate column also includes published examples and supplementary searches. Every numerical lower bound in those two columns is certified.

| T | Table | Search | Best certificate | Witness and field d |
|---|---:|---:|---:|---|
| C11 | 3 | 3 | **3** | hunt-11-15/14, 12601 |
| C13 | 2 | 2 | **2** | hunt-13-2, 193 |
| C14 | 3 | 3 | **3** | hunt-14-8/3, 430 |
| C15 | 2 | 1 | 1 | hunt-15-2/3, 217 |
| C16 | 4 | 3 | 3 | hunt-16-9, 205 |
| C18 | 2 | 2 | **2** | hunt-18-5/3, 9049 |
| C2 × C10 | 5 | 3 | 4 | direct-2x10, 2740223761 |
| C2 × C12 | 5 | 3 | 4 | Fisher-2x12, 2947271015 |
| C3 × C6 | 6 | 3 | **6** | JB-3x6, −3 |
| C4 × C4 | 8 | 3 | **8** | Pe-4x4, −1 |

The [hunt](hunt/README.md) used rational parameters, exact quadratic lifts, residue sieves and twist searches. Of 390 inputs, 386 passed specialization and nonsingularity. The extra [C15 screen](targeted/search15.py) ranked 250 specializations by the heuristic product of local group orders divided by residue field sizes at good split places up to 499. It searched 33, including both projections tested in the field of radicand 190. Neither of those two yielded an independent point. A score or an empty search gives no rank certificate. The extra C16 and C2 × C12 searches certified 2 and 3 respectively over the fields listed for their records. On C2 × C10 the rational triple and one explicit twist point give four. A fifth was not certified.

**Witness index.** [Search](hunt/hunt_curves.json), [literature](inventory/inventory_curves.json), [supplementary models](curves.json), [C2 × C10](targeted/targeted.json), [C2 × C12](targeted/extra212.json) and [additional C15 lifts](logs/extra15.txt) supply 33 rows. They include repeated or related models. They certify 164 free-point columns across separate tests. Independence is within each row. [CURVES.md](CURVES.md) proves the method. The [inventory notes](inventory/README.md) identify two corrected source transcriptions.

The verifier checks the discriminant and every coordinate over exact rational pairs. It tests exact generator orders and the size of their joint subgroup. Good split reductions bound full torsion, excluding each residue characteristic from its own primary bound. For one auxiliary prime per row, the [stored reduction matrices](reductions.json) have full column rank and kill torsion. A primitive dependence modulo torsion would contradict that rank. All entries are recomputed, then each determinant is checked by fraction-free elimination. There is no rank upper bound or saturation claim.

## Verification and timing

CPU only, Intel i9-11900H, GCC 16.2.1 and Python 3.14.8. No GPU or Lean execution. The initial integer and grid runs overlapped. The integer solver used one core, the grids two workers and the other searches at most one worker each, within six active compute workers.

| Measurement | Seconds | Log |
|---|---:|---|
| Integer run through 10, cumulative CPU | 13.608272 | [orbit](logs/orbit.txt) |
| Integer run through 11, cumulative CPU | 320.282200 | [orbit](logs/orbit.txt) |
| 24 grids, summed CPU | 504.642339 | [grids](logs/grids.txt) |
| Same 24 grids, wall after compilation | 257.793390720 | [grids](logs/grids.txt) |
| Labelled backtracking through 8, wall | 10.129956779 | [backtrack](logs/backtrack.txt) |
| Separate regeneration of backtracking and 24 grids, wall | 248.025158747 | [replay](logs/replay.txt) |
| Ten-family search, wall including build | 38.262760149 | [hunt](hunt/hunt.log) |
| Additional C15 screen and search, wall | 40.200323099 | [C15](logs/extra15.txt) |

The first integer and CRT computations sum to 824.924539 CPU seconds. The separate replay matched all C11 grids and backtracking output byte for byte. [R4.txt](R4.txt) is the common standard output of three isolated modes. All 20 semantic mutations were rejected. [R4 timings and hashes](logs/r4.txt) describe how to repeat the checks.

## Replay

Run the verifier from this directory with Python 3.11 or later and GCC supporting C11:

```sh
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1
sha256sum -c SHA256SUMS
python3 -I -B -W error verify_a380592_exact.py
```

The default mode runs the literal enumeration, labelled backtracking, both CRT reconstructions from the archived grid bins, the point and rank checks, and 20 semantic fault tests. To regenerate every grid from scratch, pass `--full` with a worker count from 1 through 6.
