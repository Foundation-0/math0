# PG(2, q) 15-Prime Complete-Arc Frontier, Exact t_2(2, 23) == 10, Erdos #1183(i) Impossibility, MDS R = 2 Codes, and Exact-Z Bareiss Bisecant Certification

Self-contained exact-arithmetic verification study. Pure Python stdlib
(`int` and `fractions.Fraction` only): zero floats, zero float/complex
calls, zero true-division `/` operators, zero negative integer powers, zero
bare `assert` statements. `WEIGHTS=0`: no model weights, no binary
artifacts, no external dependencies.

## Files

- `verify_pg2q_q131_199_t2_23_erdos1183_ub_shatter_bisecant.py` - standalone
  exact-Q verifier (10/10 checks PASS, 9/9 adversarial traps PASS).
- `results.json` - full machine-readable certificate payload emitted by the
  verifier.

## Reproduction (3 modes, byte-identical stdout)

```bash
python3 -I -B studies/pg2q_t2_23_q131_199_erdos1183_rs_impossibility_bisecant/verify_pg2q_q131_199_t2_23_erdos1183_ub_shatter_bisecant.py > /tmp/m1.out
python3 -I -O -B studies/pg2q_t2_23_q131_199_erdos1183_rs_impossibility_bisecant/verify_pg2q_q131_199_t2_23_erdos1183_ub_shatter_bisecant.py > /tmp/m2.out
python3 -I -B -W error studies/pg2q_t2_23_q131_199_erdos1183_rs_impossibility_bisecant/verify_pg2q_q131_199_t2_23_erdos1183_ub_shatter_bisecant.py > /tmp/m3.out
sha256sum /tmp/m1.out /tmp/m2.out /tmp/m3.out
```

All three modes exit 0 and produce identical stdout SHA256
`67fc9a9b3ea6b65cca6a55c0fa587e5d68d8c46c40966f75eafe8ec8458e1ca0`
(runtime roughly 17-19 s per mode, zero stderr). Verdict:
`CERTIFIED_EXACT_RECORD`, `checks_passed = 10/10`, `traps_passed = 9/9`.

## Pillar 1: Live exhaustive t_2(2, 23) == 10 and the 15-prime PG(2, q) frontier q = 131..199

- **Exhaustive PGL(3, 23) proof of t_2(2, 23) == 10 (C01, T01).** Frame
  reduction over the 553 points of PG(2, 23) yields 420 candidates, 20
  S_4-orbits on p_5, and exactly 257 canonical 6-arcs. A lossless 553-bit
  bitmask coverage-cap prune eliminates 67,014/67,014 depth-7 nodes
  (d8 = 0, found9 = 0), proving no complete 9-arc exists; a certified
  10-arc witness (every single-point deletion leaves 47..55 uncovered
  points, drop1 = 47..55) completes the proof. This closes the unbroken
  5-prime exact tower t_2(2, 11..23) = [7, 8, 10, 10, 10].
- **15/15 prime complete arcs for q = 131..199 (C02, T02, T03).** All 15
  consecutive primes (plane sizes 17,293..39,801 points) are generated from
  compact PGL(3, q) diagonal and nonsplit GL(2, q) cyclic subgroups and pass
  full exact F_q auditing (0 collinear triples, 0 uncovered points, exact
  moments, strict min drop-1 irredundancy >= 3): sizes
  `34, 36, 36, 40, 38, 40, 38, 42, 45, 45, 42, 50, 48, 44, 46` for
  q = 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
  199.
- **Literature comparison with honest scope (C02, C03).** All 15/15 arcs
  strictly improve the published arXiv:1312.2155 FOP/lexiarc table bounds
  (41..55) by 2..9 points (-103 cumulative). Live from-scratch
  orbit-quotient subgroup rediscovery reproduces PG(2, 137) k = 36
  (diagonal Z_17 + 2 fixed, 5 trials) and PG(2, 163) k = 38 (diagonal
  Z_18 + 2 fixed, 1 trial). Scope note: the FOP table is the published
  Bartoli-Davydov-Faina-Marcugini-Pambianco lexiarc construction
  (arXiv:1312.2155 / arXiv:1404.0469); general non-FOP randomized and
  subgroup literature bounds (denoted BMP in the verifier output) can be
  smaller than FOP on some planes (BMP attains 36 on q = 137, matched here,
  and 36 on q = 151 vs our 38). The -103 cumulative improvement claim is
  therefore stated strictly against the arXiv:1312.2155 FOP table, not
  against all later literature.

## Pillar 2: Erdos #1183(i) morphic and Rudin-Shapiro superexponential impossibility, plus exact-Q Budnitz K-ledger

- **Universal b-uniform morphism impossibility (C04, T07).** Exhaustive
  proof for all 118/118 non-complementary morphisms (bases b = 2, 3, 4:
  infinite step-b arithmetic progressions force P_w(n) >= 2^floor(n/b)),
  AND an exact universal theorem for all complementary b-uniform morphisms:
  the b^k-term AP { j*(b^k + 1) : 0 <= j < b^k } carries two disjoint
  base-b copies of j, forcing w(j*(b^k + 1)) == 0 and hence the
  superexponential blowup P_w(b^(2k) - 1) >= 2^(b^k - 1). Certified across
  all 26/26 complementary morphisms for b = 2..5 plus b = 6, 7, 10. This
  explicitly refutes linear-growth extrapolation for the morphism 0 -> 001
  (P(35) = 53): an exact 10-term step-8 AP in [0, 80] forces
  P(80) >= 512 > 81, and a 27-term step-28 AP forces
  P(728) >= 67,108,864.
- **Pattern-parity theorem refuting Rudin-Shapiro (C05, T06).** For any
  binary pattern P of length l containing at least one '1', step
  d = 2^(k + l - 1) + 1 separates two disjoint copies of j by l - 1 zero
  bits, forcing monochromatic 2^k-term APs and
  P_w(2^(2k + l - 1) - 1) >= 2^(2^k - 1). For Rudin-Shapiro (P = "11",
  l = 2): P_RS(2015) >= 2^31 and P_RS(8127) >= 2^63. Trap T06 proves the
  (l - 1)-bit zero buffer is sharp: the unbuffered step d = 2^k + 1 breaks
  monochromaticity at j = 2^(k-1) + 1 for k = 2..5. Patterns "1"
  (Thue-Morse), "101", and "111" are also certified.
- **Random min_AP scaling and exact-Q Budnitz K-ledger (C06, T08).**
  Deterministic LCG ensemble of 16 uniform random binary words, n = 32..512:
  min monochromatic AP length scales 5 -> 11 (avg 7.187 -> 13.875). Exact
  Fraction arithmetic verifies the Budnitz Theorem 1 K-coefficient
  progression with K = 2^L + 1: 261K -> 236/5 K (47.2K) -> 6145/3071 K
  (< 2.001K) -> < 1.000000016K at R = 1/84934656 with L >= 2^144. Since
  the separation coefficient c_sep < 9/7 while Budnitz's lower bound is
  Gamma >= 9/7 (T08), the large tree-cutoff parameter K = 2^L + 1 is strictly
  necessary; K is not an absolute constant.

## Pillar 3: MDS [k, k-3, 4]_q R = 2 covering codes and the 12-prime exact-Z Bareiss bisecant Ramanujan tower

- **Exact syndrome verification (C07, T05).** Exhaustive scans over all
  104,830 nonzero syndromes certify covering radius R = 2 for the MDS codes
  [13, 10, 4]_29 (24,388 syndromes), [14, 11, 4]_31 (29,790), and
  [16, 13, 4]_37 (50,652), with 0 weight-<= 2 misses. Trap T05: deleting any
  point breaks R = 2 -> R = 3 (868, 420, 324 uncovered weight-2 syndromes
  respectively).
- **Exact-Z Bareiss Feng-Li Ramanujan certificates (C08, T04).** Bareiss
  (fraction-free integer) Sylvester positive-definiteness certification
  proves lambda_2(W_K) < R_tight < R_FL(q, k) on all 6 frontier planes
  q in {31, 37, 41, 43, 47, 53} (m = 91..190 bisecants, exact integer pass
  thresholds R_W = [13, 15, 17, 19, 19, 19], zero floats), completing a
  12-prime exact-Z tower q = 11..53. Trap T04: the sub-threshold values
  [12, 14, 16, 18, 18, 18] are rejected on all 6 planes (nonpositive pivot
  detected).
- **Dual weights and spectral optimality (C09, C10, T09).** The k-arc degree
  conservation law and symmetry-forced degree gaps are verified, with
  exhaustive projective-line enumeration of dual [k, 3, k - 2]_q MacWilliams
  weight distributions on record arcs q = 89, 97, 109 (704,969; 912,673;
  1,295,029 codewords). Density reversal is proven on q = 17..29 (larger
  greedy complete arcs strictly beat minimal complete arcs in raw
  lambda_2(W_K) and lambda_2(P_K)), while matched-size k = 10 spectral
  stratification is certified in PG(2, 17) (39/5 < 157/20 < 79/10 < 33/4)
  and PG(2, 19) (193/20 < 97/10 < 201/20). Trap T09: minimal complete arcs
  on all 4 planes q in {17, 19, 23, 29} fail the exact Bareiss R_W
  thresholds passed by the larger greedy arcs.

## Exact-Q scope notes

- All arithmetic is exact: Python `int` and `fractions.Fraction` only. No
  floats, no `/` true division, no negative powers, no bare asserts; every
  check uses an explicit `require(...)` that raises on failure.
- "Exact-Z" (Pillar 3) means fraction-free Bareiss integer Gaussian
  elimination for Sylvester positive-definiteness; "exact-Q" (Pillars 1-2)
  means exact rational arithmetic over F_q and Q.
- Determinism: identical output under `-I -B`, `-I -O -B`, and
  `-I -B -W error` (asserts stripped, warnings escalated), verified by
  matching SHA256 across all three modes.
- The FOP vs BMP attribution in Pillar 1 is deliberately scoped: improvements
  are claimed only against the arXiv:1312.2155 FOP/lexiarc table; later
  randomized/subgroup literature (BMP) attains smaller values on some planes
  and is reported separately where relevant.
