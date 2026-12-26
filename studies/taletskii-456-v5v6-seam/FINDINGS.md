# V5–V6 seam closed; the full connected k = 4 conjecture is still open

**Theorem.** Every finite simple graph with degrees in {4,5,6}, no K6 component and S = n5 + 2 n6 > 0 has D4^4 < 2^S i^4. 5–6 edges are unrestricted. If S = 0, D4 = i. So every connected {4,5,6} graph except K6 has Phi <= 1.

**Bound.** log(D4/i)/S <= 18188142033604575241549055188355525011/105017256459448019039152800000000000000 < 17319194/10^8 < (ln 2)/4.
New categories: at most 544480050887/3200000000000 per five (`Vc0_1`) and 549488637053/3200000000000 per unit at a six.

**Scope.** With average degree at most 4 these graphs are 4-regular, a trivial case. The conjecture still needs vertices of degree <= 3 and >= 7.
The earlier claim that it "reduces" to {4,5,6} cores is not proved: negative vertex weights do not remove such vertices.
No Lean formalization or outside review.

**Method.** Sample-dependent transfers along 5–6 edges, separate for 55 block categories. The sealed {4,5} certificate is unchanged.

**Exact checks, all nonnegative (integers and Fractions only).**
- Fives next to sixes: 6,032 rows, 675,584 coefficients. Fives sharing a six: 97,104.
- Sixes next to fives: 40,303 local types, 5,763,328 coefficients.
- Inherited: 714,560 (degree 5) and 2,146,928 (degree 6). Total 9,397,504.
- Rows rebuilt from definitions on 19 graphs: 5,274 matched, 4,128 six evaluations. Insertion, low-port and marked-triangle terms rest on the written proof.
- Faults rejected: 15 new, 23 inherited.

**R4.** Three byte-identical runs, about 35 s each on 16 threads. Stdout SHA-256:
`7dbf4a24067e211397d0a23f1928efaed231cecba09f7bade25f143a6e7c5c21`

**Files.** `verify_taletskii_456_full.py`, `cert_456_full.json`, `PROOF_V5V6_CLOSURE.md` (uses `prior_45_seal/PROOF.md`), `r4_normal.out`, `r4_optimized.out`, `r4_warnings.out`, `SHA256SUMS`.
