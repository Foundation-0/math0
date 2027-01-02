# PG(2, q) Record Complete Arcs (q = 29..71), [k, k-3, 4]_q MDS Spectral Fingerprints, and Erdos #1183(i) n >= 38

Exact-arithmetic discovery bundle (pure `int`/`Fraction` stdlib oracle, no floats, no asserts). The verifier replays every certificate live and prints a deterministic JSON report: `9/9` checks PASS and `8/8` adversarial TRAPS caught, byte-identical across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` runs with zero bytes on stderr.

## Contents

- `verify_pg2q_record_arcs_mds_erdos1183_n38plus.py`: the live oracle. Running it re-derives every claim below from scratch and fails loudly (`RuntimeError`) on any mismatch.
- `results.json`: the recorded report of one full replay (payload SHA256 `7f92d82c5fd5...`, see Artifacts).
- `README.md`: this map.

## 1. Exact t_2(2, 17) == 10 and the 10-prime PG(2, q) complete arc frontier (C01-C03, T02, T05)

- **Exhaustive exact minimality t_2(2, 17) == 10 (C01, T05).** Fixing the `PGL(3, 17)` frame leaves `210` candidates, `11` `S_4`-orbits on `p_5`, and exactly `74` `PGL(3, 17)`-inequivalent 6-arcs. Exact 3-point completion with lossless coverage-cap pruning (`7,703` depth-7 nodes, `585` pruned, `226,194` depth-8 nodes) certifies `0` complete 9-arcs, proving `t_2(2, 17) == 10`. `T05` confirms dropping any point from the 10-arc leaves `11..19` uncovered points.
- **10-prime frontier, q = 29..71 (C02-C03, T02).** All 10 prime planes `q in {29, 37, 41, 43, 47, 53, 59, 61, 67, 71}` (`N = 871..5,113` points) pass exact auditing: `0` collinear triples, `0` uncovered points across all `q^2 + q + 1` points, exact degree moments `sum d = C(k,2)(q-1)` and `sum C(d,2) = 3 C(k,4)`, `100%` single-point irredundancy with `min_uncov_drop1 = 8..51`, and collinear rejection (`T02`). Minimal complete `k`-arc sizes: `[13, 16, 16, 16, 18, 20, 22, 20, 22, 22]`.

### Live-discovered vs subgroup-certified arcs

- **Live-discovered in this replay (C03):** `q = 29, k = 13` via a live Singer `Z_13` orbit (exact `t_2(2, 29) = 13`, `drop1 >= 31`), and `q = 47, k = 18` via a live `Z_2` involution hillclimb found in 6 steps. Frame hillclimbing planes `q = 37, k = 16` (`drop1 >= 8`) and `q = 59, k = 22` (`drop1 >= 8`) are also found live by the verifier.
- **Subgroup-certified (7 exact invariance certificates, C02-C03):** `q = 41, k = 16` (`3*Z_5 + 1` fixed, matches best-known 16); `q = 43, k = 16` (`2*Z_7 + 2` fixed, matches best-known 16); `q = 53, k = 20` (`Z_2` involution); `q = 61, k = 20` (`4*Z_5`, matches world-record 20); `q = 67, k = 22` (`2*Z_11`); `q = 71, k = 22` (`2*Z_10 + 2` fixed, matches world-record 22); plus the live `q = 47, k = 18` `Z_2` certificate (matches best-known 18). Known-record matches hold at `q = 29, 41, 43, 47, 61, 71`.

## 2. [k, k-3, 4]_q covering-radius-2 MDS codes and the exact Q bisecant spectrum (C04-C05, T01, T03-T04)

- **Exhaustive MDS syndrome certification (C04, T01).** Across all `q^3 - 1` nonzero syndromes (`1,330..12,166` over `q = 11, 13, 17, 19, 23`), complete arcs define `[k, k-3, 4]_q` MDS codes with `d_min == 4` and exact covering radius `R == 2` (`0` weight-3 syndromes), whereas deleting any single column breaks `R == 2 -> R == 3` with `[190, 180, 176, 252, 1034]` weight-3 syndromes (`T01`).
- **Exact Q bisecant operators `W_K = M_K^T D_K^+ M_K` and `S_K = M_K^T D_K M_K` (C05, T03-T04).** All 5 planes satisfy exact spectral completeness `tr(W_K) == E = q^2 + q + 1 - k` (versus trace gap `E - tr(W_K) == U_K in {19, 15, 11, 14, 47}` on incomplete `(k-1)`-arcs, `T03`), full rank `C(k, 2)`, constant row sum `q - 1`, strict `5/5` collision-energy drop `tr(W_K^2)` upon completion (`798->791`, `7663/6->3487/3`, `57827/24->95194/45`, `14737/4->77555/24`, `55943/8->404803/60`), and exact Q Sylvester-Hankel positivity `det H_d(B_W) > 0` for `B(x) = x((q-1)-x)` (`T04` flips sign for out-of-interval perturbations).
- **PG(2, 11) degree-4 Krylov collapse and sporadic PG(2, 23) signature (C05).** On `PG(2, 11)` (`k = 7`, `21x21`), `S_K` is 46-regular with `(x - 22)(x^3 - 55x^2 + 947x - 4897) = 0` (`disc = 389,200`, non-square, so a totally real `S_3` cubic) and `W_K` is 10-regular with `(2x - 13)(108x^3 - 1854x^2 + 10455x - 19303) = 0` (`disc = 743,711,220`, `S_3` cubic). Sporadic `PG(2, 23)` (`k = 10`) exhibits exactly `3` quintuple-secant points (`d = 5 = k/2`).

## 3. Erdos #1183(i) n >= 38 frontier and periodic exponential blowup (C06-C09, T06-T08)

- **Sound lower-bound filter and live exhaustive F_7(38) == 0 (C06-C07, T06).** Exact soundness of the monotone prefix-rank lower bound `LB_cap <= F` is audited on all 6-bit masks and 256 odd 9-bit masks (`0` overestimates). Live lossless De Bruijn horizon pruning produces `214` `LB`-candidates (`107` canonical), and exact reverse-prefix duality proves `0` exact survivors at `n = 38`, certifying `prk(38) == 47, f_rank(38) == 24` (`w_38 = (24,23)`, all `38/38` single-bit flips `>= 47` in `T06`) and `prk(39) == 48, f_rank(39) == 24` (`w_39 = (24,24)`, jumps `[11, 19, 22, 25, 30, 32, 36, 38]`, `741/741` superadditive pairs).
- **Fixed-n gamma strictly above 6/5 and the extended n = 40..41 frontier (C08, T08).** Live `n = 38` breaks `6/5` both directly (`47/39 = 1.205128`) and superadditively (`23/19 = 1.210526`). Certified upper witnesses cover `n = 40..42` (`[50, 51, 53]`).
- **Periodic exponential blowup vs aperiodic suppression (C09, T07).** Every periodic binary word `u^k` containing both colors embeds a constant-step-`p` monochromatic AP of length `k`, forcing `P_{u^k}(kp - 1) >= 2^k` (exact: `01 -> [4,8,16,32]`, `011 -> [6,12,24,48]`, `0011 -> [8,16,32,64]`, `00101 -> [11,22,44,88]`, refuting periodic linear upper bounds in `T07`). Aperiodic Rudin-Shapiro (`55` at `n = 35`, ratio `1.5277`) suppresses growth by `151/55 = 2.7454x` relative to Thue-Morse (`151`, ratio `4.1944`).

### Run scope: inline replay vs extended offline run

- **Inline (this verifier, ~33 s per replay):** the exhaustive `F_7(38) == 0` proof runs live inside every replay, together with `prk(38..39) = [47, 48]`, `f_rank = [24, 24]`, and the `6/5` breaks (`47/39` direct, `23/19` superadditive across `741/741` pairs).
- **Extended (outside the replay):** a separate, longer exhaustive run (97 s) independently found `F_8(40) == 0` (`750/375 -> 0`) and `F_8(41) == 0` (`238 -> 0`), giving `prk(40) == 50, f_rank(40) == 25` (`50/41` direct, `49/40 = 1.225 > 11/9` superadditive) and `prk(41) == 51`. These `n = 40..41` lower bounds are recorded here as extended-run certificates; the `n = 40..42` upper witnesses `[50, 51, 53]` are certified inline. `T08` enforces the strict honest hierarchy `13/11 < 19/16 < 44/37 < 43/36 < 6/5 < 47/39 < 23/19 < 50/41 < 11/9 < 49/40 < 9/7` (below the asymptotic `9/7`).

## 4. Reproduction

```
python3 -I -B studies/pg2q_record_arcs_mds_erdos1183_n38plus/verify_pg2q_record_arcs_mds_erdos1183_n38plus.py
python3 -I -O -B studies/pg2q_record_arcs_mds_erdos1183_n38plus/verify_pg2q_record_arcs_mds_erdos1183_n38plus.py
python3 -I -B -W error studies/pg2q_record_arcs_mds_erdos1183_n38plus/verify_pg2q_record_arcs_mds_erdos1183_n38plus.py
```

All three modes exit `0`, write `0` bytes to stderr, and produce byte-identical stdout (deterministic JSON, sorted keys, no timestamps). The report must show `"checks_passed": 9`, `"checks_total": 9`, `"traps_caught": 8`, `"traps_total": 8`.

## 5. Artifacts

- `verify_pg2q_record_arcs_mds_erdos1183_n38plus.py` (SHA256 `b005d5cc0418...`)
- `results.json` (SHA256 `7f92d82c5fd5...`, payload `14f6036df75b...`)
- `README.md` (this file)
