# PG(2, q) record arcs (q = 73..127), exact t_2(2, 19) = 10, Erdos-Ulam #1183(i) morphic dichotomy, and an exact-Q bisecant expander bridge

A single-file, pure-stdlib Python verifier (`verify_pg2q_q73_127_t2_19_erdos1183_morphic_bisecant.py`) certifies three independent pillars of finite geometry and combinatorics on words using exact integer and `fractions.Fraction` arithmetic only: zero floats, zero true division, zero negative integer powers, and zero bare `assert` statements. Every check raises `RuntimeError` on failure, so the script is safe under `python3 -O`.

## Scope: inline vs offline

Everything reported by `results.json` is computed **inline** by the committed verifier in about 95-110 seconds per run and is fully reproduced by the three-mode replay below. Exactly one result is **offline** and is *not* recomputed inline: an exhaustive 118-second search over 994 lower-bound (497 canonical) length-40 candidates that finds 0 exact survivors (`F_8(40) == 0`), implying exact `prk(40) = 50` and `prk(41) = 51` (see check C04). The verifier records this offline audit as an explicit scope note and does not claim to re-derive it during replay.

## Pillar 1: exact t_2(2, 19) = 10 and the 9-prime PG(2, q) frontier sweep q = 73..127 (C01-C03, T01-T03)

- **Live exhaustive frame proof (C01, T01).** A `PGL(3, 19)` frame reduction (381 points, 272 candidate frames, 14 `S_4`-orbits) yields exactly 117 canonical 6-arcs; a lossless 381-bit bitmask coverage-cap search expands them through 17,354 depth-7 nodes (1,149 pruned) to 776,295 depth-8 nodes and finds **0 complete 9-arcs**, proving `t_2(2, 19) == 10`. Trap T01 confirms all 10 single-point deletions of the certified 10-arc leave 13..22 uncovered points (`drop1` in [13, 22]).
- **9-for-9 prime frontier sweep (C02-C03, T02-T03).** All nine prime planes `q = 73, 79, 83, 89, 97, 101, 103, 109, 127` (`N = 5,403..16,257` points) are generated from compact `PGL(3, q)` cyclic subgroup generators and pass exact `F_q` auditing: 0 collinear triples, 0 uncovered points, exact degree moments, strict `min_uncov_drop1 = 6..57`, plus collinear-rejection (T02) and generator-tamper (T03) traps.
- **Two published-table improvements rediscovered live (C03):**
  - `PG(2, 89): k = 27 < 28` via a `3*Z_9` nonsplit `GL(2, 89)` torus (`drop1 = 18`).
  - `PG(2, 97): k = 26 < 28 < 30` via `2*Z_12 + 2` fixed under `diag(1, 6, 36)` (`drop1 = 57`), beating the newer published value 28 by 2 and the older 30 by 4.
- **Seven record matches:** `73: 24`, `79: 26`, `83: 27`, `101: 30`, `103: 31`, `109: 30` (matching the newer published 30 and beating the older 32), `127: 35`.

## Pillar 2: Erdos-Ulam #1183(i) n <= 46 frontier and the morphic/automatic dichotomy (C04-C06, T06-T08)

- **Witness frontier (C04, T06, T08).** Exact `P_w(n)` witnesses for `n = 38..46` give `[47, 48, 50, 51, 53, 55, 56, 58, 60]`; at `n = 46`, `59/46 = 1.2826 < 9/7`. Trap T08 shows 0/41 single-bit flips of `w_40` drop below 50. Bound direction is stated honestly: Budnitz's `Gamma >= 9/7` is a proven asymptotic **lower** bound, while `236/5 = 47.2` is a probabilistic **upper** constant (sharpened from 261) - so no infinite word can beat `9/7` from above. The offline 118s exhaustive `F_8(40) == 0` audit (outside the fast replay) gives `prk(40..41) = [50, 51]` with `49/40 > 11/9`.
- **Non-complementary morphism exponential blowup theorem (C05, T07).** Verified exhaustively across all 118/118 non-complementary `k`-uniform binary morphisms (`k = 2, 3, 4`): a shared residue `A[j] = B[j] = c` creates an infinite step-`k` monochromatic arithmetic progression, forcing `P_w(n) >= 2^floor(n/k)`. This directly certifies exponential blowup on Period-Doubling, Paperfolding, Alt-Paperfolding, and Baum-Sweet.
- **Complementary morphisms and Hilbert cubes (C06).** The complementary 3-uniform morphism `0 -> 001, 1 -> 110` hits `P(35) = 53` (ratio `1.4722`), beating Rudin-Shapiro (`55`) and suppressing Thue-Morse (`151`) by `2.849x`, with explicit monochromatic Hilbert-cube certificates for Thue-Morse, Rudin-Shapiro, and the 3-uniform morphism.

## Pillar 3: exact-Q bisecant incidence expander bridge and universal k-arc conservation law (C07-C10, T04-T05, T09)

- **Universal k-arc conservation law (C07, T09).** `U_K + sum_{d>=3} C(d-1, 2) n_d = E - C(k, 2)(q-1) + 3 C(k, 4)` and the exact cubic identity `sum C(d, 3) = CONST(q, k) - U_K + sum_{d>=4} C(d-1, 3) n_d` hold across all 66 tested complete and incomplete arcs (`q = 11..29`); trap T09 breaks the law with a single injected collinear triple (`18 != 21`).
- **Exact-Z Bareiss Sylvester Feng-Li Ramanujan certificate (C08, T04).** The centered operator `R*I - (W_K - ((q-1)/m) J)` is certified strictly positive definite via fraction-free Bareiss leading principal minors (0 floats) strictly below the Feng-Li biregular bound on all 6 minimal complete arcs `q in {11, 13, 17, 19, 23, 29}` (`R_W = 87/10, 19/2, 21/2, 62/5, 33/2, 61/5`); T04 rejects sub-`lambda_2` thresholds on all 6 planes.
- **Matched-k spectral separation and Singer phase reversal (C09-C10, T05).** Complete arcs beat all matched incomplete `k`-arcs in `Tr(W_K)` and `Tr(W_K^2)` on 6/6 planes. On `PG(2, 29)` the Singer `Z_13` 13-arc uniquely passes `lambda_2(W_K) < 61/5` against 8/8 failing incomplete 13-arcs (T05) and suppresses `sum d^3` (`20,904 < 21,096..21,228`), reversing the conservation-law cubic rise on the small/sporadic planes `q = 11, 13, 19, 23`.

## Reproduce

From this directory:

```sh
python3 -I -B verify_pg2q_q73_127_t2_19_erdos1183_morphic_bisecant.py > results.json
python3 -I -O -B verify_pg2q_q73_127_t2_19_erdos1183_morphic_bisecant.py
python3 -I -B -W error verify_pg2q_q73_127_t2_19_erdos1183_morphic_bisecant.py
```

All three modes exit 0, write 0 bytes to stderr, and produce byte-identical stdout (SHA256 recorded in the PR description); the committed `results.json` is exactly that stdout. Each run takes about 95-110 seconds on one CPU thread and needs only Python 3.10+ stdlib.

## Result summary

- Checks: 10/10 PASS (C01-C10). Adversarial traps: 9/9 caught (T01-T09).
- Arithmetic: exact `int` and `Fraction` only (`"exact_int_and_Fraction_only"`).
- Deterministic across `-I -B`, `-I -O -B`, and `-I -B -W error`.
