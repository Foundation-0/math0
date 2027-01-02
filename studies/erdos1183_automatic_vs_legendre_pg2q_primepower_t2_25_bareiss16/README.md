# Erdos-Ulam #1183(i): Universal k-Automatic and Sturmian Impossibility vs Non-Automatic Escape, Prime-Power PG(2, p^e) Frontier, PGammaL(3, 25), 15-Prime Sweep, MDS R = 2, and a 16-Prime Bareiss Ramanujan Tower with the First Non-Ramanujan Complete-Arc Obstruction

**Verdict:** `CERTIFIED_EXACT_RECORD` - pure Python stdlib exact arithmetic (`int` and `fractions.Fraction` only; zero floats, zero true division, zero negative powers, zero bare asserts), `10/10` checks PASS, `10/10` adversarial traps PASS, deterministic byte-identical output across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.

## Scope and verification statement

Everything in `results.json` is produced live by `verify_erdos1183_automatic_vs_legendre_pg2q_primepower_t2_25.py` from scratch on each run, with two transparent exceptions:

1. The `PG(2, 25)` `k = 10` complete-arc exhaustion (`found10 = 0`, giving `11 <= t_2(2, 25) <= 12`) is an **offline** certificate (205/205 canonical 6-arcs, ~466 s) whose pruning logic is verified live on a 2/205 sample inside the script; the full exhaustion result is recorded, not recomputed, in the live run.
2. Published comparison tables (`arXiv:1312.2155` Table 3 and the published BMP `t_2` table) are cited as external benchmarks. This study claims no priority over unpublished generators; improvements are stated only relative to those published tables.

## 1. Erdos-Ulam #1183(i): universal k-automatic and Sturmian impossibility vs non-automatic escape (C01-C03, T01-T03, T10)

- **Counting definition and antichain injection (C01).** On inclusive `[0, n]`, for a binary rank coloring `w`, define `P_w(n) = V(S_0) + V(S_1)` where `V(S)` is the maximum order-ideal lattice size `|J(P)|` of a finite weighted poset with offset `a >= 0` satisfying `a + wt(I) in S` for all ideals `I`. Any `L`-term monochromatic arithmetic progression embeds the `(L-1)`-element uniform-weight antichain `A_{L-1}`, giving `|J(A_{L-1})| = 2^(L-1) <= P_w(n)` unconditionally.
- **Universal k-automatic impossibility (C01, T01, T02, T10).** By the Rees-Suschkewitsch finite semigroup structure theorem, every `k`-automatic sequence (minimal-ideal idempotent `e`, finite group `G = eMe` of exponent `g`) embeds `k^m`-term monochromatic APs, forcing `P_w(n) >= 2^(c * n^(1/g) - 1)` infinitely often. Certified across `g = 1` (Period-Doubling, Paperfolding, Baum-Sweet), `g = 2` (Thue-Morse; Mephisto Waltz at `n = 80` with an exact 10-term AP giving `512/81 < 6.3210`; Rudin-Shapiro), `g = 3` (`Z_3` DFAO), and `g = 6` (non-abelian `S_3` DFAO; `T01` shows wrong exponents `g = 2, 3` break monochromaticity). The universal guard-bit AP `x_j = 2^(2k+3s) + j*2^s*(2^(k+s)+1)` repairs boundary-zero pattern parities (`T10`). The morphism census (30 complementary `b = 2..5`, 154 non-complementary `b = 2..4` unfiltered; 26 and 118 after the primitivity filter) certifies the exact shifted non-complementary exponent `2^floor((n - j_0)/k)` across all `118/118` filtered morphisms at `n = 15` (`16` vs the overshooting unshifted `32`).
- **Universal Sturmian impossibility (C02, T03).** Continued-fraction convergents force `P_w(n) >= 2^(Omega(sqrt(n)))` on the Fibonacci Sturmian word (`F_9 = 34 -> L = 47` in `[0, 1973]`) and the pure-integer `isqrt` `sqrt(2)` Sturmian word (Pell step `29 -> L = 49` in `[0, 1392]`); non-convergent steps fail (`T03`).
- **Non-automatic escape landscape (C03).** At `n = 1024`, Legendre symbols mod `1033`/`1039` (`max_mono_AP = 8`), a greedy AP-avoiding sequence (`9`), and the Liouville function (`15`) beat all automatic/Sturmian sequences (`21..36`). Weil multiplicative-dilation invariance is certified on Legendre mod `p` (`p = 1031, 1033, 1039`: `max_mono_AP == max_consecutive_run == 9, 8, 8`), and an exact-`Q` symmetric LLL AP-avoidance ceiling gives `L = 14..19` for `n = 128..4096`.

## 2. Prime-power PG(2, p^e) frontier, PGammaL(3, 25), and the 15-prime sweep q = 211..283 (C04-C06, C10, T04-T05)

- **8-for-8 prime-power frontier with Baer audits (C04, C10, T04).** Exact `GF(p^e) = F_p[x]/(f(x))` arithmetic certifies complete arcs (maximality under one-point extension) for all 8 non-prime prime powers: `q = 25: k = 12`, `27: 13`, `32: 14`, `49: 18`, `64: 18` (drop1 = 118 on 4,161 points, live-rediscovered in C10), `81: 26`, `121: 32`, `125: 35`. Standard Baer subplane intersections are audited on all 5 square prime powers (`25: 0, 49: 2, 64: 0, 81: 2, 121: 2`).
- **PGammaL(3, 25) 6-arc classification and t_2(2, 25) bounds (C05).** Live `S_4 x <Frobenius>` (48 frame maps) classifies 17 `p_5`-orbits and 205 canonical 6-arcs, proving live that 0 complete 9-arcs exist (67,401/67,401 depth-7 nodes pruned, so `t_2(2, 25) >= 10`), and verifying the lossless Pigeonhole-Secant (+51/+17) pruning at `k = 10`. Paired with the offline 205/205 exhaustion (`d8 = 7,948,351` nodes, 99.07% pruned, `d9 = 81,744`, `found10 = 0`), this yields `11 <= t_2(2, 25) <= 12`.
- **15-prime frontier sweep q = 211..283 (C06, C10, T05).** Subgroup complete arcs with exact `F_q` audit and invariance under diagonal, nonsplit `GL(2, q)`, and Singer `Z_m` subgroups: `211: 44, 223: 54, 227: 57, 229: 46, 233: 52, 239: 57, 241: 50, 251: 50, 257: 57, 263: 55, 269: 54, 271: 56, 277: 57, 281: 58, 283: 66`. 14/15 improve on the lexicographic FOP values in `arXiv:1312.2155` Table 3 (`227` matches at 57; cumulative `-126`), and 9 planes (`211, 229, 241, 251, 263, 269, 271, 277, 281`) sit 1..5 points below the published BMP `t_2` table (`233` matches at 52). These are comparisons against published tables only; no priority is claimed over unpublished generators.

## 3. MDS covering radius R = 2, 16-prime Bareiss tower, non-Ramanujan obstruction, and the dual Tr(W_K^1..4) separator (C07-C09, T06-T09)

- **Exhaustive MDS R = 2 (C07, T06).** `[16, 13, 4]_41` (68,920 syndromes) and `[16, 13, 4]_43` (79,506 syndromes) exhaust all 148,426 nonzero syndromes with 0 misses, certifying covering radius `R = 2`; dropping any coordinate forces `R = 3` (`T06`).
- **16-prime exact-Z Bareiss Ramanujan tower and first symmetry-spike obstruction (C08, T07, T08).** With `W_K = B^T D^(-1) B` (`B` the external-point/secant incidence matrix, `D = diag(d_x)`), exact-`Z` Bareiss elimination certifies `lambda_2(W_K) < R_tight < R_FL(mu)` against the mean-degree biregular Feng-Li benchmark `R_FL(mu) = (sqrt(q-2) + sqrt(mu-1))^2 / mu` on `q = 59, 61, 67, 71`, extending the certified tower to 16 primes `q = 11..71`. Because external degrees vary, only the exact matrix inequality is certified. Simultaneously, `PG(2, 71)` exhibits the first symmetry-spike non-Ramanujan complete-arc obstruction: matched `k = 24` `diag_Z7_r2` (`max_d = 11`) fails `131/5` while `diag_Z7_r3` (`max_d = 9`) passes `21 < 131/5`, and minimal `k = 22` `diag_Z10 + 2` (`max_d = 10`) fails `30` and `32` (passing `35`).
- **Dual algebraic Tr(W_K^1..4) minimality separator (C09, T09).** On `q = 23, 29, 31`, complete minimal `k`-arcs simultaneously maximize raw `Tr(W_K^1..4)` and minimize the scale-invariant ratios `Tr(W_K^r)/Tr(W_K)^r` (`r = 2, 3, 4`) against all 8/8 matched-`k` incomplete arcs on every plane; one-point matched-`k` swaps strictly reverse both (`T09`).

## Artifacts

- `verify_erdos1183_automatic_vs_legendre_pg2q_primepower_t2_25.py` - the self-contained verifier (stdlib only).
- `results.json` - the byte-exact stdout of a certified run (`verdict: CERTIFIED_EXACT_RECORD`, `checks_passed: 10/10`, `traps_passed: 10/10`).

## Reproducing

```bash
python3 -I -B studies/erdos1183_automatic_vs_legendre_pg2q_primepower_t2_25_bareiss16/verify_erdos1183_automatic_vs_legendre_pg2q_primepower_t2_25.py
```

The run takes roughly two minutes and writes the full JSON record to stdout with empty stderr; the output is byte-identical across `-I -B`, `-I -O -B`, and `-I -B -W error` modes and matches the committed `results.json`.
