# Survey: math0 `main` against the December 2026 claims

Made 13 December 2026 by an AI reader at `main` = `2c4aa2e`. Keyword search
plus reading of READMEs; nothing was run. Ratings: DIRECT (the work states
the dependence), PLAUSIBLE (a link that can be spelled out), TENUOUS.
All claimed results are unverified.

Main has no mention of GRH/ERH, Szpiro, Faltings, Skolem, Leopoldt, class
numbers, Vojta, Zilber–Pink or Bombieri–Lang. Real connection points are few.

## What `dec12_engines/` already covers

Built on the 11 December OpenAI preprints:

- `abc/`: radical sweep to c ≤ 10^6 and exact multiplier comparison against OpenAI's `tow_6(10^15·N)`, kept symbolic; jet-packet decoders.
- `real/`: interval/Krawczyk solver for exponential systems and a decision procedure for the real exponential field. `solve.py:83` invokes Schanuel.
- `mzv/`: Hoffman-basis coordinates for all multiple zeta values through weight 12.
- `tensor/`: cut-rank bound from "Arithmetic tensor geometry".

Not covered: p-adic Schanuel, Leopoldt, Gross–Kuz'min, Mumford–Tate, period
relations, Vojta, Zilber–Pink, ERH, and everything in PR #97.

## Ranked connection points

1. **DIRECT. `studies/stepanov/README.md` (ll. 46–51, 174–178), `RESULTS.md`, `pade.py`.** Effective irrationality measures C/q^μ for 12 cubic and quartic binomial roots (∛2: μ = 2.436, 1/C ≈ 5.7·10^53), valid for all q. Effective Roth would give exponent 2+1/(n+1), but only once log q passes the threshold in `EffectiveRoth.lean`. The table stays the only usable bound in any computable range: add a comparison row, not a replacement.
2. **DIRECT. `dec12_engines/abc/explicit.py`, `abc/README.md`.** PR #97's abc over ℚ has K = tower_3(12n+90), against OpenAI's tow_6. A second symbolic threshold for the same comparison; the number-field and Szpiro forms are new targets. The 204 hits and Reyssat's triple cannot falsify either constant.
3. **DIRECT. `studies/zeta-dbn-dini-inertia/JUDEGOMILA_ZETA_DBN_AUDIT_REPORT.md`.** Audits a candidate de Bruijn–Newman bound Λ ≤ 0.1787854. ERH with F = ℚ is RH, which gives Λ = 0 (with Rodgers–Tao Λ ≥ 0). The audited bound would be superseded; it serves only as a consistency check.
4. **DIRECT (method). README project `formal-claims-audit` ("Not started"); `lean/Math0/Audit.lean`, `review/fidelity/`, `history.md`.** The statement-fidelity process and its seven misformalization reports are the existing tool for auditing the 41 `sorry`-only files. `studies/stream-alpoge-deligne-audit098r/` is a precedent for auditing an Alpöge-derived text.
5. **PLAUSIBLE. `studies/integer-mult/carbon-2026-11-13/cubic-general-frames-and-2adic-obstruction/PROOF.md` l. 43.** Open Question 1 asks for a "Global Thue–Mahler / S-unit bound" for r = 15 over ℚ(√1257); the blocker is that the primes of Δ_jk are not a fixed set. abc over number fields needs no fixed S. Whether the equation reduces to a three-term shape is unchecked, and the constant would not give a feasible search. Open Question 3 (genus 1) is not covered by effective Mordell.
6. **DIRECT, already used. `dec12_engines/mzv/`.** The README notes that sufficiency of its relation set at higher weights is untested. The Hoffman-basis claim fixes the target rank, so weight 13 and above is a falsification test of both engine and claim (`LIMIT` in `mzv.py:39`).
7. **PLAUSIBLE. `results/oeis-a335012/`** (a(n) = n−1 iff n is a long-period prime). ERH for Kummer fields gives Hooley's theorem for base 10: a(n) = n−1 infinitely often, with Artin density.
8. **PLAUSIBLE. Deterministic Miller–Rabin capped at n < 3.317·10^24:** `studies/track-s22b-odd-perfect-cyclotomic-spoofs/odd_perfect_cyclotomic_oracle.py:80`, `studies/track-s25-catalan-dickson-aliquot-transfer/aliquot_transfer_oracle.py:29,170,230`, `studies/track-s41-praxis-witness-encryption-tomography/praxis_we_tomography_oracle.py:399`. Bach's bound removes the cap, at the price of making exact certificates conditional on an unverified claim. Not recommended for certified paths.
9. **DIRECT, already used. `dec12_engines/real/`.** `differential_rank` step 4 already assumes Schanuel.
10. **TENUOUS. `results/equidistribution-isaccumulationpoint-three-halves-pow-infinite/`, `results/bugeaud09-*`.** Effective Ridout would make Mahler's bound ‖(3/2)^n‖ > 2^(−εn) effective; the proven results are unchanged.
11. **TENUOUS. `studies/track-s29-tao-exact-operators/` Pillar 3.** Lower bounds on |2^S − 3^k| are already effective by Baker.
12. **TENUOUS. `studies/track-s22b-…` open items** (odd perfect numbers). No usable implication verified.

## Looked and found nothing

Skolem or positivity (no C-finite zero-set question anywhere); sum-product
(`sidon-gramian-heritage`, s29 Sidon pillar, `alphaxiv-sumsets-hilbert-recurrence`);
elliptic curves, torsion, Mordell, Szpiro (hits are finite-field point counts
or homonyms); ζ(3) (hits are Apéry sets of numerical semigroups);
`track-s27-borel-ecalle-resurgence`; aliquot dynamics (s22a, s25, s40), s22c;
`packages/*`, `data/codetables`, `catalog.json`; Fueter–Pólya, four-term
equations, BMY, Zilber–Pink, Mumford–Tate, Leopoldt, Gross–Kuz'min.
