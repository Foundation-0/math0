# Sedenion zero-divisor cubic law, H_22 bunkbed compression, and three related exact studies

This directory packages five verified mathematical results, each proved by
exact integer or rational arithmetic in pure Python stdlib with zero
floating-point operations. One script re-derives every claim:
`verify_sedenion_h22_bunkbed_glazer_arikan.py`. `REPORT.md` states the full
mathematical argument for each result.

## Results

1. **16D sedenion zero-divisor cubic spectral law.** All `42/42` basic pairs
   (`84` signed, `168` zero-divisor pairs) obey the two-sided Gram identity
   `G = L^T L = R^T R` and the exact cubic `G(G - 2I)(G - 4I) = 0`, inducing an
   exact `4 + 8 + 4` decomposition of `Q^16`: a rank-4 Moreno annihilator
   `P_ker = (1/8)(G - 2I)(G - 4I)`, a rank-8 Hurwitz norm-preserving core, and
   a forced rank-4 `2x` amplification sector. In 8D, all `21/21` octonion pairs
   satisfy `L^T L = 2 I_8` exactly, with no kernel and no amplification.

2. **Minimal `H_22` asymmetric bunkbed counterexample.** Exact rational
   reliability locates the sharp uniform window `[498/1000, 546/1000]` on
   `H_54`, opens a wide 2D decoupled `(p_path, p_spoke)` failure wedge (`31/81`
   on the fine grid), and compresses `H_54` (`54` vertices, `130` edges) down
   to a locally minimal `H_22` (`22` vertices, `49` edges, blocks
   `[4,2,2,2,4,2,2,1]`) refuting the weighted bunkbed conjecture at
   `(1/100, 99/100)`, plus `H_25` refuting at `(1/10, 9/10)`.

3. **`arXiv:1303.4643v2` exact `Q(i)` repair.** Repairing Eq. 17 together with
   Eq. 11 restores the `CP^1` rank-1 factorization `Q = w w^dag` (`det Q = 0`),
   the Kahler gap `(v^8 k^4)/(16 eps^8)`, and Bochner positivity
   `S_11 / pi = +17/25000` (published Eq. 18a is off by a factor of `-2`), and
   catches compounding `2x` slips in Eq. 19 and Eq. 21 that yield Chern number
   `1/2`.

4. **Borel prognostics x Arikan martingale scaling.** The exact refutation
   thresholds `n*(1/2 + delta) = [1, 1, 3, 6, 11, 17, 22, 35]` satisfy
   `2/3 <= 4 * delta * n* <= 3/4` for all `delta <= 1/16`, and under the typed
   morphism `Phi(p) = 1 - p` they link to Arikan variance polarization with
   one-step increment `dVar = (1/4 - delta^2)^2`.

5. **Honest electroweak obstruction (`M_W` `+25.72%`).** Exact rational bounds
   show the singlet-driven `+25.72%` `M_W` overshoot exceeds `7x` the Sirlin
   `Delta_r`, `33x` the SM 1-loop `M_W` shift (`< 8/1000`), and `110x`
   `alpha / pi`, so no radiative-correction rescue exists.

## Files

- `REPORT.md` gives the standalone mathematical report for all five results,
  including the seven adversarial traps.
- `verify_sedenion_h22_bunkbed_glazer_arikan.py` is the pure-stdlib verifier
  (`fractions`, `hashlib`, `json`, `sys` only). It contains zero float
  literals, zero `float()` calls, and zero bare `assert` statements, and it
  runs six checks (`C01` to `C06`) covering seven traps (`T1` to `T7`).

## Replay

From the repository root:

```bash
cd studies/sedenion_zd_cubic_h22_bunkbed_glazer_arikan
python3 -I -B verify_sedenion_h22_bunkbed_glazer_arikan.py
python3 -I -O -B verify_sedenion_h22_bunkbed_glazer_arikan.py
python3 -I -B -W error verify_sedenion_h22_bunkbed_glazer_arikan.py
```

Each of the three modes must exit `0`, write `0` bytes to stderr, and print a
JSON report whose summary line reads `6/6 CHECKS PASS, 7/7 TRAPS PASS`. The
three stdout streams are byte-identical; their SHA-256 is
`c14501f5a3e040320673eff0a83b6448f2d193b7d2501fa7401632a98d434418`.
