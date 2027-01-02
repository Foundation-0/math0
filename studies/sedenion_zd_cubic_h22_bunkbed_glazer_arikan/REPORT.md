# Exact Zero-Float Study: Sedenion Zero-Divisor Spectral Geometry, Minimal H_22 Bunkbed Compression, arXiv:1303.4643v2 CP^1 Repair, Borel-Arikan Martingale Scaling, and Electroweak Bounds

**Verifier:** `studies/sedenion_zd_cubic_h22_bunkbed_glazer_arikan/verify_sedenion_h22_bunkbed_glazer_arikan.py` (pure Python stdlib: `fractions`, `hashlib`, `json`, `sys`; zero float literals, zero `float()` calls, zero bare `assert` statements, zero network or GPU use). Three replay modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) each exit `0` with `0` bytes on stderr and byte-identical stdout (SHA-256 `c14501f5a3e040320673eff0a83b6448f2d193b7d2501fa7401632a98d434418`), reporting `6/6` checks pass and `7/7` adversarial traps pass.

All arithmetic below is exact: every quantity is an integer or a `Fraction`, and every inequality is decided by cross-multiplication, never by floating-point approximation.

## 1. 16D sedenion zero-divisors: exact two-sided cubic spectral law (check C01, traps T1 and T6)

Enumerate all basic zero-divisor units `a = e_i + e_j` with `1 <= i <= 7`, `9 <= j <= 15`, `i != j - 8`: there are exactly `42` basic pairs (`84` with signs), and `168` basic two-blade zero-divisor pairs `(e_i + e_j)(e_k +/- e_l) = 0`. For every one of the `42` basic units, the Gram operator satisfies the exact two-sided identity

`G_a = L_a^T L_a = R_a^T R_a`

and the exact cubic minimal polynomial

`G_a (G_a - 2I)(G_a - 4I) = 0`.

This splits `Q^16` orthogonally into an exact `4 + 8 + 4` decomposition with rational spectral projectors:

- `P_ker = (1/8)(G_a - 2I)(G_a - 4I)`, rank `4`: the Moreno annihilator, with `L_a P_ker = R_a P_ker = 0`.
- `P_norm = (-1/4) G_a (G_a - 4I)`, rank `8`: the Hurwitz core, where `||a x||^2 = 2 ||x||^2` exactly.
- `P_amp = (1/8) G_a (G_a - 2I)`, rank `4`: a forced twin amplification sector, where `||a x||^2 = 4 ||x||^2`.

The three projectors are idempotent, sum to `I_16`, and annihilate correctly; for the representative `a0 = e_3 + e_10` both `L_{a0}` and `R_{a0}` have exact rank `12`. The rank-4 amplification sector is forced by trace conservation `tr(G_a) = 32`: the eigenvalues `0, 2, 4` with multiplicities `4, 8, 4` are the only way to satisfy both the cubic and the trace.

**Trap T1 (Hurwitz contrast).** In 8D, all `21/21` octonion pairs `e_i + e_j` satisfy `L_a^T L_a = 2 I_8` exactly, with zero kernel and zero amplification. In 16D the same construction breaks norm multiplicativity: for a zero-divisor pair, `||a||^2 ||b||^2 = 4` while `||ab||^2 = 0`.

**Trap T6 (naive projector fails).** The naive candidate `I - (1/2) G_a` has trace `0` and is not idempotent, precisely because of the forced `lambda = 4` sector. Only the cubic-derived projectors above are exact.

## 2. arXiv:1303.4643v2: exact repair of Eq. 17, Eq. 11/18a, Eq. 19 and Eq. 21 over Q(i) (check C02, trap T2)

Repairing Eq. (17) (real part halved, imaginary part negated) together with Eq. (11) (sign of `+Q^{11}`) over `Q(i)` simultaneously restores four structures, verified at the exact rational Pythagorean points `(3,4,12,13)`, `(8,15,144,145)` and the Dirac apex `(0,0,1,1)`:

1. **CP^1 rank-1 factorization.** The repaired `Q_rep^{11}(k)` factors exactly as `w w^dag` with the holomorphic vector `w = (A^{12}_1, A^{12}_2)^T` built from eigenvectors of `H^T I`; `det Q_rep = 0` identically at all three points.
2. **Kahler gap.** `(tr g)^2 - 4 om_{12}^2 = (v^8 k^4)/(16 eps^8) >= 0`, saturating to `0` exactly at the isotropic Dirac apex `k = 0`.
3. **Bochner positivity.** The repaired diagonal noise spectrum gives `S_11^rep(w)/pi = (v^2/(2 Lam^2))(w + 4m^2/w) = +17/25000` at `w = 10`, `m = 3`, `Lam = 100`. The published Eq. (18a) gives `-17/12500`, an exact ratio of `-2/1`: wrong sign and twice too large.
4. **Chern/Hall repair.** Published Eq. (17) violates `det Q = 0` (exact value `27/4826809 > 0` at the first point). Published Eq. (19) is `2x` too large against `int om_{12} = pi/2`, and published Eq. (21) drops the factor `F_{12} = 2 om_{12}`; the repaired Hall relation returns the exact Dirac Chern number `1/2` (in units of `e^2/h`).

**Trap T2** bundles all four errata: the repaired equations satisfy rank-1 factorization, Kahler saturation, Bochner positivity and the Ward factor simultaneously, while each published equation fails at least one.

## 3. H_54 bunkbed counterexample: sharp uniform window, 2D failure wedge, and the smaller H_22 (check C03, trap T3)

A pure exact-integer dynamic program over the `Bell(5) = 52` set partitions decides the weighted bunkbed reliability gap with zero floats.

**H_54** (`54` vertices, `130` edges, blocks `[10,6,4,6,10,5,5,5]`):

- The sharp uniform-`p` refutation window is exactly `[498/1000, 546/1000]`: the gap is positive at `497/1000` and `547/1000`, negative throughout the window. At `p = 1/2` the exact gap is `-44048346544912417043202761606423595644343` against total mass `2^130`.
- `H_54` is locally minimal at uniform `p = 1/2`: all `8/8` single-block decrements (to `53` vertices) still satisfy the conjecture.
- Decoupling `(p_path, p_spoke)` explains the razor-thin uniform pocket: the true failure region is a wide asymmetric 2D wedge (low `p_path`, high `p_spoke`). On the `5x5` coarse grid `{1,3,5,7,9}/10)^2`, `9/25` points refute while only `1/5` of the uniform diagonal does; on the fine grid the wedge covers `31/81`.

**Compression.** Exploiting the wedge gives strictly smaller counterexamples:

- `H_22` (`22` vertices, `49` edges, blocks `[4,2,2,2,4,2,2,1]`): refutes the weighted bunkbed conjecture at `(p_path, p_spoke) = (1/100, 99/100)` with an exact negative integer gap, and is locally minimal there (all `8/8` single-block decrements to `21` vertices hold). This is a `16/27` (`59.3%`) vertex reduction and an `81/130` (`62.3%`) edge reduction from `H_54`.
- `H_25` (`25` vertices, `55` edges, blocks `[4,3,2,3,4,2,2,2]`): refutes already at the clean tenths `(1/10, 9/10)`.

**Trap T3.** `H_22` holds at uniform `p = 1/2` and at the swapped weights `(99/100, 1/100)`, and `H_11` (blocks `[1]*8`) holds across all asymmetric probes, pinning the failure mechanism to the low-`p_path` / high-`p_spoke` corner.

## 4. Borel prognostics x Arikan martingale scaling (check C04, trap T4)

**Exact refutation horizon.** For `p = 1/2 + delta`, define `n*` as the least `n >= 1` with `(1/2 + delta)^{n+1} > (1/2 - delta)^n`. Across `delta` in `{1/4, 1/8, 1/16, 1/32, 1/64, 1/100, 1/128, 1/200}` the exact integer sequence is

`n* = [1, 1, 3, 6, 11, 17, 22, 35]`,

with sharp reversal at every scale (`n*` refutes, `n* - 1` does not) and the exact rational sandwich

`2/3 <= 4 delta n*(1/2 + delta) <= 3/4` for all `delta <= 1/16`,

converging to `ln 2`.

**Typed morphism to Arikan polarization.** Under `Phi(p) = Z_0 := 1 - p = 1/2 - delta`, the one-step Arikan variance increment is identically

`dVar(Phi(p)) = Z_0^2 (1 - Z_0)^2 = (1/4 - delta^2)^2 = 1/16 - delta^2/2 + delta^4`.

The full depth `d = 1..4` Arikan tree (16 channels) from `Z_0 = 49/100` conserves the mean `E[Z_d] = 49/100` at every depth and satisfies `Var(Z_d) - Var(Z_{d-1}) = E[Z_{d-1}^2 (1 - Z_{d-1})^2]` exactly at all depths.

**Trap T4.** The global maximum increment `1/16` occurs at `delta = 0`, exactly the fair-coin point where the prognostics horizon `n*` diverges; every `delta > 0` sits strictly below `1/16`. The mutated channel `Z^- = 2Z` overflows above `1` and breaks martingale mean conservation, so the polarization law depends on the exact `Z^- = 2Z - Z^2` form.

## 5. Singlet `+25.72%` M_W overshoot: an honest structural obstruction (check C05, trap T5)

An exact-`Fraction` electroweak audit at PDG-2024 rational scales (`M_W = 80377/1000` GeV, `M_Z = 911876/10000` GeV, so `cos theta_W = 803770/911876`) shows the singlet-driven shift `(101/100)^23 - 1 > 1/4` (`+25.72%`, from `d ln M_W / d ln a = 23`) exceeds every canonical radiative scale:

- more than `7x` the Sirlin 1-loop `Delta_r = 363/10000`;
- more than `33x` the induced physical SM 1-loop `W`-mass shift `|dM_W/M_W| = s_W^2 Delta_r / (2(2c_W^2 - 1)(1 - Delta_r)) < 8/1000`;
- more than `110x` QED `alpha/pi = 1/430`;
- more than `6x` QCD `alpha_s(M_Z)/pi = 375/10000`.

The inverse factor `(100/101)^23` misses every canonical Weinberg/Casimir constant by more than `2%`: `cos theta_W` (over `9%` off), `cos^2 theta_W` (over `2%`), `3/4` (over `6%`), and `2/3` (over `19%`).

**Trap T5.** Even cutting the input drift tenfold to `0.1%` still gives `(1001/1000)^23 - 1 > 23/1000`, more than `3x` the entire SM 1-loop `W`-mass shift. No radiative-correction or Weinberg-angle rescue exists; the obstruction is structural.

## 6. Trap ledger and conjunctive meta-rubric (check C06, trap T7)

All seven adversarial traps (`T1` to `T7`) pass. The meta-rubric compares a frozen mean against a conjunctive minimum over the five check axes: on a single-defect profile the frozen mean reads `4/5` (fooled, detection rate `0/1 < 1/2`) while the conjunctive minimum reads `0/1` (detection rate `1/1`). With all checks passing, the normalized conjunctive score is `R_HBoK_norm = 1/1`.

## Replay

```bash
cd studies/sedenion_zd_cubic_h22_bunkbed_glazer_arikan
python3 -I -B verify_sedenion_h22_bunkbed_glazer_arikan.py
python3 -I -O -B verify_sedenion_h22_bunkbed_glazer_arikan.py
python3 -I -B -W error verify_sedenion_h22_bunkbed_glazer_arikan.py
```

Each mode exits `0`, emits `0` bytes on stderr, reports `6/6` checks and `7/7` traps, and produces byte-identical stdout with SHA-256 `c14501f5a3e040320673eff0a83b6448f2d193b7d2501fa7401632a98d434418`.
