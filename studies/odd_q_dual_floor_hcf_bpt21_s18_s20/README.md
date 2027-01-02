# Odd-q Eisenstein Dual-Floor HCF, Exact [[168,18,14]] BPT=21.00, and S_18..S_20 Hecke Tower

Self-contained exact-arithmetic verification suite (Python 3 standard library only:
`int`, `fractions.Fraction`, bit-packed F_2). Zero floats, zero bare asserts, zero
external dependencies, fully deterministic. All results are finite, exact, and
machine-checkable; no physical, priority, or refutation claim is established.

## Contents

- `verify_odd_q_dual_floor_hcf_w8_bpt20_s18_s20.py`: the complete verification
  suite. It recomputes every certificate from scratch and regenerates
  `results.json` byte-identically on each run.
- `results.json`: the sealed result payload (schema 1.0.0) with
  `all_passed = true`, 10/10 checks and 8/8 negative traps passed, and
  payload SHA-256 `08030ed0e2cced38ae3ffb4d571716d2d9174649e174987adf2f6d024fe03d2f`.

## Pillars

### 1. Odd-q (q = 3, 5) Eisenstein dual-floor and Mazur bad-prime law

Across 13 prime levels up to p = 601 (8 levels at q = 3: p in
{109, 199, 271, 307, 433, 487, 541, 577}; 5 levels at q = 5: p in
{101, 251, 401, 521, 601}):

- 13/13 levels are strictly Gorenstein (dim ker(m_E) = dim ker(m_E^T) = 1),
  with smooth Z_q-rank-1 DVRs at 8 levels and Z_q-rank 2 (cot_mod_q = 1) at
  the remaining 5.
- 13/13 obey Mazur's exact odd-q bad-prime law: q | (ell - 1) or
  ell^((p-1)/q) = 1 mod p forces v_q(det(T_ell - (ell+1))) > v_q(m_p).
- Char-2 parity uniqueness of real-quadratic HCF collisions: 5/5 levels at
  q = 5 and 7/8 at q = 3 hit exact 1x (v_q = v_q(m_p)) on a single good prime,
  including p = 401 (h(+401) = 5) and p = 577 (h(+577) = 7), contrasting with
  4x F_16 and F_8 x F_8 HCF collisions at q = 2.
- The unique q = 3 overshoot at p = 307 (m = 51, 3x) is resolved exactly via a
  G^8 3-adic projector: Mazur-bad ell = 37, 157 dodge all 4 rational elliptic
  curves, while Mazur-good ell = 53, 71 hit loc = 1, oth = 1 under the Kummer
  Q(307^(1/3), sqrt(-3)) three-curve cover; cured by
  gamma = (T_53 - 54) + 2*(T_2 - 3).
- Full Sturm-bound HNF integral Hecke rings T = Z[T_1..T_B] verified at
  p = 109 (B = 18) and p = 101 (B = 17), each with dim m_E/m_E^2 = 1 and
  mu(I_E) = 1.
- Infinite Richaud-Degert HCF family: for every prime p = (4k)^2 + 1
  (verified at k >= 4: p in {257, 401, 577, 1297, 1601, 3137}), 4 | m_p,
  h = h^+ is odd, and the length-6 principal reduced cycle has positive norms
  [1, 2k] with 2 < 2k, forcing the split prime above 2 to be non-principal.

### 2. Weight-8 girth-6 exact-distance BPT > 20 frontier

All distances proved by 100% sound meet-in-the-middle plus pigeonhole
multi-index hashing (MIH) on both H_X and H_Z:

- Abelian headliner Z_14 x Z_6 (w = 8, g = 6): exact [[168, 18, 14]] with
  d_X = d_Z = 14 unconditionally proved and BPT = 21.00 > 20, +75.0% over the
  Gross bound 12.00 and +55.6% over the two-Gross bound 13.50 at 41.7% fewer
  qubits.
- Strictly non-2BGA non-abelian codes with 4-orbit center-verified proofs:
  D_4 x Z_3^2 exact [[144, 12, 12]] (BPT = 12.00) and
  D_4 x Z_12 [[192, 16, 12 <= d <= 16]] with exact d_X, d_Z >= 12 proved live.
- Additional n = 192 abelian frontier with exact d_X, d_Z >= 12 proved live:
  Z_24 x Z_4 [[192, 20, 12 <= d <= 16]] and Z_16 x Z_6 [[192, 16, 12 <= d <= 16]].

### 3. Completing the unbroken C_1..S_21 symmetric Hecke tower

- First S_18 field (level 379b, m = 63): Jordan types 3:[1,17],
  43:[1,2,5,5,5], 53:[18]; 55-digit discriminant; Dedekind non-maximal at
  [2, 5, 137]; degree-36 functional equation; 18/18 Q-Sturm roots.
- First S_19 field (level 421b, m = 35): Jordan types 3:[19], 5:[1,18],
  47:[1,2,7,9]; 52-digit discriminant; Dedekind non-maximal at [2];
  degree-38 functional equation; 19/19 Q-Sturm roots.
- First S_20 fields (level 409b, m = 34, two-prime Jordan witness
  13:[1,2,17], 43:[20]; and W = +1 level 631a, 7:[1,19], 11:[20],
  43:[1,2,17] with zero square prime discriminant factors below 500):
  degree-40 functional equations and 40/40 Q-Sturm roots, 77/77 total in the
  window (-1131/400, +1131/400).

## Negative traps (8/8 passed)

The suite includes 8 adversarial traps that must all be caught: the p = 307
split/good prime separation and gamma cure, the p = 401 q = 5 good-vs-bad Mazur
separation, the p = 307 elliptic-curve twist identity, MIH catching the exact
d = 12 on the non-2BGA D_4 x Z_3^2 code and a perturbed Z_14 x Z_6 d = 10
impostor, the non-2BGA invariant separating D_4 x Z_12 from abelian Z_14 x Z_6,
the Dedekind criterion catching a non-maximal order, and the Q-Sturm tight
window catching escaped S_18/S_19/S_20 roots.

## How to reproduce

From the repository root, run the suite in three isolated interpreter modes.
All three exit 0 with empty stderr and byte-identical stdout SHA-256
`acc0c54763067dae317e8b31c91bf9b10f2ca03ccbf55b9e012f90f4afbe9d94`, and each
run regenerates `results.json` byte-identically (empty `git diff`):

```bash
python3 -I -B studies/odd_q_dual_floor_hcf_bpt21_s18_s20/verify_odd_q_dual_floor_hcf_w8_bpt20_s18_s20.py
python3 -I -O -B studies/odd_q_dual_floor_hcf_bpt21_s18_s20/verify_odd_q_dual_floor_hcf_w8_bpt20_s18_s20.py
python3 -I -B -W error studies/odd_q_dual_floor_hcf_bpt21_s18_s20/verify_odd_q_dual_floor_hcf_w8_bpt20_s18_s20.py
```

Each run prints a single line:
`VERIFICATION PASS: checks=10/10, traps=8/8, payload_sha256=08030ed0e2cc...`
and takes about one minute on commodity hardware.
