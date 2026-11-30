# Exact Verification Report: Contractive Birkhoff Polytope (`cmHC`), Krasnosel'skii-Mann `eta=3/8`, Al-Kashi `1/625`, & `OS2-Xe` Coprime INT8 CRT vs BF16 ABFT

- **Certificate Schema:** `math0.contractive_birkhoff_kashi_crt.v1`
- **Oracle Class:** `exact` (kernel-checked pure-`Init` Lean `4.36.0` proofs + zero-shared-code pure-$\mathbb{Z}/\mathbb{Q}$ Python `int` / `fractions.Fraction`)
- **Lean Verification Mode:** `live_lean_verified`
- **Spec SHA-256:** `daff7ec9ecf63739e5bf4af51dc43c9571bd60db0982b572238d4d551af8a6e4`
- **Core Payload SHA-256:** `0aec60be2fb45eb2f908d7256804d3d465ef98b728be6ebacb7d935e6e752953`
- **Certificate File SHA-256:** `72c2b37658c4321a95a62ec68a018e523653c11b6cf70f12efafdc8ecfaa0376` (`payload_sha256 = 62034fb4cd3238bfc23b272d438dd6701e21d92d47a80f039e9f6f2c52cc9820`)
- **Verifier Script SHA-256:** `a740fd44625609a8255afc9a331dee87e3603239b32f50ac51c1022459e1e23c`
- **Overall Pass:** `True` (`5/5` kill gates PASS)

---

## 1. Pure-`Init` Lean `4.36.0` Theorem Inventory (`20/20` Zero-Axiom `[]`)

- **Toolchain & Packages:** `leanprover/lean4:v4.36.0`, `packages=[]` (`0` Mathlib, `0` Std, `0` external deps).
- **Source Files:** `ContractiveBirkhoffAndCRT.lean` (`a3d2dd8e5cc9d9e6f55662c87aeca479cbf9f918e9ae18ca8192760253d04edf`), `VerifyAxioms.lean` (`00f9f1fc484dacaeb796efa2eadce1a4a61bb5f78024ad699e261b077838ea71`), `axiom_audit.log` (`adf3be125c7f5df5912cccaced11e3bc4285105acc43a2772cc37198d4167eed`).
- **Zero-Axiom Kernel Audit (`live_lean_verified`):** `20/20` theorems print `does not depend on any axioms` (`Classical.choice=0`, `propext=0`, `Quot.sound=0`, `sorryAx=0`), live `lake build` + `leanchecker --fresh` + `VerifyAxioms.lean` `RC=0`.
- **Theorem Groups (`20`):**
  1. `cmHC` Birkhoff Mixing (`5`): `birkhoff_linf_nonexpansive`, `birkhoff_l1_conservation_and_nonexpansive`, `cmhc_barycenter_mixture_doubly_stochastic`, `cmhc_zero_mean_subspace_exact_contraction`, `cmhc_multi_step_geometric_decay`.
  2. KM `eta=3/8` & Al-Kashi `1/625` (`8`): `km_contractive_step_bound`, `km_eta_3_8_contraction_spectrum`, `km_quantized_loop_error_amplification`, `kashi_cubic_banach_contraction_pure`, `kashi_sin1_contraction_factor_625_pure`, `kashi_sin1_iterated_625_decay`, `kashi_cmhc_km_unified_isomorphism`, `kashi_cancellation_chord_wall_pure`.
  3. `OS2-Xe` Coprime INT8 CRT & Fault Detection (`7`): `crt2_general_bijection_and_hom`, `os2_crt3_251_253_255_bijection_and_hom`, `os2_crt4_251_253_255_256_bijection_and_hom`, `os2_alt_127_128_255_bijection_and_hom`, `os2_crt_int8_dot_exact_and_no_vpmaddubsw_sat`, `os2_rrns_251_253_255_256_fault_detection`, `os2_freivalds_gf2p61_clean_complete`.

---

## 2. Zero-Shared-Code Pure-$\mathbb{Q}$ Verification & `BF16 ABFT` vs `CRT + Freivalds`

1. **`cmHC` Birkhoff Polytope & `1^perp` Contraction (`gamma = 97/100`):**
   - Exact `4x4` Sinkhorn-free convex permutation mixture (`0` `exp` calls): `max_linf_ratio = 1 <= 1`, exact `1^perp` contraction `= 97/100`, `gamma^4 = 88529281/100000000`, `gamma^6 = 832972004929/1000000000000` (`spectral_decay_6steps_verified = True`).
   - Unnormalized `Amax = 3000` contrast: 4-step $\ell_\infty$ norm blows up to `81000000000000` vs `<= 1` under `cmHC`.
2. **Krasnosel'skii-Mann (`eta = 3/8`) & Al-Kashi `1/625` Contraction:**
   - Anti-dissipative mode `lambda = -1` contracts to `1/4` under `KM_{3/8}` (vs `1` undamped).
   - Quantized-Loop `K=1` vs `K=2`: with `eps_q = 1/80` and `margin = 1/100`, `K=1` error `3/640` stays below margin, whereas un-canonicalized `rho = 47/32` amplifies `K=2` error to `237/20480 > 1/100`, while canonicalized `rho = 23/32` holds `K=2` at `33/4096 < 1/100` (`165/20480 = 33/4096`).
   - Al-Kashi `1427` (*Risala al-Watar wa-l-Jayb*, `ISMI /text/130763`) `sin 1 deg` (`4` pure-`Q` iterations from `[0, 1/50]`): `L <= 1/625`, `KM_{3/8}` damped factor `= 391/625` (and `791/800` for `KM_{3/8}` on `cmHC_{97/100}`), exact sexagesimal `60*sin(1 deg)` digits `[1, 2, 49, 43, 11, 14]` (`1; 2, 49, 43, 11, 14`). The iterates and digits are computed in Python only. Lean proves the one-step `1/625` bound on `[0, 1/50]` (`kashi_sin1_contraction_factor_625_pure`), the `625^k` decay for any error sequence meeting that per-step bound, and the `391/625` damped bound for any map of slope at most `1/625` on a scaled integer grid, each with a non-constant witness; Lean does not construct the Al-Kashi iterates.
3. **`OS2-Xe` INT8 CRT (`64x64` GEMM) & `BF16 ABFT` vs `CRT + Freivalds`:**
   - Pairwise-coprime CRT reconstruction on `8` seeded `64x64` `INT8` GEMMs (`32768` entries): `0` mismatches on `[251,253,255]` (`M3=16193265`), `[251,253,255,256]` (`M4=4145475840`), and `[127,128,255]` (`M_alt=4145280`), vs `VPMADDUBSW` `n=2` pairwise overflow `-65280` clamped to `-32768`.
   - **Clean BF16 ABFT Baseline:** `0/16` (`0%`) clean false positives under calibrated `tau_calibrated = 13/123` (uncalibrated FP32-scale `tau_uncalibrated = 786133889/250000000000000` triggers `15/16` clean false alarms and is excluded from fault-catch claims).
   - **Random `1,200` Fault Injections (`600` single-bit + `600` burst):** Calibrated pure-integer IEEE-754 `BF16 ABFT` catches `557/1200` (`557/1200`, exact-sum masked `155`), whereas **`OS2-Xe` RRNS `{251,253,255,256}` + `GF(2^61-1)` Freivalds catches `1200/1200` (`100%`)**.
   - **Targeted `200` ULP-Masked Attacks:** `BF16 ABFT` catches `0/200` (`0%`, `200/200` identical BF16 checksums), whereas **`CRT + Freivalds` catches `200/200` (`100%`)**.

---

## 3. Verifier Hardening & Negative Controls

- **AST Hygiene:** `float_nodes=0`, `div_nodes=0`, `pow_nodes=0`, `assert_nodes=0`; enforces 2-argument strict-integer `Fraction(n, d)`, rejects `builtins`, `pow`, `round`, `eval`/`exec`, `importlib`, `globals`/`__globals__`, dunder `__truediv__`, duplicate JSON keys, `bool`-as-`int`, `set_option`/`leanOptions`, and comment/string/Char-literal Lean escapes.
- **Negative Controls Killed:** `24/24` adversarial mutants fail closed with exact typed error codes.

---

## 4. Scope Boundaries

1. Pure-`Init` `cmHC` and `Al-Kashi` theorems certify exact scaled integer/rational algebraic dynamics (`0` floating-point transcendental `exp`, `0` multi-layer transformer backprop).
2. Single-channel RRNS parity `{251,253,255,256}` guarantees `100%` detection of single-modulus corruptions on unsigned `[0, 16193265)` (`psi3_os2`, `signed=False`) and on centered-signed `[-8096632, 8096632]` (`crt_signed_decode` / `rrnsSignedParity256`, `signed=True`, covering all `64x64` INT8 GEMMs `|C| <= 1,048,576`); multi-channel/word-level corruptions require the companion `GF(2^61-1)` Freivalds pass (row-wise completeness over `Int` and `Z/(2^61-1)Z` plus `<= 1/(2^61-1)` collision uniqueness on invertible discrepancy columns `d * inv = p * q + 1`).
3. `BF16 ABFT` random catch rate depends on dynamic range and threshold choice; the invariant structural proof is ULP absorption (`0/200` on exact BF16 checksum collisions regardless of any zero-false-positive threshold `tau >= bf16_clean_max_rel_q` (`13/123`)).
