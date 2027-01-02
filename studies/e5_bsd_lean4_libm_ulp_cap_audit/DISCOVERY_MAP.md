# Discovery Map: Standalone Pure-`Init` Lean 4 BSD `E_5` Tier-A x Zimmermann `glibc 2.44` ULP Audit x Buckmaster `navier-stokes-certificate-{audit,julia}` x `RRNS`

- **Artifacts (`studies/e5_bsd_lean4_libm_ulp_cap_audit/`):**
  - `e5_bsd_lean/E5BsdTierA.lean` (`279L`, SHA12 `505bb9479a11`, Lean `4.36.0` pure `Init`, `0` Mathlib, `0` `sorry`, `0` `native_decide`, `0` custom axioms, `lake build --wfail` PASS, zero warnings) + `e5_bsd_lean/CheckAxioms.lean` (`15L`, SHA12 `4a6c23f31596`, axiom audit CLEAN) + `lean-toolchain` + `lakefile.toml` + `lake-manifest.json` (empty dependency list).
  - `verify_e5_libm_ulp_cap.py` (`472L`, SHA12 `064b2ea1244a`, pure stdlib `int`/`Fraction`, zero float literals, zero bare `assert` statements, zero host-path strings, 3-mode byte-identical stdout SHA12 `de85907faa45`, payload SHA12 `15ba3a46a8e2`, `6/6 PASS`, `6/6 TRAPS`).
  - `DISCOVERY_MAP.md` (this report), `README.md` (summary + reproduction commands).

## 1. Part 1: Standalone Pure-`Init` Lean 4.36.0 Formalization of Herbert `Zenodo 25838980` BSD `E_5` Tier-A
- **Zero-Mathlib, Zero-`sorry`, Zero-`native_decide`, Zero-Warning (`--wfail`) Kernel Proofs (`13` Public Theorems):**
  - `d10_insoluble_mod25` & `d10_insoluble_mod125`: **Universal over ALL `u v w : Int`** (finite `Fin 125` enumeration does not suffice!), proving the sharp `25x`-smaller `mod 25` insolubility of `10 u^4 + 10 v^4 = w^2` (`u, v` not both `5 | ·`) via `mod5_pow4` + `sq_mod5_eq_0_iff` + `sq_mod25_of_mod5_zero` (axioms: `[propext, Quot.sound]` only!).
  - `d2_insoluble_mod125` + `d2_soluble_mod25_witness`: **Universal over ALL `u v w : Int`** proving sharp `mod 125` insolubility of `2 u^4 + 50 v^4 = w^2`, paired with the zero-axiom kernel witness `(u, v, w) = (5, 1, 0)` showing `d = 2` genuinely survives `mod 25`!
  - `d5_valid_selmer_witness`: zero-axiom non-vacuous positive witness `5 * 1^4 + 20 * 1^4 = 5^2`.
  - `e5_torsion_and_generator`, `e5_duplication_2P_and_congruent5`, `p_x_not_rational_square`, `e5_compat_kernel_eq_8`: zero-axiom torsion `{O,(0,0),(5,0),(-5,0)}`, `P = (-4,6)`, cleared-denominator `2P = (1681/144, -62279/1728)` (`(-62279)^2 = 1681^3 - 25*1681*144^2`), congruent-number-5 right triangle `(3/2, 20/3, 41/6)`, universal proof `a^2 != -4 b^2` (`b != 0`), and binary compatibility kernel `8 = 2^{r_alg + 2}`.
  - `prop21_cover_monoid_laws`, `e5_cm_inert_ap_zero_sample`, `odd_mode_deg12_e5_good_primes`, `e5_bsd_tier_a_master`: kernel-decided CM-inert `#E_5(F_p) = p + 1` (`p in {3,7,11,19,23}`, `0` axioms!) and degree-12 odd-mode logarithmic-derivative identity on `E_5` good primes (`p in {3,7,13,17,29,37}`).

## 2. Part 2: Zimmermann `glibc 2.44` x Buckmaster `navier-stokes-certificate-{audit,julia}` x `RRNS` (Pillars `P1..P6`)
- **Primary Sources:** Paul Zimmermann et al., *Accuracy of Mathematical Functions* (`glibc244.pdf`, Aug 2026, Table 3/4/11: `GNU libc 2.44`, `CUDA 13.3.1`, `OpenLibm 0.8.7`, `AMD LibM 5.3`), `tristanbuckmaster/navier-stokes-certificate-audit` (`RESULTS.md`, `ASSUMPTIONS.md`, `CUDA.md`, `LIMITS.md`; `CUDA 13.0.1` + `glibc 2.39`), and `navier-stokes-certificate-julia` (`STATUS.md`: `626/866` proved as of Jan 1, 2027).

| ID | Operator & Collision | Exact `0`-Float Certified Result |
|---|---|---|
| **P1** | Zimmermann IEEE-754 ULP Law & Table-Maker's Dilemma | Certifies binary32 finite count `2^32 - 2^24 = 4,278,190,080`, exact binade conversion bracket `u < ulp_p(x)/|x| <= 2u` (`p in {24, 53}`, hitting exact `2u` at `x = 2^k`), and exact TMD midpoint flip `RN(1 + 2^{-53} ± 2^{-100})` jumping by `1 ulp = 2^{-52}`. |
| **P2** | Live Cross-Audit: Buckmaster `ASSUMPTIONS.md` vs Zimmermann Table 3 | Converting worst-case `e ulp` to worst-case relative error `2 e u` (`u = 2^{-53}`): ALL `4/4` CUDA Group A (`<= 3.1u`) and ALL `8/8` Group B (`<= 5.1u`) functions PASS under `CUDA 13.3.1`, with **`log1p` (`1.50 ulp -> 3.00u`) holding only a razor-thin `1/10 u` margin** (`cosh` `3/10 u`)! **Critical Cross-Library Porting Warning:** porting unaudited to **`glibc 2.44` `sinh` (`1.94e19 ulp` CORE-MATH integration bug!)**, **`OpenLibm 0.8.7` (Julia ecosystem!) `pow` (`636 ulp -> 424x` over the `3u` processor bound!)**, or **`AMD LibM 5.3` `sin/cos` (`10.1 ulp -> 101/15 = 6.73x` over `3u`)** shatters CAP enclosure soundness! |
| **P3** | CAP Ball-Arithmetic Enclosures & `navier-stokes-certificate-julia` | Certifies outward ball radius `(e_lib + 1/10) u |y_hat|` strictly encloses `y_true` at `e_lib in {3.1, 5.1}` (`4/4` signed extremes). Audits `navier-stokes-certificate-julia`: `626/866 = 313/433` (`72.3%`, `240` remaining; Stages `1-6, 8, 11` complete, Stage `9` quadratic form `0/130` & Stage `14` unstarted). |
| **P4** | Binary64 Cancellation vs Mandelbaum–Watson `[257,263]` `RRNS` | Pure-integer binary64 evaluation of `(2^{54} + 1) + (-2^{54})` returns **`0`** (`100%` error), whereas `63`-bit Mandelbaum–Watson `[257,263] > 251` `RRNS` computes exact **`1`** (`0` ULP error!) AND bit-exactly repairs a live single-channel SDC fault on channel `3` (`mod 233`) via `1`-drop consistency! |
| **P5** | Exact Rational Proof of Zimmermann Table 4 `glibc 2.44` `cosh(0x1p-26)` TMD Witness | At Zimmermann's exact Table 4 worst-case input `x = 2^{-26}`, proves `1 + x^2/2 = 1 + 2^{-53}` hits the **EXACT binary64 midpoint** (so naive 2-term Taylor rounds to even **`1`**!), while exact `Fraction` Taylor bounds prove `cosh(2^{-26}) > 1 + 2^{-53} + 2^{-104}/24`, forcing exact **`RN = 1 + 2^{-52}`**! |
| **P6** | `E5BsdTierA.lean` Mirror & Hygiene Audit | Certifies `E5BsdTierA.lean` (`279L`, SHA12 `505bb9479a11`) has `0` code `sorry`, `0` custom `axiom`, `0` `native_decide`, `0` host-path strings, and independently mirrors `d=10` `mod 25` (`0` sols), `2P` / congruent-5, and CM-inert `#E_5(F_p) = p+1` for `p in {3,7,11,19,23}`. |

## 3. Adversarial Traps (`6/6 CAUGHT`) & Honest Scope
- **`T1`:** Treating `1 ulp = 1u` instead of `2u` hides a `3.20u > 3.10u` failure at `e = 1.60 ulp`.
- **`T2`:** Porting the `3u` processor bound to `OpenLibm pow` (`636 ulp`) or `glibc 2.44 sinh` (`1.94e19 ulp`) explodes enclosures.
- **`T3`:** Naive 2-term Taylor on `cosh(2^{-26})` rounds wrongly to `1` vs exact `1 + 2^{-52}`.
- **`T4`:** Binary64 loses `100%` of `(2^{54}+1)-2^{54}`, while `2` simultaneous faults hit the `d_min=3` `RRNS` Singleton ceiling (`0` valid 1-drop recoveries).
- **`T5`:** Under-inflating a CAP ball by `1u` on `CUDA log1p` (`3.0u`) lets `y_true` escape the enclosure.
- **`T6`:** `E_5` `d=2` survives `mod 25` (`(5,1) -> 0`), while valid Selmer `d=5` satisfies `5*1^4 + 20*1^4 = 5^2` (non-vacuous).
- **Honest Scope:** `E5BsdTierA.lean` formalizes the algebraic/arithmetic Tier-A core of `Zenodo 25838980` cleanly as a standalone contribution; Zimmermann Table 3 double-precision ULPs are black-box lower bounds on worst-case error (exhaustive only in binary32).
