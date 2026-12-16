# Weight-6 Girth-6 qLDPC Exact Frontier, Distance Closure, and 12-Port $\mathbb{Q}[i]$ Dual-Plaquette Coupler Certification

Exact distance bounds and exact passivity certificates fail in the same place: wherever a heuristic search or a floating-point linear solver silently rounds away the last bit separating validity from failure. This study closes one open distance interval from our earlier exact certifier, maps the weight-6 girth-6 quantum LDPC frontier across seven non-isomorphic group families up to $n = 288$ with zero-heuristic branch-and-bound proofs, and extends exact $\mathbb{Q}[i]$ network certification to a 12-port dual-plaquette superconducting coupler tile where IEEE-754 binary64 fails silently in both directions.

Every code parameter, witness, matched null draw, and $\mathbb{Q}[i]$ Schur/Cayley/Sylvester invariant in [`certificate.json`](certificate.json) is produced by a single standalone ISO C11 certifier ([`qldpc_w6_cert.c`](qldpc_w6_cert.c)) with zero floating-point types, zero heap allocation, and `<16 MiB` peak RSS (`12.32 MiB` measured). An independent zero-float Python verifier ([`qldpc_w6_verify.py`](qldpc_w6_verify.py)) re-derives the code parameters $k$, the girth and the upper-bound witnesses across `-I -B`, `-I -O -B`, and `-I -B -W error`; the distance lower bounds come from the C certifier, and the Python branch-and-bound cross-check runs for `IBM_GROSS_144_12_12` only unless `--full-distance` is passed.

## 1. Exact Distance Closure of `NA_Z15rt4Z6_180_12_15_w8`

Our earlier exact certifier bounded the non-abelian weight-8 girth-6 two-block group algebra (2BGA) code over $\mathbb{Z}_{15} \rtimes_4 \mathbb{Z}_6$ ($n = 180, k = 12, w = 8, g = 6$) to $d \in [15, 16]$. Exhaustive automorphism-orbit branch-and-bound with half-weight stabilizer overlap pruning and disjoint unsatisfied-check packing closes both sides:

- **Exact distance:** $d_X = 15$, $d_Z = 15$, hence $d = 15$ and $k d^2 / n = 15$ (`EXACT_CERTIFIED`, ruling out $d = 16$).
- **Search effort:** `5,542,860` X-branch nodes and `2,590,739` Z-branch nodes across `4` verified translation orbits.
- **Structural witness:** both minimal-weight logical operators are exact cosets of the normal subgroup $\mathbb{Z}_{15} \triangleleft (\mathbb{Z}_{15} \rtimes_4 \mathbb{Z}_6)$, carried wholly on the right block for $X$ (`x_witness_hex`) and the left block for $Z$ (`z_witness_hex`). Because $S_A$ and $S_B$ intersect every $\mathbb{Z}_{15}$-coset in an even number of elements, the indicator of a coset sits identically in the kernel (`even_coset_intersection_in_kernel` in Lean 4) while escaping the stabilizer rowspace.

## 2. Weight-6 Girth-6 Exact Frontier ($n \in [144, 288]$)

Keeping parity-check weight fixed at $w = 6$ and Tanner girth at $g = 6$ puts direct pressure on hardware connectivity, because raising weight to $w = 8$ buys rate/distance margin at the expense of denser coupler routing. Across seven genuinely non-isomorphic finite groups — cyclic Generalized Bicycle (GB), abelian Bivariate Bicycle (BB), and non-abelian semidirect-product 2BGA — we certify exact $k$, exact girth $g$, and exact $d_X = d_Z = d$ on both sides, with explicit minimal-weight logical witnesses in [`certificate.json`](certificate.json).

**Novelty and prior-art accounting:** the parameter points `[[144, 12, 12]]`, `[[210, 10, 16]]`, `[[252, 12, 16]]`, `[[252, 10, 18]]`, and `[[288, 12, 18]]` are already known in the bivariate-bicycle, generalized-toric, and two-block group-algebra literature (e.g. Bravyi et al., *Nature* 2024; Eberhardt & Steffan 2024; Lin & Pryadko 2024; Liang et al. 2025). The contribution here is not claiming new asymptotic parameter records; it is deterministic, machine-checkable exact certification (`EXACT_CERTIFIED` on both $X$ and $Z$, zero Monte Carlo or heuristic distance bounds), the non-abelian vs abelian separation at fixed $n = 252$, the explicit non-isomorphic Sylow-3 twin at $n = 288$, and the matched random null comparison.

| Code | Family & Group | $[[n, k, d]]$ | $w, g$ | Orbits | Exact $k d^2 / n$ | Decimal | Status |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `NA_Z15rt4Z6_180_12_15_w8` | Non-abelian 2BGA, $\mathbb{Z}_{15} \rtimes_4 \mathbb{Z}_6$ | `[[180, 12, 15]]` | `8, 6` | `4` | `15/1` | `15.0000` | `EXACT_CERTIFIED` (closure) |
| `IBM_GROSS_144_12_12` | Abelian BB, $\mathbb{Z}_{12} \times \mathbb{Z}_6$ (gross baseline) | `[[144, 12, 12]]` | `6, 6` | `2` | `12/1` | `12.0000` | `EXACT_CERTIFIED` |
| `GB_Z105_210_10_16` | Abelian GB, $\mathbb{Z}_{105}$ | `[[210, 10, 16]]` | `6, 6` | `2` | `256/21` | `12.1905` | `EXACT_CERTIFIED` |
| `NA_Z39rt16Z3_234_8_16` | Non-abelian 2BGA, $\mathbb{Z}_{39} \rtimes_{16} \mathbb{Z}_3$ | `[[234, 8, 16]]` | `6, 6` | `78` | `1024/117` | `8.7521` | `EXACT_CERTIFIED` |
| `GB_Z126_252_12_16` | Abelian GB, $\mathbb{Z}_{126}$ | `[[252, 12, 16]]` | `6, 6` | `2` | `256/21` | `12.1905` | `EXACT_CERTIFIED` |
| `NA_Z42rt25Z3_252_10_18` | Non-abelian 2BGA, $\mathbb{Z}_{42} \rtimes_{25} \mathbb{Z}_3$ | `[[252, 10, 18]]` | `6, 6` | `6` | `90/7` | `12.8571` | `EXACT_CERTIFIED` |
| `BRAVYI_288_12_18` | Abelian BB, $\mathbb{Z}_{12} \times \mathbb{Z}_{12}$ (two-gross benchmark) | `[[288, 12, 18]]` | `6, 6` | `2` | `27/2` | `13.5000` | `EXACT_CERTIFIED` |
| `BB_Z36xZ4_288_12_18` | Abelian BB, $\mathbb{Z}_{36} \times \mathbb{Z}_4$ | `[[288, 12, 18]]` | `6, 6` | `2` | `27/2` | `13.5000` | `EXACT_CERTIFIED` |

Three structural observations stand out from the exact table:

1. **Five weight-6 girth-6 codes beat the gross-code $k d^2 / n = 12$ benchmark** (`GB_Z105_210_10_16`, `GB_Z126_252_12_16`, `NA_Z42rt25Z3_252_10_18`, `BRAVYI_288_12_18`, and `BB_Z36xZ4_288_12_18`), all with exact certified $d_X = d_Z$.
2. **Non-abelian advantage at fixed $n = 252$:** `NA_Z42rt25Z3_252_10_18` over $\mathbb{Z}_{42} \rtimes_{25} \mathbb{Z}_3$ reaches `[[252, 10, 18]]` ($k d^2 / n = 90/7 \approx 12.8571$, `+7.14%` above `12`), outperforming the cyclic abelian `GB_Z126_252_12_16` (`[[252, 12, 16]]`, $256/21 \approx 12.1905$) at identical blocklength and weight.
3. **Non-isomorphic $n = 288$ twin:** `BB_Z36xZ4_288_12_18` matches `[[288, 12, 18]]` ($27/2 = 13.5$) over $\mathbb{Z}_{36} \times \mathbb{Z}_4$, which is non-isomorphic to $\mathbb{Z}_{12} \times \mathbb{Z}_{12}$ because its Sylow-3 subgroup is $\mathbb{Z}_9$ rather than $\mathbb{Z}_3 \times \mathbb{Z}_3$ (element $(1, 0)$ has order $36$, whereas every element of $\mathbb{Z}_{12} \times \mathbb{Z}_{12}$ satisfies $12 g = 0$; proved formally in Lean 4 as `z36x4_not_isomorphic_z12x12_exponent`).

### Matched Random Null Ensemble (`1,400` Deterministic Draws)

To check how rare these algebraic weight-6 codes are inside their own group algebras, [`qldpc_w6_cert.c`](qldpc_w6_cert.c) draws `200` random weight-6 generator pairs $(S_A, S_B)$ per group (`1,400` total, deterministic 64-bit LCG seed `0x51c0de26`, replayed bit-for-bit in [`qldpc_w6_verify.py`](qldpc_w6_verify.py)):

| Group ($n$) | Target $k$ | `g >= 6` | `k > 0` | `g >= 6 & k > 0` | `g >= 6 & k >= k_target` | Max $k$ (`g >= 6`) | ISD UB $> 12$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $\mathbb{Z}_{12} \times \mathbb{Z}_6$ (`144`) | `12` | `102/200` | `39/200` | `18/200` | `0/200` | `8` | `0/200` |
| $\mathbb{Z}_{105}$ (`210`) | `10` | `156/200` | `16/200` | `11/200` | `0/200` | `8` | `0/200` |
| $\mathbb{Z}_{39} \rtimes_{16} \mathbb{Z}_3$ (`234`) | `8` | `59/200` | `32/200` | `3/200` | `1/200` | `8` | `0/200` |
| $\mathbb{Z}_{126}$ (`252`) | `12` | `163/200` | `22/200` | `15/200` | `3/200` | `12` | `0/200` |
| $\mathbb{Z}_{42} \rtimes_{25} \mathbb{Z}_3$ (`252`) | `10` | `83/200` | `162/200` | `63/200` | `5/200` | `12` | `0/200` |
| $\mathbb{Z}_{12} \times \mathbb{Z}_{12}$ (`288`) | `12` | `142/200` | `35/200` | `22/200` | `4/200` | `16` | `0/200` |
| $\mathbb{Z}_{36} \times \mathbb{Z}_4$ (`288`) | `12` | `146/200` | `9/200` | `7/200` | `1/200` | `12` | `1/200` |
| **Total (`1,400` draws)** | — | **`851` (`60.8%`)** | **`315` (`22.5%`)** | **`139` (`9.9%`)** | **`14` (`1.0%`)** | — | **`1` (`0.071%`)** |

Only `139 / 1,400` draws (`9.9%`) simultaneously achieve girth $\ge 6$ and $k > 0$, `14 / 1,400` (`1.0%`) reach the target dimension, and just `1 / 1,400` (`0.071%`) survives even a fast upper-bound screen for $k d_{\mathrm{UB}}^2 / n > 12$. Notably, $\mathbb{Z}_{42} \rtimes_{25} \mathbb{Z}_3$ yields far more nontrivial girth-6 codes (`63/200`) than cyclic $\mathbb{Z}_{126}$ (`15/200`), yet `0/200` random draws beat $12$, separating structured generator selection from generic non-abelian sampling.

## 3. 12-Port Dual-Plaquette $\mathbb{Q}[i]$ Coupler & Binary64 Passivity Cliff Atlas

A weight-6 stabilizer tile in superconducting hardware does not live in isolation: two adjacent weight-6 check stars share two data qubits and couple indirectly through parasitic bus modes. We model a 12-port dual-plaquette tile — two shared data ports (`0, 1`), two check-ancilla ports (`2, 3`), four exclusive ports on plaquette A (`4..7`), four exclusive ports on plaquette B (`8..11`), and four internal coupler modes (`0..3`) — with zero direct cross-plaquette admittance ($Y_{PP}[4..7, 8..11] = 0$), so all cross-plaquette crosstalk $|S_{4,8}|^2$ flows strictly through the eliminated internal modes via the Schur complement

$$Y_{\mathrm{eff}} = Y_{PP} - Y_{PI} Y_{II}^{-1} Y_{IP}, \qquad S = (\tilde{Z} - I)(\tilde{Z} + I)^{-1} = (I - Y_{\mathrm{eff}})(I + Y_{\mathrm{eff}})^{-1}.$$

Passivity is certified simultaneously on the Hermitian conductance matrix $H = Y_{\mathrm{eff}} + Y_{\mathrm{eff}}^\dagger$ and the scattering defect matrix $P = I - S^\dagger S$ using all 12 exact Gaussian-elimination Sylvester pivots over $\mathbb{Q}[i]$ (zero floating-point operations in C11 and Python `Fraction`), alongside a bit-exact pure-integer IEEE-754 binary64 round-to-nearest-even (RNE) emulator (`C11 == Python` hex-identical across all 12 test cases) and an empirical `NumPy`/`SciPy` `complex128` verification script ([`verify_numpy_scipy_cliff.py`](verify_numpy_scipy_cliff.py), output in [`numpy_scipy_cliff_receipt.json`](numpy_scipy_cliff_receipt.json)).

### Three Regimes and Two Opposite Floating-Point Failure Modes

1. **Nominal passive tile ($\delta = 1/4$):** strictly passive in exact $\mathbb{Q}[i]$ (`12/12` positive pivots on both $H$ and $P$), Cayley identity $(\tilde{Z}-I)(\tilde{Z}+I)^{-1} = (I-Y_{\mathrm{eff}})(I+Y_{\mathrm{eff}})^{-1}$ verified entrywise, exact cross-plaquette crosstalk $|S_{4,8}|^2 \approx 4.4128 \times 10^{-4}$, full agreement with `NumPy`/`SciPy` (`0` warnings).
2. **Direction A — Passive near-pole sweep ($\delta = 2^{-k}$, $k \in \{4, 12, 20, 28, 36, 44, 50, 52, 54, 56\}$) causing false non-passivity and crosstalk collapse:**
   - Every point is strictly passive in exact $\mathbb{Q}[i]$ (`12/12` positive pivots on $H$ and $P$).
   - Starting at $k = 44$ and continuing through $k = 50, 52, 54, 56$ (`5/10` points), pure-integer IEEE-754 RNE, `NumPy`, and `SciPy` all flip $P = I - S^\dagger S$ **false non-passive** ($\lambda_{\min}(P) < 0$).
   - At $k = 44$ and $k = 50$, **both `NumPy` and `SciPy` emit `0` warnings** while returning negative $\lambda_{\min}(P)$ (`-4.67e-9` and `-1.19e-5` in `SciPy`; `-2.04e-9` and `-8.73e-6` in `NumPy`).
   - At $k = 56$, `NumPy` still emits `0` warnings (`SciPy` emits `2`), both flip $H$ negative (`-0.2000`), and cross-plaquette crosstalk $|S_{4,8}|^2$ collapses by **`23.14x`** (`0.003973` exact vs `0.0001717` in `NumPy`/`SciPy`; `15.79x` in pure-integer RNE).
3. **Direction B — Active-defect cliff causing silent false passivity and `282.57x` crosstalk underestimation:**
   - Set the internal $2 \times 2$ sub-block on modes $(2, 3)$ to three **100% exact binary64 integers** (zero input rounding error):
     $$a = 231 \cdot 2^{46} = 16255179905040384, \qquad c = 15 \cdot 2^{49} = 8444249301319680, \qquad b = 4386623013672561.$$
   - In exact arithmetic, $a b - c^2 = -633{,}318{,}697{,}598{,}976 < 0$: the internal block has an active (negative-conductance) defect, and the eliminated 12-port network is **strictly non-passive** in both $H$ and $P$. Two explicit sparse integer port vectors witness active power gain directly:
     - $v_1 = e_2 - e_3$: $v_1^\dagger H v_1 = -276296324541737 / 2^{47} \approx -1.9632 < 0$ and $v_1^\dagger P v_1 \approx -3.1594 < 0$.
     - $v_2 = e_4 - e_7 + e_8 - e_{11}$ (pure cross-plaquette): $v_2^\dagger H v_2 = -65/6 \approx -10.8333 < 0$ and $v_2^\dagger P v_2 \approx -15.7792 < 0$.
   - Yet because both `fl(c / a)` and `fl(fl(c / a) * c)` round strictly downward in IEEE-754 binary64 RNE, the computed Schur pivot flips sign from negative to exact $+1/2$ (`0x3fe0000000000000`). Pure-integer RNE, `NumPy`, and `SciPy` all certify the unstable tile as **strictly passive** ($\lambda_{\min}(H) = +0.500000$, $\lambda_{\min}(P) = +0.614097$) and underestimate cross-plaquette crosstalk $|S_{4,8}|^2$ by **`282.57x`** (`0.314243` exact vs `0.001112` binary64).
   - **Warning behaviour (reported cleanly without conflating libraries):** `numpy.linalg.solve` emits **`0` warnings** on this cliff (completely silent false passivity); `scipy.linalg.solve` emits **`1` `LinAlgWarning`** (ill-conditioned `rcond`) while returning the exact same false-passive eigenvalues and `282.57x` crosstalk collapse.

## 4. Formal Lean 4.36.0 Certificates (Pure `Init`, Zero Forbidden Axioms)

Under [`lean/`](lean/), a self-contained Lean `4.36.0` package with zero external dependencies (`Init` only) formalises the algebraic foundations of both the exact distance solver and the binary64 passivity cliff across `20` axiom-audited theorems (backed by `9` auxiliary lemmas):

- **[`lean/QldpcW6Cert/HalfWeightPruning.lean`](lean/QldpcW6Cert/HalfWeightPruning.lean):** exact XOR Hamming-weight identity (`wt_xor_add_two_and`), stabilizer half-weight overlap pruning (`min_weight_stab_overlap_le_half`, `min_weight_stab_overlap_le_div2`), disjoint unsatisfied-check packing lower bound and tight ban soundness (`disjoint_packing_lower_bound`, `disjoint_packing_tight_ban`), normal-subgroup even-overlap kernel theorem (`even_coset_intersection_in_kernel`), exact rational $k d^2 / n$ orderings across all certified frontier codes, and the exponent non-isomorphism proof $\mathbb{Z}_{36} \times \mathbb{Z}_4 \not\cong \mathbb{Z}_{12} \times \mathbb{Z}_{12}$ (`z36x4_not_isomorphic_z12x12_exponent`).
- **[`lean/QldpcW6Cert/DualPlaquetteCouplerQi.lean`](lean/QldpcW6Cert/DualPlaquetteCouplerQi.lean):** exact $\mathbb{Z}[i]$ Cayley passivity identity (`zi_cayley_passivity_identity`), exact 53-bit binary64 representability of $(a, b, c)$ (`cliff_inputs_exact_binary64`), exact negative determinant (`cliff_exact_det_negative`), unique strict IEEE-754 RNE quotient and product rounding bounds (`cliff_rne_quotient_unique`, `cliff_rne_product_unique`), exact sign flip `2b - p = +1 > 0` (`cliff_ieee754_schur_flips_positive`), and the exact port witness negativity and `> 282x` crosstalk collapse (`cliff_port_witness_and_crosstalk_ratio`).
- **[`lean/VerifyAxioms.lean`](lean/VerifyAxioms.lean):** prints the exact axiom footprint of all `20` target theorems via pure `#print axioms` (checked in CI for zero `sorryAx`, `Classical.choice`, `Lean.ofReduceBool`, or `Lean.trustCompiler`).

Because this workstation enforces a strict low-RAM guard (`MemAvailable < 1500 MiB` during generation), the Lean package is kernel-checked and verified by `lake build`, `lake env lean VerifyAxioms.lean`, and `leanchecker --fresh` in the repository GitHub Actions workflow (`.github/workflows/qldpc-weight6-frontier-w2-ci.yml`).

## 5. Reproduction and Verification

```bash
cd studies/qldpc-weight6-frontier-w2

# 1. Build and run ISO C11 certifier (release + ASan/UBSan parity)
cc -std=c11 -O3 -Wall -Wextra -Werror -pedantic qldpc_w6_cert.c -o /tmp/qldpc_w6_cert
/tmp/qldpc_w6_cert /tmp/cert_rel.json
diff -u certificate.json /tmp/cert_rel.json

cc -std=c11 -O2 -g -Wall -Wextra -Werror -pedantic -fsanitize=address,undefined -fno-omit-frame-pointer qldpc_w6_cert.c -o /tmp/qldpc_w6_cert_san
/tmp/qldpc_w6_cert_san /tmp/cert_san.json
diff -u certificate.json /tmp/cert_san.json

# 2. Independent 3-mode zero-float Python verifier and 28-mutant adversarial suite
python3 -I -B qldpc_w6_verify.py
python3 -I -O -B qldpc_w6_verify.py
python3 -I -B -W error qldpc_w6_verify.py

python3 -I -B test_qldpc_w6.py
python3 -I -O -B test_qldpc_w6.py
python3 -I -B -W error test_qldpc_w6.py

# 3. Empirical NumPy/SciPy complex128 cliff check (optional, requires numpy & scipy)
python3 -I -B verify_numpy_scipy_cliff.py

# 4. Integrity manifest
sha256sum -c SHA256SUMS

# 5. Pure-Init Lean 4.36.0 kernel verification (requires Lean 4.36.0 toolchain)
(cd lean && lake build && lake env lean VerifyAxioms.lean)
```

## 6. File Manifest

- [`qldpc_w6_cert.c`](qldpc_w6_cert.c): standalone ISO C11 exact certifier (`BigInt` $\mathbb{Q}[i]$ + exact orbit-broken branch-and-bound + deterministic 1,400-draw matched null + pure-integer IEEE-754 RNE).
- [`certificate.json`](certificate.json): exact machine-readable certificate covering all 8 codes, 1,400 null draws, and 12 coupler configurations.
- [`qldpc_w6_verify.py`](qldpc_w6_verify.py): zero-shared-code, zero-float Python verifier (`Fraction`, exact `int` bitmasks, exact IEEE-754 RNE replay, Python branch-and-bound cross-check on the gross code).
- [`test_qldpc_w6.py`](test_qldpc_w6.py): `28`-mutant non-vacuous adversarial test suite + AST zero-float / zero-assert / zero-malloc static hygiene audit.
- [`verify_numpy_scipy_cliff.py`](verify_numpy_scipy_cliff.py) & [`numpy_scipy_cliff_receipt.json`](numpy_scipy_cliff_receipt.json): empirical `NumPy`/`SciPy` `complex128` comparison across the nominal tile, passive pole sweep, and active-defect cliff.
- [`lean/`](lean/): Pure-`Init` Lean `4.36.0` formalisation (`20` axiom-audited theorems) + `VerifyAxioms.lean`.
- [`SHA256SUMS`](SHA256SUMS): SHA-256 integrity manifest for every tracked file in this study.
