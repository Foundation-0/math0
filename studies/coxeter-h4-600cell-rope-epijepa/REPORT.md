# Exact Verification Report: Coxeter $H_4$ 600-Cell / `V720` / 64B / RoPE-Hopf + `ANNA` vs `EpiJEPA` + Heritage Bridge

- **Study:** `coxeter-h4-600cell-rope-epijepa` (`Coxeter600CellHopfEpiJEPA` pure-`Init` Lean `4.36.0` + pure-$\mathbb{Q}$ oracle)
- **Verdict:** `PASS` (`overall_pass=True`)
- **Lean Verification Mode:** live_lean_verified (`24` zero-axiom theorems, `lake_build_rc=0`, `leanchecker_rc=0`, `verify_axioms_rc=0`)
- **Spec SHA-256:** `2096eb5e8f0e4011b41c2cffcc76db177462495198a4f482c7f6501de72f35aa`
- **Payload SHA-256:** `f0665499ff4f3ff97bf0ba9e40e777ef002515bcef138abb021a397bd18d4127`

## Verification Gates

| Gate | Status | Summary |
| :--- | :--- | :--- |
| `G1` | `PASS` | 600-cell `V120` (`120` verts, `14,400` 2I closure, `600` cells & `V600` centers, global `cos^2(theta_cov)=(2+3*phi)/8 < (2+phi)/4`, `>23%` chord gap) + disjoint `V720` (`720` pts, constructive `qStarV720` `1+5=6` hits, `9423/10000 < 1/||q*||^2 < 9424/10000`, Machin+Taylor `cos^2(13.6 deg) > 9447/10000`) |
| `G2` | `PASS` | `C4` `66 B` misalignment vs `V720` `64 B` exact alignment (`4x` 32k KV VRAM), `60 -> 2` (`30x`) LUT register bound, `(rad << 10) | idx` bijection, two-sided `pL*q*pR` RoPE vs `pR^-1` sign-swap bug, Hopf `S^1` invariance & `2*beta` doubling, `0-bpw` `k_bias` linearity & `quantErr` invariance |
| `G3` | `PASS` | `ANNA` chordal Dirichlet + 4-row Rank-1 antipodal collapse witness (`L_ANNA=0`, `rank=1`, formal `offset_share=0` vs shifted `1/4`) vs `EpiJEPA` `det(I+eta W^T W)=1+n*eta < (1+eta)^n` + Heritage Girih / Al-Kashi (`1/225`, `1/625`) / Al-Tusi |
| `G4` | `PASS` | Pure-`Init` Lean `4.36.0` (`24/24` zero-axiom, `32` bound constants, `live_lean_executed=True`) + `30/30` regex-checked R5 must-fail controls + hardened AST/TOML/symlink hygiene |

## Exact Oracle Summary

- **Family 1 (`V120`/`V600`/`V720`):** `v120_count=120`, `closure_pairs=14400`, `cells=600`, `v600_distinct=600`, `v720_union=720`, `qstar_hits=1+5`, `cov_v120_cos2 in ['8567/10000', '8568/10000']`, `cov_v720_cos2 in ['9423/10000', '9424/10000']`, `chord_ratio_lower_pct>123%`.
- **Family 2 (`Hardware`):** `c4_t1=66 B` (`2` lines), `v720=64 B` (`4` bpw, 8B `1/4` GiB, 3B `288/1152` MiB), LUT `60 -> 2` regs (`30x`).
- **Family 3 (`RoPE-Hopf`):** `54` exact Pythagorean cases, sign-swap witness delta `-96/65`, `k_bias` scale `1000000000`.
- **Family 4 (`ANNA/EpiJEPA/Heritage`):** `n=4` antipodal `L_ANNA=0` (`rank=1`, `offset_share=0`, shifted `1/4`), `12` exact Gram det checks (`4x4` gap at `eta=1`: `11`), Al-Kashi `1/225` & `1/625`.

## Gate Verification Scope

- **In-Script Checks Active:** `spec_md_table_gates_theorems_and_sha256, family1_600cell_v600_v720_qstar_machin_taylor_exact, family2_hardware_64b_and_lut_exact, family3_rope_hopf_kbias_quant_err_exact, family4_anna_offset_share_epijepa_heritage_exact, lean_static_lexer_tomllib_constants_and_axiom_log, python_ast_dunder_folded_leak_and_symlink_hygiene, r5_30_regex_checked_must_fail_controls`
- **External CLI Gates Required:** `3x_python3_I_bit_identical_check, direct_lean_kernel_and_leanchecker_fresh, ci_hygiene_and_ast_audit`
