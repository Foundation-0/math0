# Exact Verification Report: Beyond-2D Tensors, Silicon-Hypersphere, Klein $V_4$ Codon Torus, & Al-Biruni Stereographic Invariants

- **Study:** `hypersphere-tensors-torus` (`HypersphereTensorsTorus` pure-`Init` Lean `4.36.0` + pure-Q oracle)
- **Verdict:** `PASS` (`overall_pass=True`)
- **Lean Verification Mode:** `live_lean_verified` (`22` zero-axiom theorems, `packages=[]`, `live_lean_executed=True`)
- **Spec SHA-256:** `658035e28d0db59cf423a875494bc304a44d2ae9f5c61d19de4f145caa2408b9`
- **Payload SHA-256:** `98af5615f8d332d0742e0ec026c7056c1eaf192100334293abd580461e2ebda3`

## Verification Gates

| Gate | Status | Description |
| :--- | :--- | :--- |
| `G1` | `PASS` | Beyond-2D tensors (`Monarch-2`/`TT`, `Cl^+(3,0) ~= H`, `SU(2)->SO(3)`, `O`, `A_8^3` `216` roots, `|G_glue|=27`, `det=1`, Leech `196,560`) |
| `G2` | `PASS` | Silicon hypersphere (`T^2->S^3->S^2`, `Cayley 2x2` `0`-drift `10^4` steps vs Euler `5/4` & binary32 `143215904337/281474976710656`) + `16x16` wave-grid (`duty_cycle=373/8192`, `isotropy_gain=2`) |
| `G3` | `PASS` | Klein `V_4` (`1056+1024+1024+992=4096`, `Pi_env` `496+3600`, `447/512`, `1/32`, `705/256`) & Al-Biruni stereographic / `2/1` obstruction |
| `G4` | `PASS` | Pure-`Init` Lean `4.36.0` (`22/22` zero-axiom, live kernel `True`) + `20/20` R5 must-fail controls + AST hygiene |

## Exact Pure-Q & Wave-Grid Summary

- **Pillar 1 (Beyond-2D Tensors):** `Monarch-2` compression `1/8`, `TT chi=2` Kronecker-sum verified (`True`), `A_8^3` `216` roots, `27` glue vectors, overlattice `det=1`, Leech kissing `196560`.
- **Pillar 2 (Silicon-Hypersphere & Wave-Grid):** `Cayley 2x2` 10k drift `0` vs binary32 `143215904337/281474976710656`; spatial `(Z/16)^2` Verlet wave-grid `16x16` over `32` steps with `max_energy_drift=0`, `duty_cycle=373/8192`, `isotropy_gain=2`, and spectral `(Z/2)^8` `H_16` Parseval drift `0`.
- **Pillar 3 (Klein V_4 Codon Torus):** `64x64` `Pi_env^2 = Pi_env` idempotent (`True`), `W_-+` non-envelope ceiling `447/512`, palindromic share `1/32`, synonymous wobble quantum `705/256`, statistical quarantine `True`.
- **Pillar 4 (Al-Biruni Anchor):** `biruni_asturlab` (`15907` tokens, manifest `aa2fb25ebeef0e869d69d23d0047f1057945547138d06f7038c92f1778d1ea4f`, north/south pole dual `True`), `5` Pell `2/1` obstruction pairs verified.

## Gate Verification Scope & Technical Notes

- **In-Script Checks Active:** `spec_md_sha256_and_strict_schema, python_ast_and_home_hygiene, pure_q_pillar1_beyond_2d_tensors, pure_q_pillar2_hopf_cayley_and_wavegrid_cpu, pure_q_pillar3_klein_v4_codon_torus, pure_q_pillar4_biruni_stereographic, r5_20_must_fail_controls, lean_static_ast_cross_bind_and_axiom_audit`
- **External CLI Gates Required (Run Externally):** `3x_python3_I_bit_identical_check, direct_lean_kernel_and_leanchecker_fresh, ci_hygiene_and_ast_audit`
- **Octonion Scan Erratum Reconciled:** Theorem 6 and verify_octonions_and_scan prove both ((e_1 e_2) e_4) e_7 = -1 != +1 = (e_1(e_2 e_4))e_7 and (e_1 e_2)(e_4 e_7) = -1, plus non-associative [1,2,4,6] scan obstruction.
- **Stereographic Pole Convention Reconciled:** North-pole r^2=(1+z)/(1-z) (stereoInvProj, Lean Thm 14) and Al-Biruni south-pole r^2=(1-z)/(1+z) (asturlabSpherePt, Lean Thm 20) satisfy z_S = -z_N; both poles are verified exact duals.
- **Spatial vs Spectral Wave-Grid Topology:** Spatial wave-grid uses cyclic (Z/16)^2 5-point Verlet leapfrog (0 energy drift), whereas spectral comparator uses (Z/2)^8 Walsh-Hadamard H_16 diagonalizing the 8-cube XOR Laplacian with Cayley 2x2 mode phases (0 Parseval drift).
