# Exact Verification Report: Sidon/Singer, `C1a`, `OQP #23`, Discrete Diameter/Heisenberg Cores, & Classical Algebraic Heritage

## Overview & Execution Provenance
- **Certificate Schema:** `math0.sidon_gramian_heritage.v1`
- **Oracle Class / Mode:** `exact` (`cpu_only_pure_q_and_pure_init_lean436`)
- **Lean Verification Mode:** `live_lean_verified` (`axiom_verification_mode = live_lean_kernel_and_pinned_log`, `live_lean_executed = True`)
- **Overall Pass:** `True` (`20/20` negative controls killed)
- **Spec SHA-256:** `49d7ea6a42e345de3aef2bba2fba0b0b12a8fcdb69e141093aed8955eb1e8d57`
- **Core Payload SHA-256:** `911c65cf1934dae148a7192e86599cab11e91e6b5e2ec34bf234a92de574ae59`
- **Certificate File SHA-256:** `cc24b56a9f6d45582b333fa46712aaeb5de6f6a6f7e067feeef677e56bddf0c3` (`payload_sha256 = 8b77ea3a86e66a56aafeb268b98b0897be578f7dcdfbe9b179eaf0f8df3cdc35`)
- **Verifier Script SHA-256:** `ba3ae7d50ffe9e226b54f265a5deecfd0bbd8a7e33b331ab7e21ef5662b8f416`

## Verification Scorecard
| Gate | Status |
| :--- | :--- |
| `ismi_openiti_heritage_verified` | `True` |
| `lean_zero_axioms_21_of_21` | `True` |
| `luminabench_plus4_witnesses_verified` | `True` |
| `pure_q_ast_and_negative_controls_pass` | `True` |
| `sidon_singer_c1a_oqp_verified` | `True` |

## Part A — Pure-`Init` Lean `4.36.0` Kernel Audit (`21/21` Zero-Axiom)
- **Toolchain / Packages:** `leanprover/lean4:v4.36.0` / `packages = 0` (`lakefile_validated = True`)
- **Live Lean Kernel Check:** `live_lean_verified` (isolated temp `lake build` + `leanchecker --fresh` + `VerifyAxioms.lean` `RC=0`, target `.lake`-free)
- **Zero-Axiom Theorems:** `21/21` (`Classical.choice=0`, `propext=0`, `Quot.sound=0`, `sorryAx=0`)
- **`ConjecturesAndHeritage.lean` SHA-256:** `452561d889d491e8e1b0f7eed462f96928b2f819122deea08f3197a6a31ca2c0`
- **`VerifyAxioms.lean` SHA-256:** `97c93aec31357e495a0e466f8a4d973273299839e255c77d9f8bbca1057c96ca`
- **`axiom_audit.log` SHA-256:** `6f9f43acb7d0aff73516a0956740f1c54a257b1dc03d9ded08871b2b5cf621c0`

## Part B — `formal-conjectures` / `erdosproblems` / `OQP #23`
- **Singer Difference Sets Verified (`Z/(q^2+q+1)Z`):** `q in [2, 3, 4, 5, 7]`
- **Erdős-Turán `N=11` Sharpness:** `[0, 1, 4, 9, 11]` (`erdos_turan_gap_sharp_at_n11=True`)
- **`C1a` 24-bin Lean Witness:** `C_1a <= 1112/675` (`<= 33/20`)
- **`C1a` 1319-bin AlphaEvolve V2 (`10^6` exact Q) witness ratio:** `23131646967312383/15388639436412025`; verified `C_1a <= 23131646967312383/15388639436412025 <= 1879/1250`. The value `323/250` (`1.292`) is an unverified external 2026 preprint (PBV2026) lower-bound claim (`>=`, not strict `<`); the independently verified literature lower bound is `>= 1.2802` (IX2026). This head does not prove a lower bound on `C_1a`.
- **`OQP #23` (`d=2` Bloch Tetrahedral ETF):** off-diagonal `|<psi_i|psi_j>|^2 = 1/3` (`Welch = 1/3`, frame potential `8/1`, cleared sum `192`)

## Part C — Constructive Combinatorial Cores (`LuminaBench +4`, 2026-11-28)
- **`unit-diameter-v2`:** BFS diameters `n=2..6` = `[1, 4, 8, 12, 19]`, `64` order-`36` eliminations max moves `972 <= 1260`, `A136184(36) = 1434`
- **`consecutive-cycle-diameter-v2`:** `253` graphs (`n <= 24`, `80201` ordered pairs), `conj18Diam(10,5) = 3`
- **`heisenberg-distance-clt`:** `13` Cayley BFS groups `d in [1, 4]` (`5421` vertices) + DP histograms `H_14(Z/2)` (`diam=28`, `mode=14`), `H_7(Z/4)` (`diam=42`, `mode=21`)
- **`rank-two-prime-power`:** `625` `q=3` differential DP-vs-brute controls + `q in [5, 7, 25, 49]` sharp `4q-4` lower vs `4q-3` extensions (`q<=7` all nonzero classes mod `q^2` checked)

## Part D — `ISMI` / `OpenITI` Classical Algebraic Heritage
- **Al-Karajī (`ISMI /person/76981`, `/text/97990`):** `sum(k^3) = (sum k)^2` verified `n=0..40` (`41` cases + universal Lean induction)
- **Al-Samawʾal (`ISMI /person/24831`, `/text/102132`):** `Z`-indexed Laurent table multiplication (`26` eval points + universal Lean theorem)
- **Ibn al-Haytham (`ISMI /person/74095`, `Maqala fi misahat al-mujassam al-mukafi (Treatise on the Measurement of the Paraboloid)`):** `30 * sum(k^4) = n(n+1)(2n+1)(3n^2+3n-1)` verified `n=0..40` (`ibn_al_haytham_denom15_rejected=True`)

## Verifier Hygiene, Negative Controls & Scope Boundaries
- **AST & Safety Hygiene:** `float=0`, `div=0`, `pow=0`, `assert=0`, `banned_imports=0`, `unix_home_leaks=0`
- **Negative Controls Killed:** `20/20` adversarial mutants fail closed with exact typed error codes.
- **Fourth-Power Sum Denominator Check (`denom = 30`):** Enforces `30 * sum(k^4) = n(n+1)(2n+1)(3n^2+3n-1)` universally in Lean and in pure `Q`, while negative control `neg_ibn_al_haytham_denom15_rejected` (`IBN_HAYTHAM_CLOSED`) and schema guard `IBN_HAYTHAM_BAD_DENOM` fail closed on denominator `15`.
- **Scope Limitations:** Open asymptotic conjectures (`B_2[1]` `k <= sqrt(N) + O(N^(1/4))`, true infimum `C_1a in [1.292, 1.50286286]`, Zauner `d`-dimensional SIC-POVM existence) are NOT claimed; verified artifacts establish zero-axiom universal algebraic cores and finite constructive bounds.
- **Cross-Repository Provenance:** Al-Karaji and Al-Samawal identities (`al_karaji_*`, `al_samawal_*`) are anchored to primary `ISMI` identifiers for cross-reference with `Foundation-0/bayt-al-hikma`. The Ibn al-Haytham identities (`ibn_al_haytham_*`) are cited to the paraboloid-measurement treatise via `ISMI /person/74095`; no OpenITI text identifier is claimed.
