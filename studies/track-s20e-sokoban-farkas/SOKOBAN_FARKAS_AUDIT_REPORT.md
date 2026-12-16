# Track S20e: Coupled Multi-Entity Farkas LP Formulations & Deadlock Obstructions on Open Sokoban Frontier Rooms (`III-14`, `III-20`, `III-21`)

- **Track:** `S20e` (`track-s20e-sokoban-coupled-farkas-obstructions`)
- **Oracle Class:** `exact` (pure Python 3 standard library; `int` and `fractions.Fraction` only; `0` floats on trust paths; `0` bare `assert`s; `0` external dependencies; Zone-B fail-closed I/O & public API boundaries)
- **Novelty Classification:** `N0` (no recorded prior-art check supports an `N1` claim; this is a pure-$\mathbb{Z}/\mathbb{Q}$ coupled multi-entity Farkas LP solver, empirically 1-step-consistent coupled potentials, concrete non-separable deadlock cut-set witnesses, and Law-2b residual gap diagnostics built atop `N0` classical LP duality / cost partitioning and `ahrazzle/soko` catalog baselines)
- **Scope & Soundness Honesty (`closes_global_frontier_optimality: false`, `global_homomorphism_soundness_proved: false`):**
  - The Farkas LP certificates verify exact strong duality (`primal == dual` in $\mathbb{Q}$) on the constructed quotient graphs. However, **`11/14` room quotients** (`3/3` on `III-14`, `3/4` on `III-20`, `5/7` on `III-21`) are chain abstractions whose lengths are copied from `eval_iii*_coupled`, so `primal == dual` holds by construction on those chains (`III-21`'s `569`-vertex / `1,709`-edge concrete pre-release Druid maze and the `6`-state/`7`-state switch cycles are multi-state graphs).
  - Global lower-bound soundness of `24 / 9 / 30` on concrete `Part3Oracle` states therefore rests on `eval_iii*_coupled` being sound 1-step-consistent quotient homomorphisms — an **open assumption not exhaustively proved** over the full reachable state space, empirically validated here with `0` Bellman violations on sampled concrete transitions (`296 / 284 / 571` edges: reference routes plus `16 × 16` seeded off-route random walks).
  - Gains (`21 -> 24`, `3 -> 9`, `21 -> 30`) hold strictly against the **1-box / 1-hero LP baselines** (`h_vault`, `soko#53 C2 h_OC`); stronger existing `ahrazzle/soko` bounds (`III-14` PDB `≥ 34` on 14×7 / `≥ 38` on 15×7 in `docs/frontier-dossier.md`, `III-20` search `≥ 48` in `soko/README.md`) and global search floors (`44 / 77 / 270`) remain strictly tighter.

---

## 1. Executive Results Table (All 3 Open Frontier Rooms)

| Room | Board | Prior 1-Box / 1-Hero LP Root (`soko`) | Stronger Existing `soko` Bounds | **Track S20e Coupled Potential / Quotient LP (`primal == dual` in $\mathbb{Q}$, conditional soundness)** | Lift vs. 1-Box/1-Hero LP | Global Search Floor / Known Route | Residual Gap (Floor / Known) | Sampled Concrete Edges Checked (`route + 16×16 walks`, `Bellman Violations`) |
|---|---|---:|---|---:|---:|---:|---:|---:|
| **`III-14`** | `15×7` (`B, D`, `9` switches `}`) | `21` (`h_vault`; `h_dir=11`, `1-hero=10`) | PDB `≥ 34` (14×7) / `≥ 38` (15×7) | **`24`** (`9 + 1 + 14`; `3/3` chains) | **`+3`** (`+14.3%`) | `44` / `48` | `20` / `24` | `296` sampled (`0`) |
| **`III-20`** | `15×9` (`F, T, W, P, D`, `12` Goblins, no Bard) | `3` (`soko#53` C2 `ceil(14/5)`) | Search `≥ 48` (`soko` README) | **`9`** (`1 + 1 + 3 + 4`; `3/4` chains + `6`-state switch cycle) | **`+6`** (`3.00×`) | `77` / `84` | `68` / `75` | `284` sampled (`0`) |
| **`III-21`** | `23×13` (all `6` heroes, `6` Goblins, `8` crates) | `21` (`soko#53` C2 `h_OC`) | — (global floor `270`) | **`30`** (`1+1+1+2 + 6 + 18 + 1`; `5/7` chains + `7`-state cycle + `569`-v maze) | **`+9`** (`+42.9%`) | `270` / `316` | `240` / `286` | `571` sampled (`0`) |

- **Fractional Shared-Action Farkas Witness (`FRAC_SHARED`):** Two coupled quotients sharing action `SHARED` with fractional rational cost partition $(w_1, w_2) = (1/3, 2/3)$ plus private actions `PRIV_1`, `PRIV_2` certify strictly non-integral individual potentials $h_1(s_0) = 5/3$, $h_2(s_0) = 7/3$ with exact zero strong duality gap $5/3 + 7/3 = 4 = \lambda_{\text{SHARED}}(2) + \lambda_{\text{PRIV\_1}}(1) + \lambda_{\text{PRIV\_2}}(1)$.
- **Concrete Non-Separable Deadlock Cut-Set Witnesses (`3/3` Verified, Non-Empty `goals`):** Each witness explores the exact reachable concrete subgraph under `Part3Oracle` (confirming `0` reachable winning states), appends an explicit unreachable winning-target vertex (`goals = [43]`, `[5]`, `[3]`) outside the closed reachable cut-set, and is checked by `verify_deadlock_cut_certificate` (non-empty `goals`, `start ∈ cut_set`, `cut_set ∩ goals = ∅`, zero escaping edges):
  - `III-14` (`III-14_bard_5x5_rigid_2crate_blowoff_deadlock`): `43`-state closed cut-set under Bard's $5\times 5$ Chebyshev rigid-aura $y_1 = y_2$ coupling vs. **both** 1-crate projections finite (`dist = 8` on `56` states and `dist = 8` on `65` states).
  - `III-20` (`III-20_goblin_ring_no_priest_deadlock`): `5`-state closed cut-set for Fighter facing `III-20`'s 4-Goblin ring around `G` without Priest vs. 1-entity Goblin-blind projection finite (`dist = 3`, `15` states); coupling Priest `P` restores exact win in **`9` steps** (independently replayed route `ARDARDLAR`).
  - `III-21` (`III-21_wizard_sealed_alcove_deadlock`): `3`-state closed cut-set for Wizard sealed behind `III-21`'s 2-thick `#` alcove barrier without Druid vs. 1-entity wall-blind projection finite (`dist = 5`, `21` states).
- **Negative Law-2b `must_fail` Control (`III-21_naive_unpartitioned_l1_sum`):** Naive unpartitioned 6-hero $L_1$ sum (`h_0 = 48`) suffers **`22` concrete Bellman violations** on `III-21`'s 316-key route with **`max_1step_drop = 9`** (cleanly falsified).

---

## 2. Exact Coupled Action-Class Farkas Formulation & Open Soundness Assumption

Given $M$ finite quotient transition graphs $Q_m = (V_m, s_{0,m}, G_m, E_m)$ labeled by disjoint concrete action classes $a \in \mathcal{A}$ and rational cost partition $w_{m,a} \in \mathbb{Q}_{\ge 0}$ satisfying $\sum_{m=1}^M w_{m,a} \le 1$ ($\forall a \in \mathcal{A}$):

- **Primal LP:** $\max \sum_{m=1}^M h_m(s_{0,m})$ subject to $h_m(g) = 0$ ($\forall g \in G_m$) and $h_m(u) - h_m(v) \le w_{m,a}$ ($\forall (u, v, a) \in E_m$).
- **Farkas Dual LP:** $\min \sum_{a \in \mathcal{A}} \lambda_a$ subject to unit $s_{0,m} \to G_m$ flow conservation ($y_{m,e} \ge 0$) in every $Q_m$ and $\sum_{e \in E_m(a)} y_{m,e} \le \lambda_a$ ($\forall m, a$).
- **Conditional Concrete Soundness (Open Assumption):** Whenever every $\pi_m$ is a sound quotient homomorphism for each concrete action class $a$, $H(s) = \sum_m h_m(\pi_m(s))$ satisfies $H(s) - H(s') \le \sum_m w_{m,a} \le 1$ globally, and $\lceil H(s) \rceil$ is an admissible lower bound. **This homomorphism condition is NOT mechanically proved here for `eval_iii14_coupled`, `eval_iii20_coupled`, or `eval_iii21_coupled` across all reachable concrete states** — it is supported only by the informal per-component design sketches below and empirical transition sampling (`0` violations across `296 / 284 / 571` sampled edges).
- **Verifier Architecture (`sokoban_farkas_audit.py`):** `verify_coupled_farkas_certificate` and `verify_deadlock_cut_certificate` implement separate exact-`Fraction` LP/cut verification logic directly over serialized JSON; however, concrete room checks and full certificate replay import `Part3Oracle`, `FRONTIER_CATALOG`, `eval_iii*_coupled`, `verify_concrete_room_bound`, and the builders from `sokoban_farkas_oracle.py` (not a zero-shared-code verifier).

### Per-Room Coupled Quotient Decompositions & Informal Component Sketches
1. **`III-14` (`24 = 9 + 1 + 14`; `3/3` chain quotients from `eval_iii14_coupled`):**
   - `Q_1` (`D_W2C`, `9`, chain): Perimeter wall-to-crate harvest supply deficit (`9` switches `S_9`, `0` initial non-perimeter weighing objects; each Druid `w2c` creates at most `1` crate).
   - `Q_2` (`A_SW`, `1`, chain): Active-hero switch parity (`D` cannot move crates, so at least `1` `'A'` switch `D -> B` is needed while `weighed_nonhero < 9`).
   - `Q_3` (`MOVE_BD`, `14`, chain): Coupled Bard-conservation + 9-switch supply + Druid vault heuristic (`b_R - b_L = g_{B,x} - B_x`, `b_D - b_U = g_{B,y} - B_y` over 9 distinct supply objects onto `S_9`).
2. **`III-20` (`9 = 1 + 1 + 3 + 4`; `3/4` chain quotients + `6`-state switch cycle):**
   - `Q_1` (`D_W2C_L`, `1`, chain) & `Q_2` (`D_W2C_R`, `1`, chain): Pairwise-disjoint `#`-wall cuts sealing Priest `4@(1,4)` (`C20_L`) and the 4 right-vault goals (`C20_R`).
   - `Q_3` (`A_SW`, `3`, real `6`-state cyclic automaton): Post-breach `'A'`-switch cycle (`W(3) -> P(4) -> D(6) -> post`).
   - `Q_4` (`M_OCC_MOVE`, `4`, chain): Moveable+Hero occupancy set directional frontier to `G20_R` (intended invariant under Wizard ray-swaps that permute elements within the moveable set without Bard).
3. **`III-21` (`30 = 1 + 1 + 1 + 2 + 6 + 18 + 1`; `5/7` chains + `7`-state cycle + `569`-vertex concrete maze):**
   - `Q_1..Q_4` (`5`, chains): Four pairwise-disjoint sealed-component Druid breach cuts (`B21_DRU = 1`, `B21_BARD = 1`, `B21_BG = 1`, 2-thick Wizard alcove `R21_WIZ = 2`), checked disjoint by `require_pairwise_disjoint`.
   - `Q_5` (`A_SW`, `6`, real `7`-state cyclic automaton): Post-breach 6-hero switch cycle (`F(1)->T(2)->W(3)->P(4)->B(5)->D(6)->post`).
   - `Q_6` (`DRU_PRE_MAZE` + `D_W2C_OTHER`, `18`, real graph LP): Full-board `23×13` concrete pre-release Druid maze quotient (**`569` vertices, `1,709` edges**, `18`-edge tight Farkas dual unit flow) derived directly from `Part3Oracle(III-21)` while Wizard remains sealed behind `#` walls.
   - `Q_7` (`WIZ_POST_GOAL`, `1`, chain): Post-release Wizard goal step (`0` on goal, `1` off goal).

---

## 3. Law-4 Novelty Accounting (`N0`) & Law-2b Residual Gaps

### `N0` Classical & Prior-Art Quarantine
- Farkas' lemma (1902), LP strong duality, shortest-path Bellman potentials, and optimal cost partitioning.
- *Heroes of Sokoban Part III* puzzle specification and catalog boards/routes (`III-14`, `III-20`, `III-21`) in `ahrazzle/soko`.
- Prior 1-box/1-hero LP baselines (`III-14`: `max_manhattan=10`, `h_dir=11`, `h_vault=21`; `III-20`: `soko#53` C2 `h_OC = ceil(14/5) = 3`; `III-21`: `soko#53` C2 `h_OC = 21`), stronger existing `ahrazzle/soko` bounds (`III-14` PDB `≥ 34` on 14×7 / `≥ 38` on 15×7; `III-20` search `≥ 48`), and global search floors (`44`, `77`, `270`).

### `N0` Contributions in Track S20e
- Pure-$\mathbb{Z}/\mathbb{Q}$ action-class cost-partitioned multi-quotient Farkas LP solver and serialized LP/cut verifier (`sokoban_farkas_oracle.py`, `sokoban_farkas_audit.py`), including the concrete `569`-vertex `III-21` pre-release Druid maze Farkas dual and `FRAC_SHARED` fractional strong-duality witness.
- Empirically 1-step-consistent coupled multi-entity heuristics lifting the 1-box/1-hero LP baselines (`21 -> 24`, `3 -> 9`, `21 -> 30`, conditional on unproven global quotient-homomorphism soundness).
- Three concrete non-separable multi-entity deadlock cut-set witnesses grounded directly in `III-14`, `III-20`, and `III-21` (with `9`-step Priest-escort restoration witness `ARDARDLAR`).

### Law-2b Honest Residual Gap Diagnosis
These root coupled potentials do **not** close global optimality (and remain below the stronger `soko` PDB/search bounds on `III-14`/`III-20`):
- **`III-14` (`24` vs PDB `≥ 34/38`, floor `44`, known `48`, gap `20` / `24`):** `(b_L, b_R, b_U, b_D)` conservation relaxes multi-crate spatial collision inside Bard's $5\times 5$ aura, omitting the `3` column-6 `* -> #` petrifications, `4` extra `'A'` switches, and `13` repositioning steps in the `48`-key route.
- **`III-20` (`9` vs `soko` search `≥ 48`, floor `77`, known `84`, gap `68` / `75`):** The `84`-key route uses `A=23`, `W=26` (`13` ray swaps), `P=14`, `D=10`, `F=6`, `T=5`; capturing the remaining `68` keys requires coupling non-local Wizard 4-cycles with 12-Goblin simultaneous lethality.
- **`III-21` (`30` vs floor `270` / known `316`, gap `240` / `286`):** The `316`-key route uses `A=75`, `F=100`, `B=39` (`36` multi-entity aura moves), `D=37` (`10` `w2c`, `1` `c2w`), `P=29`, `T=27`, `W=9`; closing `30 -> 270` requires simultaneously coupling all `6` heroes, `8` crates, and `6` Goblins across the full `23×13` board.

---

## 4. Reproducible Verification Receipts

All checks below run directly from the shipped files and in `.github/workflows/s20e-sokoban-farkas-ci.yml` across Python `3.11`, `3.12`, and `3.13` (and locally on `3.14`):
- **4-Mode `-I` Isolation Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -I -B`):**
  - `--standalone --json` matches `sokoban_farkas_certificate.json` bit-for-bit:
    - `file_sha256`: `8a5d9c362edce7d6cdad3cff17ab4210180d702231c3b2c2bb91d027ef3dc1ba`
    - `payload_sha256`: `b18999064bac45b552abf6880b1dba065c858b1a076aa10cadd497db3ad82d47`
    - `canonical_sha256`: `5792be34b4fcc126816c6fd6d3ef8a97bffcca32ac075398d60362a1c1caf36f`
  - `--check sokoban_farkas_certificate.json --json` returns `valid: true` across all 4 modes.
  - `test_sokoban_farkas_r5.py` passes **`12/12 OK`** across all 4 modes (`0` warnings, `0` bare `assert`s), including `ENAMETOOLONG` parity across Python 3.11–3.14 (`_safe_is_symlink`) and `EMPTY_DEADLOCK_GOALS` rejection.
- **Zone-B Public-API & I/O Hardening:** Exact `type()` enforcement (`bool`, `int`/`str`/`Fraction`/`Path` subclasses rejected), `MAX_INT_BITS = 2048` / `MAX_INT_DIGITS = 616`, strict canonical rational strings, iterative `MAX_JSON_DEPTH = 64`, unpaired UTF-16 surrogate & non-ASCII hex rejection before `hmac.compare_digest`, raw-component + `PWD` symlink refusal with cross-version `ENAMETOOLONG` handling, and non-blocking `stat.S_ISREG` guard on both `--check` and `--write`.
