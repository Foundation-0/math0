# Track S20e: Coupled Multi-Entity Farkas LP Formulations & Deadlock Obstructions on Open Sokoban Frontier Rooms (`III-14`, `III-20`, `III-21`)

Self-contained pure-$\mathbb{Z}/\mathbb{Q}$ (`int` + `fractions.Fraction`, zero IEEE-754 floats, zero bare `assert`s, zero external dependencies) coupled action-class Farkas LP certifier, deadlock cut-set verifier, and concrete room replay harness for the three open *Heroes of Sokoban Part III* Frontier rooms (`sokoban_farkas_audit.py` implements separate exact-`Fraction` LP/cut verification over serialized JSON and imports `Part3Oracle`, `eval_iii*_coupled`, `verify_concrete_room_bound`, and builders from `sokoban_farkas_oracle.py` for concrete replay — it is not a zero-shared-code verifier).

- **Empirically Consistent Coupled Multi-Entity Potentials & Quotient Farkas LPs (`primal == dual` in $\mathbb{Q}$, conditional on unproven global quotient-homomorphism soundness):**
  - *Soundness scope:* `11/14` room quotients (`3/3` on `III-14`, `3/4` on `III-20`, `5/7` on `III-21`) are chain abstractions whose lengths equal the component outputs of `eval_iii*_coupled`, so `primal == dual` holds by construction on those chains (`III-21`'s `569`-vertex / `1,709`-edge concrete pre-release Druid maze and the `6`-state/`7`-state switch cycles are multi-state graphs). Whether `24 / 9 / 30` are globally valid lower bounds on `Part3Oracle` rests on the `eval_iii*_coupled` heuristics being sound quotient homomorphisms (stated as an open assumption, empirically validated with `0` Bellman drops on sampled transitions — not exhaustively proved).
  - **`III-14` (`15×7`):** `24` (`9 + 1 + 14`) vs. prior 1-box/1-hero LP baseline `21` (`+3`, `+14.3%`; stronger existing `ahrazzle/soko` PDB bounds are `≥ 34` on 14×7 and `≥ 38` on 15×7; global search floor `44`, known route `48`). Sample check: `296` sampled concrete edges (48-step route + 16 seeded random walks × 16 steps), `0` violations.
  - **`III-20` (`15×9`):** `9` (`1 + 1 + 3 + 4`, Wizard-swap-invariant occupancy frontier + 6-state switch cycle) vs. prior 1-box/1-hero LP baseline `3` (`+6`, `3.00×`; stronger existing `ahrazzle/soko` search bound is `≥ 48`; global search floor `77`, known route `84`). Sample check: `284` sampled concrete edges (84-step route + 16×16 seeded walks), `0` violations.
  - **`III-21` (`23×13`):** `30` (`1 + 1 + 1 + 2 + 6 + 18 + 1`, including the full-board `569`-vertex / `1,709`-edge concrete pre-release Druid maze Farkas dual + 7-state switch cycle) vs. prior 1-box/1-hero LP baseline `21` (`+9`, `+42.9%`; global search floor `270`, known route `316`). Sample check: `571` sampled concrete edges (316-step route + 16×16 seeded walks), `0` violations.
- **Fractional Cost-Partition Strong Duality Witness (`FRAC_SHARED`):** Strictly non-integral potentials $h_1 = 5/3$, $h_2 = 7/3$ under $(w_1, w_2) = (1/3, 2/3)$ with exact strong duality $5/3 + 7/3 = 4$.
- **Concrete Non-Separable Multi-Entity Deadlock Cut-Set Witnesses (`3/3`):** `III-14` (`43`-state closed reachable cut-set under Bard rigid-aura blow-off vs. finite `dist = 8` 1-crate projections), `III-20` (`5`-state closed Goblin-ring cut-set without Priest vs. `9`-step Priest-escort win `ARDARDLAR`), and `III-21` (`3`-state closed Wizard sealed-alcove cut-set without Druid), each serialized with an explicit unreachable winning-target vertex (`goals` non-empty, disjoint from the closed cut-set), plus negative `must_fail` control (`III-21_naive_unpartitioned_l1_sum`: `22` Bellman violations, `max_1step_drop = 9`).
- **Honest Scope (`N0`, `closes_global_frontier_optimality: false`, `global_homomorphism_soundness_proved: false`):** Does not claim global optimality closure or an exhaustive proof of heuristic consistency; residual gaps below global search floors (`20`, `68`, `240`) and stronger in-repo `soko` bounds are explicitly documented.

## Quick Verification

```bash
cd studies/track-s20e-sokoban-farkas

# 1. Zero-skip R5 test suite across isolated Python modes (Python 3.11, 3.12, 3.13, 3.14)
python3 -I -B test_sokoban_farkas_r5.py
python3 -I -O -B test_sokoban_farkas_r5.py
python3 -I -B -W error test_sokoban_farkas_r5.py
PYTHONHASHSEED=42 python3 -I -B test_sokoban_farkas_r5.py

# 2. Fail-closed certificate verification & standalone replay
python3 -I -B sokoban_farkas_audit.py --check sokoban_farkas_certificate.json --json
python3 -I -B sokoban_farkas_audit.py --standalone --json | cmp -s - sokoban_farkas_certificate.json
```

See [`SOKOBAN_FARKAS_AUDIT_REPORT.md`](SOKOBAN_FARKAS_AUDIT_REPORT.md) for the mathematical formulation, explicit soundness assumptions, per-room quotient decompositions, baseline comparison, and reproducible verification receipts.
