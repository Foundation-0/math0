# Bunkbed Counterexample Minimization and Ungluing Law

Exact, pure-stdlib verification study for the **bunkbed conjecture** (percolation):
for the bunkbed graph `G x K_2` with independent edge percolation, is
`P(s0 ~ t0) >= P(s0 ~ t1)` always true?

This study establishes new strict **edge-count, gap-width, and non-isomorphic basin
records** for bunkbed counterexamples at `V = 54`, `V = 55`, and `V = 22`, an exact
uniform `p = 1/2` **multigraph compression to `V = 38`**, and an exact
**Post-Clique `K_{2+d}` Ungluing Law** explaining why hub-cloning stalls at `V = 55`
in simple graphs — together with sharp structural obstruction bounds pinning the
simple-graph minima at `V = 54` (uniform `p`) and `V = 22` (asymmetric `(p_1, p_2)`).

## Contents

- `verify_bunkbed_minimization.py` — standalone pure-stdlib ( `fractions` / `hashlib` /
  `json` / `sys` ) exact verifier. Zero float literals, zero `float()` calls, zero bare
  `assert` statements (AST-verified). All probability gaps are computed in exact
  `Fraction` arithmetic by two independent zero-shared-code DP oracles, cross-checked
  against a ground-truth `2^|E|` brute-force enumeration oracle on small graphs.
- `REPORT.md` — full discovery map: exact graph encodings, record champions with exact
  `Fraction` gaps and criticality counts, the ungluing law, and exhaustive obstruction
  bounds.

## Running the verifier

```bash
python3 -I -B verify_bunkbed_minimization.py          # normal mode
python3 -I -O -B verify_bunkbed_minimization.py        # optimized mode
python3 -I -B -W error verify_bunkbed_minimization.py  # warnings-as-errors mode
```

All three modes produce byte-identical stdout (SHA-256
`a700500d30ad9f416b59b89ab2bde9ed1639880cfa189065e73fa7dfbbd08c87`), empty stderr,
and exit code 0 only when all 6 checks (C01..C06) and all 7 adversarial traps
(T1..T7) pass. Current status: **6/6 PASS, 7/7 TRAPS**.

## Headline results

| Record | Statement |
|---|---|
| `H_54_E129` | Simple graph, `V=54, E=129 < 130` at uniform `p=52/100`; 100% edge-critical and vertex-critical |
| `H_54_Wide` | Simple graph, `V=54` at `p=1/2` with `1.73x` wider gap than baseline; window `[492,545]/1000` |
| `H_54_B2` / `H_54_B2_130` | Provably non-isomorphic `D_2` ring-cut Basin-2 champions at `V=54` (`p=1/2` and `p=51/100`) |
| `H_55_MinE` | Simple graph, `V=55, E=128 < 130` at `p=1/2` with `16.86x` gap; 100% edge/vertex-critical |
| `H_22_B2_45` | Asymmetric champion `V=22, E=45` at `(1/1000, 999/1000)` — 6 fewer vertices than the Gladkov-Pak-Zimin `V=28` weighted record |
| `M_38_k4` | Multigraph compression to `V=38` at uniform `p=1/2` (explicitly separated from simple graphs) |
| Ungluing Law | Exact Post-Clique `K_{2+d}` identity: `d=0..3` (`V=51..54`) strictly POSITIVE, `d=4` (`K_6`, `V=55`) NEGATIVE — explains the simple-graph `V=54` wall |
| Obstructions | Cut-Post Symmetry (`gap == 0`), hypergraph `L >= 6`, `m=4,5` Fan `G_3`/`G_4` unique max `R`, exhaustive search bounds (`13,456` bounded / `38,896` unbounded `V=21` configs + `232` `V=53` neighbors, `0` hits) |

See `REPORT.md` for exact witnesses, vertex/edge specifications, and dual-oracle
verification details.
