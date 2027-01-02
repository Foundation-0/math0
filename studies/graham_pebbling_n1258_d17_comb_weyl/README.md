# Graham Pebbling Identical-Factor Counterexamples: N = 1,258 / D = 17, with Repaired Comb, Covariance and Weyl Theorems

This study ships an independently audited pure-math breakthrough on **Graham's graph-pebbling conjecture** for identical factors `J square J`, together with repaired exact-`Q` companion theorems on modular comb aliasing, finite-hint covariance, and degree-6 exceptional Weyl invariants. Every finite claim is machine-checked by a standalone, zero-float, standard-library-only verifier; every universal argument is proved in the accompanying report.

## Certified counterexamples (identical factors)

| Witness | `F` | `L` | `D` | `N` | Passes Paper B's original size test `N^2 < 2^{L-1}` | `pi(J)` | Lower bound for `pi(J square J)` |
|---|---:|---:|---:|---:|:---:|---:|---:|
| Dyadic profile | 292 | 27 | 53 | 8,036 | yes | `2^53` | `2^106 + 1` |
| Alternative profile | 140 | 25 | 49 | 3,770 | yes | `2^49` | `2^98 + 1` |
| Dyadic profile, short lift | 292 | 10 | 19 | 2,783 | no (direct routing proof, report section 3) | `2^19` | `2^38 + 1` |
| Alternative profile, short lift | 140 | 9 | **17** | **1,258** | no (direct routing proof, report section 3) | `2^17` | `2^34 + 1` |

- **`N = 1,258`, `D = 17`** is a **463.9-billion-fold vertex reduction** from the `N = 583,573,301,090,804`, `D = 199` incidence-square witness of Paper B (Hexagon 2612.13110v1, Theorem 1.4), with a `2^182`-fold pebbling-number reduction (`pi(J) = 2^17` versus `2^199`; square lower bound `2^34 + 1` versus `2^398 + 2`). It is proved by the direct routing argument in section 3 of the report, which uses no concentration bound.
- **`N = 3,770`, `D = 49` (`F = 140`)** and **`N = 8,036`, `D = 53` (`F = 292`)** satisfy Paper B's original size criterion `N^2 < 2^{L-1}` directly: 154.8-billion-fold and 72.6-billion-fold vertex reductions respectively.
- **Exact `m <= 15` impossibility theorem:** positive excess in Paper B's Theorem 1.1 is impossible for at most 15 active arms, even without symmetry (four-block prefix argument, report section 2). Seventeen total arms are necessary.

## Repaired companion theorems (exact `Q`, honest scope)

- **Modular comb:** the aligned continuous identity `P(agree) = 1/2 + g^2/(2SS')` and the discrete-block polynomial hold exactly; the inference of a unique wave count from support alone and any common deterministic linear delay fitting the plots are **falsified** (report section 4).
- **Finite-hint covariance:** both dip curves hold exactly as finite conditioning identities; three memories are minimal for a matched dip in this instance (report section 5).
- **Exceptional Weyl invariants:** exact rational dimension bounds `E_6: (0,1,0,1,1,2)`, `E_7: (0,1,0,1,0,2)`, `E_8: (0,1,0,1,0,1,0,2)` from degree one, with unique vanishing sextics up to scalar; the proposed `n = 4` geometric resolution remains **partial** (report section 6).

All falsification and partial-scope notes from the audit are preserved in full in [PROOF_AND_AUDIT_REPORT.md](PROOF_AND_AUDIT_REPORT.md). No Lean replay or formal certification of these new instantiations is claimed.

## Files

- `PROOF_AND_AUDIT_REPORT.md` — standalone mathematical publication copy of the independent audit: all proofs, tables, and honest scope notes.
- `verify_graham_pebbling_n1258_d17.py` — standalone verifier (Python 3.10+, standard library only, zero float literals, zero bare `assert` statements; all checks raise `ValueError` via an explicit `require`).
- `audited_results.json` — canonical exact results produced by the verifier.

## Replay (3 modes)

From this directory:

```bash
python3 -I -B verify_graham_pebbling_n1258_d17.py
python3 -I -O -B verify_graham_pebbling_n1258_d17.py
python3 -I -B -W error verify_graham_pebbling_n1258_d17.py
```

All three modes must exit `0`, emit `0` bytes on stderr, and produce **byte-identical stdout** (deterministic JSON, `sort_keys=True`). The stdout of any mode can be compared against `audited_results.json`:

```bash
python3 -I -B verify_graham_pebbling_n1258_d17.py | diff - audited_results.json && echo MATCH
```

The verifier prints JSON to stdout only; it reads and writes no files.
