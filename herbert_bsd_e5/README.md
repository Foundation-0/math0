# herbert_bsd_e5

Standalone Lean 4.37.1 formalisation and independent exact verification of the
finite and conditional claims in Roy D. Herbert's benchmark *Continuity and the
Birch-Swinnerton-Dyer Problem* (Zenodo record 25838980, 31 December 2026,
https://zenodo.org/records/25838980) for the congruent-number elliptic curve
E_5: y^2 = x^3 - 25x.

## Files

| File | Role |
|---|---|
| `HerbertBSDBenchmarkE5.lean` | Standalone Lean module (`import Init` only), 213 explicit theorem declarations |
| `verify_herbert_bsd_e5.py` | Independent exact Python verifier (integer and `Fraction` arithmetic, no shared code with Lean) |
| `ANALYSIS_AND_ROADMAP.md` | Scope, audit findings, obstructions and formalisation roadmap |
| `SHA256SUMS.txt` | SHA-256 manifest for the files in this folder |

## What the Lean module proves

The kernel checks exact algebra, finite saturation computations and rational
bounds: the three candidate abscissae {-4, 25/4, -5/9} with the 53-digit M_3
exclusion, the 2-isogeny descent arithmetic, the local quartic obstructions at
p = 3 mod 8 and p = 5 mod 8, the Mellin bracket inequalities, the Schatten
threshold test and the conditional coefficient ratio 0 < L'/C_arith < 981/280.

Rank, classical Sha finiteness (Gross-Zagier-Kolyvagin, Cassels-Tate) and the
strong BSD coefficient identity remain explicit named hypotheses. The global
arithmetic operator and the continuity-first derivation remain open. See
`ANALYSIS_AND_ROADMAP.md` for the full scope statement.

## Verification status

- 213 explicit theorem declarations; 15 are axiom-free, and the others depend
  only on subsets of `propext`, `Classical.choice` and `Quot.sound`.

- `lean -o` returns 0 with no warnings or errors; `leanchecker --fresh`
  replays the module from a fresh kernel environment and returns 0.

- The Python verifier returns 0 in all three isolated modes listed below,
  with byte-identical output.

## Reproduction

```sh
lean -o HerbertBSDBenchmarkE5.olean HerbertBSDBenchmarkE5.lean
LEAN_PATH=. leanchecker --fresh HerbertBSDBenchmarkE5
python3 -I -B verify_herbert_bsd_e5.py
python3 -I -O -B verify_herbert_bsd_e5.py
python3 -I -B -W error verify_herbert_bsd_e5.py
sha256sum -c SHA256SUMS.txt
```
