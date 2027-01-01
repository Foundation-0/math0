# Verification receipt and replay instructions

## Pinned toolchain and dependencies

| Dependency | Revision |
|---|---|
| Lean | `leanprover/lean4:v4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| `lsernau/abc-lean` (Lake package `Arithmetic`) | `6b1a33c1a32933e35fb9584b09ac00f74f4eea16` (**0 modified files**) |

## Recorded verification run (`x86_64-unknown-linux-gnu`)

1. **Strict compilation (`lean -DwarningAsError=true`):**
   - `DiscreteGumbelProjective.lean` (72 public theorems): **PASS** (0 errors, 0 warnings)
   - `Sub74ProjectiveAbc.lean` (32 public theorems): **PASS** (0 errors, 0 warnings)
   - `BelyiSyzygyAbcFusion.lean` (24 public theorems): **PASS** (0 errors, 0 warnings)
   - `Sub75ExactCertificateInit.lean` (11 public theorems, `Init`-only): **PASS** (0 errors, 0 warnings)
2. **Independent kernel replay (`leanchecker` v4.36.0):**
   - `leanchecker -v DiscreteGumbelProjective`: **PASS** (exit 0)
   - `leanchecker -v Sub74ProjectiveAbc`: **PASS** (exit 0)
   - `leanchecker -v BelyiSyzygyAbcFusion`: **PASS** (exit 0)
   - `leanchecker -v Sub75ExactCertificateInit`: **PASS** (exit 0)
   - `leanchecker --fresh Sub75ExactCertificateInit`: **PASS** (exit 0)
   - *(Note: `--fresh` on the three Mathlib/`abc-lean` modules replays the entire Mathlib + `abc-lean` transitive closure, exceeding 55 minutes single-core; `leanchecker -v` replays every declaration in each module directly against the pinned toolchain.)*
3. **Exhaustive axiom audit (`lean/CheckAxioms.lean`):**
   - `139/139` unique public theorems audited across all four modules.
   - Axiom union: `[propext, Classical.choice, Quot.sound]` (`0` non-standard axioms).
4. **Forbidden-construct scan (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`):**
   - `0` hits across all code lines of all four theorem-bearing Lean files.
5. **Exact-$\mathbb{Q}$ Python oracle (`scripts/verify_sub75_projective_abc.py`):**
   - Self-audit: `ast_asserts=0`, `float_refs=0`.
   - Byte-identical stdout across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`:
     - Stdout SHA-256: `93dd319e3418214e039387769d7ee4ed4394fbb84f22fc0d0483e1d69a73e695`
   - Verified checks: six-block Gumbel certificate (`slope=11799/1600`, `lhs=40121/12500`, `rhs=256863/80000`, `margin_B=443/400000`, `margin_A=443/125`), all 8 point witnesses (`E(0)=68` through `E(42)=390`), 401 universal `B_exp` certificates, 50,001 linear envelope comparisons (`59n/8+108`, `37n/5+92`, `15n/2+85`), all 6 Belyi–Syzygy Diophantine cutoffs, `Q_syz = 1` boundary sharpness controls, and the $O(m^2)$ stock-threshold exponent identity.

## Post-review revision note

After review, only docstrings/comments in `lean/Sub74ProjectiveAbc.lean` and `lean/BelyiSyzygyAbcFusion.lean` changed (relabelling conditional results); no declaration or proof term was touched. The Lean steps above were recorded on the pre-revision files; the revision environment had no Lean toolchain, so they were **not re-run locally** and are re-checked by the new CI workflow `.github/workflows/sub-7-5-rational-abc-ci.yml`. The Python oracle was re-run (stdout SHA-256 unchanged). `scripts/check-package.sh` now includes the strict compile; the exact commands are `lake env lean -DwarningAsError=true lean/<Module>.lean` for each of the four modules.

## SHA-256 checksums

```text
c46cf41ec9aa1d8322100c87dee5afc5e79f46ac7adac67905c5bf721278992d  lean/DiscreteGumbelProjective.lean
f7195cc59436ff9451ea6c59c2c4bd0308bcf46a5c2d8446f703a4143b723d6e  lean/Sub74ProjectiveAbc.lean
a9a329ce65802fe15207445ab828fde229fbdaebda7a61e1b7f596442275c854  lean/BelyiSyzygyAbcFusion.lean
0798497d2e717223bf1ed560f4e6a37f11044ce43c9a05ae988a0b3bfac388c1  lean/Sub75ExactCertificateInit.lean
da0796f4fc440a6b514c71c946547c7616e8954305806075cacaafa04ab3df35  lean/CheckAxioms.lean
1fe9f5c506c57974b7ee419956de9f54e51a21349e8cfd4e5b4601cd4497e5de  scripts/verify_sub75_projective_abc.py
```

## Replay commands

```sh
lake exe cache get
bash scripts/check-package.sh
```
