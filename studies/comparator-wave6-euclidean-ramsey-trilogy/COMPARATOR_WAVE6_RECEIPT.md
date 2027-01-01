# Euclidean Ramsey verification receipt

Three mathematical proofs cover the transitive subset, quadratic row and circle statements.
Lean 4 blueprints are `uncompiled_source`. No compilation is claimed.
Both exact finite verifiers passed in the workspace and alone in fresh directories.
Each used `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`.
Per script, stdout was byte-identical with exit 0, stderr 0 B and PYCACHE=0.
Both optional `--check-refs` runs passed. Default runs need no source checkout.

| Script | Stdout bytes | Stdout SHA-256 |
|---|---:|---|
| `verify_comparator_wave6.py` | 623 | `6b999f623628f79cc8295b7e67e952093d61ee403847ad7559ccf6ba21f0b97a` |
| `verify_comparator_wave6_independent.py` | 964 | `53e17f57c1b24dcbac2b884cb322e4207f9e207492ab927684d0763771ee25a7` |

Run `sha256sum -c SHA256SUMS.txt` from this directory to verify all six artifacts.
