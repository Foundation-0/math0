# Replaying the bound

The proof extends the earlier certificate from two powers to four. The [verification receipt](verification.json) separates the local checks from the live board. The old fraction in the harness stays fixed so the historical strict comparison can be reproduced after the board changes. This baseline is superseded by [the full-basis proof](../full-basis/README.md); the historical receipt does not certify live admission.

## Inputs

| Component | Revision |
|---|---|
| Challenge templates, compact installer and checker configuration | [josusanmartin/riemann](https://github.com/josusanmartin/riemann/tree/060074a2ee10f9dfb315ebae05a6f9e5f8233fbc) |
| Original solution | [ajp88, 20 December 2026](https://github.com/josusanmartin/riemann/blob/c3d190257c51cb16e7b659b94cea0a9706a1e967/submissions/ajp88-rh-simple-or-double-second-order/proof/Solution.lean) |
| Zeta23 | `3635e74826a4c1fcece7d1cd2b6fa75e43a00510` |
| RH foundation | `72fead102f663d5c7a407964a13dc0cf9d977207` |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Lean 4.35.0 | `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| nanoda 0.4.32 | `0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929` |

## Run the checks

Use Linux x86-64 with user namespaces, Bash, Python 3.11+, curl, GNU coreutils, tar, zstd, flock, Bubblewrap and Elan. The compact archives total about 2.8 GB and expand to about 9 GB. Allow extra space for Lean, exports and temporary files. The full replay takes a local file lock. Set `LEAN_BUILD_LOCK` to share a lock across projects.

```bash
./run_checks.sh
elan toolchain install leanprover/lean4:v4.35.0
./verify.sh
```

For just the source, run `./prepare.sh`. It checks both downloads against SHA-256, expands all eleven sections as data and compares the archived matrix to `sources/gram.txt`. The table is from section 9, lines 2888 through 2921. The offline marked verifier checks its hash and includes the ordinary power of degree ten in the original position.

`assemble.py` retains the earlier notices and theory, omits unused binary table readers and appends `FourDetectors.lean` without its local import. The digest in `source.sha256` covers the resulting `Solution.lean`. To read the unpacked theory after preparation, see `.build/decoded/chunk9.txt` for `cor63` and `chunk10.txt` for the earlier certificate.

## What the checks establish

1. `Arithmetic.lean` uses Lean's core library. It proves the multiplicity inequality, the square identity, the rational normal equations and the cleared polynomial identity for an arbitrary row. The benchmark lemma takes an upper bound on the second moment as a hypothesis.

2. `replay.sh spec` builds the counting functions and the two exact constants. The reference stage uses the official statement template. Its placeholder bodies are confined to the reference. The candidate supplies all three proofs.

3. The single file uses `FourPowers.gram_eq`, `J3` and `J4` in the `Distinct67` namespace to evaluate the extra rows. An explicit inverse proves that the determinant is nonzero. The optimum feeds into `cor63`, then `record_of_bound` gives both intervals.

4. The initial compilation sees the interface `RiemannFoundation.alpogeRH`. The linked environment supplies its proof. The compiler can therefore list that interface assumption in its axiom report. Fresh Lean replay checks the compiled module with its imports. The final axiom list comes from the linked export. The export stage includes the foundation before the solution.

5. The pinned `check-export.sh` runs the matcher and both kernels on read-only exports. The matcher compares `riemannHypothesis`, `candidate_strict_improvement`, `candidate_critical_line_bound` and `candidate_critical_line_bound_cumulative`. nanoda rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`. Lean replays the same export independently.

## Independent calculations

The scripts use exact rationals. Each runs in isolated mode, with optimisation and with warnings treated as errors. Output must agree byte for byte across modes. The optional numerical quadrature in the distance table script uses mpmath and is outside these checks.

| File | Scope |
|---|---|
| `verify_farkas_simple_or_double.py` | Matching moment bounds and witnesses, Fourier trials, exact polynomial projections and quadratic optima. The plateau trial is conditional. |
| `verify_marked_extension.py` | The 17 single marked additions and the full 24 row system, conditional on the mixed responses. |
| `verify_zeta_bareiss_inertia.py` | Finite matrices checked by elimination and characteristic polynomials, including 729 small controls. |
| `verify_note_000201.py` | Rational interval for the rate at distance one quarter, four finite linear programs and two tables with the same retained moments. |

## Attribution

The generated source retains the Apache-2.0 notices of ajp88, Yi Liu and Kristian Muri Knausgård. The table excerpt comes from that source. The [repository licence](../../../LICENSE) includes the Apache terms. The challenge utilities and templates carry the [upstream MIT licence](../full-basis/sources/LICENSE-MIT.txt).
