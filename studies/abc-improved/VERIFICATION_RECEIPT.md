# Verification receipt and replay instructions

## Pins

| Dependency | Revision |
|---|---|
| Lean | `leanprover/lean4:v4.36.0` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| lsernau/abc-lean (Lake name `Arithmetic`) | `6b1a33c1a32933e35fb9584b09ac00f74f4eea16` |

## What is checked

- **Sharp:** `Defs`, `GluedSystem`, `OnLine`, `Pullback`, `Range`,
  `Vanishing`, `Count`, `Rational`, `Slope`, `Comparison`, `Tuned`,
  `StableLevel`, `PlainCount` under `AbcImproved.*`. This target still imports pinned upstream
  infrastructure. It does not replay the separate upstream `Theorems.Abc`
  endpoint for the Effective library.
- **Conditional consequences:** `Wave4ABC`, `Wave4Block`,
  `ErdosPowerfulFromAbc`, `ErdosPowerfulBlocksFromAbc` under `Consequences.*`.
- **Outside this workflow:** `Effective.WieferichCount`,
  `Effective.HallPillai`, `Effective.BrocardBound`. They depend on the
  upstream abc endpoint and use its original constant. The README records
  the author's earlier local report, not a run of this workflow.

The path-scoped **Verify abc-improved package** workflow runs both targets.
Each job logs the toolchain and resolved upstream pin, builds the target,
replays the listed modules with `leanchecker -v`, and prints the axiom
lists for the exact names in `scripts/Audit-*.lean`. It rejects any axiom
outside `propext`, `Classical.choice`, and `Quot.sound`, and rejects a
missing or duplicate report. See the GitHub job log for the actual order and
subset for each theorem. This document does not substitute for a completed
run on the current commit.

```sh
lake exe cache get
bash scripts/check-package.sh sharp
bash scripts/check-package.sh consequences
```

The two existing Python scripts check exact coefficient arithmetic separately.

## Local checkpoint

On macOS arm64, Lean 4.36.0 built the four conditional modules. The first
two module kernel replays completed; the interactive runner stopped the
remaining replay and the concurrent sharp build before completion. The
separately invoked conditional audit printed the following eight reports;
the complete target runs are for CI to confirm.

```text
'Wave4.gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave4.block_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos936.erdos_936.variants.two_pow_add_one_of_abc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos936.erdos_936.variants.two_pow_sub_one_of_abc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos936.erdos_936.variants.factorial_add_one_of_abc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos936.erdos_936.variants.factorial_sub_one_of_abc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos367.erdos_367.variants.higher_full_parts_abc_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos367.erdos_367.variants.parts_i_of_abc' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Local checkpoint: sharp target with `Tuned`

On Linux x86_64, Lean 4.36.0 (commit `611c117`), with upstream resolved to
`6b1a33c1a32933e35fb9584b09ac00f74f4eea16`, `bash scripts/check-package.sh sharp`
ran to completion with exit status 0 on the tree that adds
`lean/AbcImproved/Tuned.lean`: `lake build AbcImprovedSharp` completed
(19,449 jobs), `leanchecker -v` replayed all eleven listed modules, and the
audit printed the four reports below. The Effective library was not run in
that session. The path-scoped workflow was disabled in the repository's
Actions settings at the time, so no CI run accompanies this checkpoint.

```text
'Abc.abc_explicit_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'AbcImproved.abc_sharp_strictly_better_than_upstream' depends on axioms: [propext, Classical.choice, Quot.sound]
'Abc.Tuned.abc_explicit_tuned' depends on axioms: [propext, Classical.choice, Quot.sound]
'Abc.Tuned.abc_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

In the same session `bash scripts/check-package.sh consequences` also exited
0 with the eight reports listed above, and
`scripts/verify_tuned_certificates.py` printed `PASS` under `python3 -I -B`,
`-I -O -B` and `-I -B -W error`. That script contains no bare `assert`. It
checks the claims about the table that Lean does not state: least exponent
per row, best row in the box `d ≤ 96`, `b ≤ 256`, and the floor `75` at
`n = 0`.

`Tuned.lean` also pins the last two reports with `#guard_msgs`, so the build
itself fails if either changes. As a negative control, a copy of the file with
all thirteen entries of `Abc.Tuned.exponent` lowered by one failed to build,
with one unsolved goal in each of the thirteen table rows.

## Local checkpoint: sharp target with `Tuned` review changes and `StableLevel`

Same machine, toolchain and upstream commit as above. On the tree that adds
`Abc.Tuned.endpoint_certificate`, the non-vacuity example for
`abc_quadratic` and `lean/AbcImproved/StableLevel.lean`,
`bash scripts/check-package.sh sharp` again exited 0:
`lake build AbcImprovedSharp` completed (19,451 jobs), `leanchecker -v`
replayed all twelve listed modules, and the audit printed eight reports, the
four above and these:

```text
'Abc.Tuned.endpoint_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Abc.StableLevel.IsStable.levelWeight_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Abc.StableLevel.isStable_levelWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
'Abc.StableLevel.IsStable.gibbsMeanWeight_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`scripts/verify_tuned_certificates.py` and `scripts/verify_stable_level.py`
printed `PASS` under `python3 -I -B`, `-I -O -B` and `-I -B -W error`. The
second computes the Witt sum and product polynomials over the integers for
`(p, n) = (2, 4), (3, 3), (5, 2)` and checks which levels they keep; two
mutations of it (a bound lowered by one, and the superadditivity test
dropped) were both detected. The consequences target and the Effective
library were not rerun on this tree; neither imports the changed modules.
The workflow was still disabled, so again no CI run accompanies this
checkpoint.

## Local checkpoint: `scripts/verify_auxiliary_rank.py`

No Lean file changed after the previous checkpoint, so no build was rerun.
`python3 -I -B scripts/verify_auxiliary_rank.py` printed `PASS` (about 90 s
on the session container), and so did `-I -O -B` and `-I -B -W error`. The
run with `--extended` (the larger `m = 2` cases, several minutes and about
1 GB) also printed `PASS`. Six mutations of the script were each detected by
one of its checks; the unmutated control passed.

The run with `--grid-laws` (added after that checkpoint; about a minute more)
printed `PASS`. The mutation tests were not repeated for the checks it adds.

The script uses the Python standard library only. Its `m = 1` table rests on
a monomial description of the conditions at the centre `0`, which the script
compares with the symbolic computation for `p ≤ 7` and `D ≤ 5`; for larger
parameters the description is used without that comparison. The arithmetic
of a certificate with `m = 1` that the script prints is not backed by a Lean
proof.

## Local checkpoint: sharp target with `PlainCount`

Run on the session container (Linux x86_64, Lean 4.36.0, upstream at
`6b1a33c`), in a built copy of the package with the files of this commit.

- `bash scripts/check-package.sh sharp` exited 0. `lake build
  AbcImprovedSharp` completed (19,455 jobs). `leanchecker -v` replayed all
  thirteen modules, including `AbcImproved.PlainCount`. The audit printed
  eleven reports, each `[propext, Classical.choice, Quot.sound]`; the three new
  ones are `Abc.PlainCount.exists_plain`,
  `Abc.PlainCount.exists_imitatesDifferential` and
  `Abc.PlainCount.abc_quadratic`.
- `PlainCount.lean` pins the axioms of `sharp_rat_two` and `abc_quadratic`
  with `#guard_msgs`. It contains no `sorry`, `admit`, `axiom`,
  `native_decide`, `unsafe` or `set_option`.
- Controls on `Abc.PlainCount.sharp_rat_two_of_certificate`: the call with
  `(r, n, e) = (1682, 17, 59)` elaborates; the calls with `e = 58`, with
  `r = 1681` and with `n = 16` each fail with an unsolved goal `False` at the
  matching side condition.
- `python3 -I -B scripts/verify_auxiliary_rank.py` printed `PASS` (about
  100 s) with the new checks of the count: `600 p + 30` unknowns against
  `2 · 300 p` conditions at `(24, 11)`, the closed form of the difference for
  `D ≤ 12`, and no inner exponent below `59` among the 3846 admissible pairs
  with `D < 400`.

Not rerun for this checkpoint: `scripts/check-package.sh consequences` (it
does not import the changed modules), the Effective library, and the
`--extended` and `--grid-laws` runs of the rank script.

Limits. The statement is for exponent `2` only. That `59` is the least value
this count allows is checked by the Python script for `D < 400`, not proved in
Lean. Two lemmas of `PlainCount.lean` are copied from upstream
`New/Vojta/Abc/SlopeTwo.lean`; the copy was compared with the upstream text
and differs only in two added docstring lines.
