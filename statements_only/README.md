# statements_only

Forty-one Lean 4 files that state theorems about number theory and arithmetic
geometry, uploaded unchanged from a release by Levent Alpöge.

## Provenance

- Author: Levent Alpöge.
- Date: 7 December, as stated in #98 (which audits these files and cites them
  as "Alpöge, 7 December"). The year is not recorded in the files.
- Source archive: `https://alpo.ge/statements_only.tar.gz`
- SHA-256 of the archive: `8320c39d8c43ba74d4ba5d3b2e3bb87a6340764d1c2e5d923d3f99f848636796`
- The 41 `.lean` files here are byte-identical to the archive members. Do not
  edit them: #98 pins their contents and links to exact line numbers at
  commit `2e8a9f6a9c2e280b448530402d148d9451bfcdba`.

## What these files are

Every file is an unproved statement. Each ends in
`theorem statement : Statement := sorry`, and `sorry` is an open proof slot.

Nothing here proves any claim quoted in the description of the pull request
that added them (abc, effective Roth, effective Mordell, Vojta, Zilber-Pink,
the Extended Riemann Hypothesis, Artin, Dedekind or their corollaries). The
files state definitions and targets only. Whether a statement is the intended
one, or is provable, is not checked here.

## What is checked

`statements_only/` is a Lake package (`lakefile.toml`, `lean-toolchain`,
`lake-manifest.json`) pinned to Lean v4.36.0 and Mathlib v4.36.0 (commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), the same pins as the
`erdos-open-progress` study. The workflow
`.github/workflows/statements-only-ci.yml` runs on any change under
`statements_only/`. It fetches Mathlib's prebuilt cache and runs `lake build`,
which elaborates all 41 files. Any error fails the job.

Result of a local build with these pins: all 41 files elaborate. The only
diagnostics are one `declaration uses sorry` warning per file (41 in total),
a Lake note that `import Mathlib` predates Lean's module system (40 files),
and one linter note about a repeated namespace in `PolynomialValues.lean`. The
workflow fails on any other warning or error.

## What is not checked

Elaborating a statement only shows that it is well formed. It does not show
that the statement says what its name suggests, or that it is true. No proof is
checked here, because there are none.

## Licence

Decision of the repository owner, 2026-12-19: the 41 `.lean` files are the
author's public release at `https://alpo.ge/statements_only.tar.gz` (SHA-256
above). They are redistributed here unchanged and with attribution to Levent
Alpöge, by decision of the repository owner.

The repository's Apache-2.0 licence does not apply to these 41 files. They
remain the author's work, under whatever terms the author's release carries.
The author has not been recorded here as granting Apache-2.0 or any other
named licence, and no written permission from the author is claimed.

The release states no terms that we could find. The files carry no licence or
copyright header, and the author's home page (`https://alpo.ge`, checked
2026-12-19) does not mention a licence for them. Anyone reusing the files
beyond reading them should ask the author.

The files added next to them (`lakefile.toml`, `lean-toolchain`,
`lake-manifest.json`, `.gitignore`) and the workflow are new work in this
repository.
