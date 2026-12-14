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

## What is not checked

The files sit outside any Lake package, import Mathlib (one file imports
individual modules) with no pinned Mathlib revision or toolchain, and no CI
job compiles them. They are not known to typecheck in this repository.

## Licence

Redistribution permission is unconfirmed. This repository is Apache-2.0, and
that licence does not apply to these files by default. The files cannot be
treated as Apache-2.0 until the owner confirms in writing that the author
permits redistribution and under which terms. That decision is pending the
owner (the pull request carries the `needs decision` label).
