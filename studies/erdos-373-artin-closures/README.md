# Erdős 373, Artin's primitive root conjecture and Pillai's conjecture, with their hypotheses discharged

**Status: Lean-checked on one machine, relative to public formal proofs by
other people that this study did not audit. No new mathematics, and not the
first closure of any of these statements.** Each result below is a
composition of two such proofs, or (Pillai) a restatement of one.

**All six statements had been closed before this study.** Erdős 373 and the
four Artin statements were closed in public six days earlier by the same kind
of composition, on top of OpenAI's Lean proofs of abc and of the extended
Riemann hypothesis; Erdős 373 also has a self-contained proof over
`lsernau/abc-lean` in an open pull request of this repository; and Pillai's
conjecture was already in this repository with a bound. See "Earlier
closures" and "Related work in this repository" below. A reviewer pointed
the first two out. This study did not find them.

What is left that this study adds: the same five statements obtained from a
second, separately written formal proof of abc and of the extended Riemann
hypothesis (the Alpöge–Sernau rewrite in place of OpenAI's library), and the
Formal Conjectures form of Pillai with a bound.

Authorship: written by an AI agent and checked by the Lean kernel. No person
has read the Lean line by line.

## What is proved

Formal Conjectures (commit `b160bce`) marks all six statements
`research open`. Two of them, `artin_primitive_roots.parts.i` and
`Catalan.pillais_conjecture`, are in its curated list `FC100OpenSet2`.

| Statement | Formal Conjectures name | Here |
|---|---|---|
| `n! = a₁! ⋯ a_k!` with `n − 1 > a₁ ≥ ⋯ ≥ a_k ≥ 2` has finitely many solutions | `Erdos373.erdos_373` | `Erdos373.erdos_373`, `PostAbc.fc_erdos_373` in `lean/Erdos373Closure.lean` |
| For an integer `a` that is not a square and not `−1`, the primes with primitive root `a` have a positive density among the primes | `artin_primitive_roots.parts.i` | `lean/ArtinClosure.lean`, same name; restated as `PostAbc.FCText.artin_parts_i` |
| For `a = a₀ b²` not a perfect power, `a₀` squarefree and `a₀ ≢ 1 (mod 4)`, that density is Artin's constant | `artin_primitive_roots.parts.ii` | same file; `PostAbc.FCText.artin_parts_ii` |
| For `a = b^m`, `m > 1` odd, `b` not a perfect power, squarefree part of `b` not `≡ 1 (mod 4)`: density is Artin's constant times the power correction factor | `artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one` | same file; `PostAbc.FCText.artin_power_not_modeq_one` |
| The same with squarefree part `≡ 1 (mod 4)`: one more factor, the entanglement factor | `artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one` | same file; `PostAbc.FCText.artin_power_modeq_one` |
| Pillai's conjecture: for positive `a`, `b`, `c`, the equation `a xⁿ − b yᵐ = c` has finitely many solutions with `x, y, m, n > 1` and `(m, n) ≠ (2, 2)` | `Catalan.pillais_conjecture` | `PostAbc.fc_pillais_conjecture_of_bound` in `lean/PillaiEffective.lean`, with every solution bounded by `exp(36 · 2^(2^149)) · (a·b·c)^42` (`PostAbc.fc_pillai_explicit`); the bound is the sibling study's theorem, see "Related work". Also `PostAbc.fc_pillais_conjecture` in `lean/PillaiClosure.lean`, by another route and without a bound |

Two supporting statements, in `lean/HooleyFromErh.lean`:

- `PostAbc.FC.hooleyHypothesis (a : ℤ) : HooleyHypothesis a`. Hooley's
  hypothesis (the Riemann hypothesis for the Dedekind zeta function of the
  splitting field of `X^k − a`, every squarefree `k`) holds for every `a`.
- `PostAbc.FC.extendedRiemannHypothesis (K : Type)`. The extended Riemann
  hypothesis in the Formal Conjectures wording, for number fields in the
  lowest universe.

Every theorem above depends on the axioms `propext`, `Classical.choice`,
`Quot.sound` and no others. `BUILD_RECEIPT.txt` has the output.

## Whose work this is

| Ingredient | Source | Licence |
|---|---|---|
| abc (`Theorems.abc_finite`), Pillai (`Theorems.pillai`) and the extended Riemann hypothesis (`Theorems.extendedRiemannHypothesis`) | [`lsernau/abc-lean`](https://github.com/lsernau/abc-lean) at `6b1a33c`, the readable rewrite of the December 2026 proofs | Apache-2.0 |
| Erdős 373 from abc (`Erdos373.erdos_373.variants.of_abc`) | [`markprizmic1-source/erdos373-abc-lean`](https://github.com/markprizmic1-source/erdos373-abc-lean) at `7645045`, by Mark Vladimir Prizmic; Palomar entry `PALOMAR-2026-12-10-000029`. Its README says an AI agent wrote the argument and the code | MIT |
| Hooley's theorem: the four Artin statements under `HooleyHypothesis a` | [`ChironTheCentaur/formal-conjectures-proofs`](https://github.com/ChironTheCentaur/formal-conjectures-proofs) at `4f4dc23`, by Skyler Niedzielski; Palomar entry `PALOMAR-2026-12-09-000042`. About 20,000 lines in 20 modules | Apache-2.0 |
| From upstream abc to the Formal Conjectures abc statement | the same six lines as `fc_abc` in `studies/abc-erdos-closures/lean/FCBridge.lean` of this repository, repeated so this package builds alone | |

What this study contains (see "Earlier closures" for what of it was done
before):

1. The two compositions (`Erdos373Closure.lean`, `ArtinClosure.lean`), and
   for Pillai a renaming: the upstream theorem `Theorems.pillai` is the same
   statement with the two exponent names swapped and the equation written
   without truncated subtraction (`PillaiClosure.lean`).
2. `HooleyHypothesis a` from the upstream theorem. The proof is three lines.
   The one thing that is not obvious: the number field structure on the
   splitting field is not a class instance, so the upstream theorem has to be
   restated with its two structure arguments explicit before Lean can read
   them off the goal. Without that, unification unfolds the splitting field
   and times out.
3. A port of the Hooley proof from Lean 4.35.0 to 4.36.0, the version the
   upstream proofs need: `lean/patches/hooley-lean-4.36.patch`, five changed
   lines in three files. All five are Mathlib renames or elaboration changes.
   No statement changes.
4. Statement checks. The definitions of Formal Conjectures (`Erdos373.S`,
   `ABC.radical`, `Set.HasDensity`, `Nat.squarefreePart`, Artin's constant and
   the two correction factors, `HooleyHypothesis`) are copied into these files
   from commit `b160bce`. The Erdős 373 set is compared by `rfl`. The four
   Artin statements are restated on the copies and Lean accepts each
   restatement as it stands.
## Earlier closures

Found by a reviewer (comment on pull request #211), then checked here by
reading the repositories and the pull request.

| Statement | Earlier closure | How |
|---|---|---|
| `Erdos373.erdos_373` | [`markprizmic1-source/erdos373-lean`](https://github.com/markprizmic1-source/erdos373-lean), first commit 13 December 2026, read at `9578942`, by Mark Vladimir Prizmic, MIT | the same "abc implies Erdős 373" package used here, composed with OpenAI's Lean proof of abc (`openai/math` at `0a7d702`, 585 modules included and ported to Lean 4.36.0) |
| `Erdos373.erdos_373` | pull request #224 of this repository (open; branch head `993f678`), `studies/erdos-782-373-939-52-superelliptic/Erdos373.lean` | a self-contained proof over `lsernau/abc-lean` at the same commit as here. It avoids the prime number theorem: Bertrand's postulate, a 2-adic valuation argument, abc for small gaps and a cubic identity for large ones. Its description says the Lean results are the author's claim and have not been reproduced; I have not built it either |
| the four `artin_primitive_roots` statements | [`markprizmic1-source/artin-lean`](https://github.com/markprizmic1-source/artin-lean), first commit 13 December 2026, read at `2d3fe54`, same author, MIT | Niedzielski's proof of Hooley's theorem, composed with OpenAI's Lean proof of the extended Riemann hypothesis. It proves `HooleyHypothesis a` for every `a` in the same way as item 2 above, and it ports the same three files of Niedzielski's package to Lean 4.36.0 as item 3 above |

So items 1 to 3 of the list above repeat, on a different underlying proof,
work that was public six days before. I did not build either earlier
repository.

What differs here, and it is the only reason to keep these files:

- **A second underlying proof.** The earlier closures rest on OpenAI's
  library (`OAI.NumberTheory.ABC.abc`,
  `OAI.NumberTheory.ERH.extended_riemann_hypothesis`). These rest on
  `Theorems.abc_finite` and `Theorems.extendedRiemannHypothesis` of
  `lsernau/abc-lean`, the rewrite of the Alpöge proofs. The two libraries
  were written separately. A statement closed over both does not depend on
  either one alone being right, to the extent that the two are independent,
  which nobody has measured.
- **Size of what must be compiled.** The earlier Artin repository compiles
  about 1,450 OpenAI modules ("a few hours on two cores", by its README).
  Here the upstream closure is 649 modules.
- Pull request #224 is the stronger result for Erdős 373 on this route: it
  needs neither the third-party package nor the prime number theorem. If it
  is merged and reproduced, `Erdos373Closure.lean` here is redundant.

## Related work in this repository

**Pillai's conjecture was already in this repository in a stronger form.**
This was found after the study was first written, when the default branch was
merged in. It should have been found before.

`weighted_pillai_explicit_bound` in `studies/effective-abc-bounds`
(`lean/HallPillai.lean`), carried into `studies/abc-improved`
(`lean/Effective/HallPillai.lean`), proves for positive `A`, `B`, for
`a, b, x, y ≥ 2` with `(x, y) ≠ (2, 2)` and for `c ≠ 0`:

    A·a^x − B·b^y = c   implies   max(A·a^x, B·b^y) ≤ exp(36 · 2^(2^149)) · (A·B·|c|)^42.

That is Pillai's conjecture with coefficients and with an explicit bound,
from upstream abc. The credit for it belongs to that study.

A better constant exists in pull request #268 (open):
`pillai_tijdeman_log_cutoff` there gives
`log(A x^p) ≤ 36 · 2^(2^110) + 42 log(A B K)` for `B y^q + K = A x^p`, with
`2^110` in place of `2^149`. `PillaiEffective.lean` uses the merged theorem
and so has `2^149`. When #268 is merged, the same few lines applied to its
theorem give the Formal Conjectures form with the smaller constant; I have
not done that, because it would make this file depend on an unmerged branch.

What this study has, in two files:

- `lean/PillaiEffective.lean` (added after the discovery) imports the sibling
  file in place and restates its theorem in the variables and truncated
  subtraction of `Catalan.pillais_conjecture`: `PostAbc.fc_pillai_explicit`
  bounds every solution by `exp(36 · 2^(2^149)) · (a·b·c)^42`, and
  `PostAbc.fc_pillais_conjecture_of_bound` derives the Formal Conjectures
  finiteness statement from that. This is the version to register: it carries
  a bound and its source is in this repository.
- `lean/PillaiClosure.lean` (the first version) reaches the same finiteness
  statement by restating upstream's `Theorems.pillai`. It has no bound. It is
  kept because it is a second, independent route to the same statement.

Erdős 373 and the four Artin statements have no counterpart in those studies
or elsewhere on the default branch at `b56aa33`.

## Limits

- **Only as strong as upstream.** This study did not audit
  `lsernau/abc-lean` or either conditional proof. If any of the three is
  wrong in a way the kernel cannot see (a mis-stated definition), so is this.
- **One local build.** Only `Erdos373Conditional.lean` is built in CI. The
  rest needs the upstream closures (649 modules) and was built once, on one
  machine. `leanchecker` passes on each of the five modules, but only with an
  unlimited stack; with the default stack it crashes on modules that import
  the upstream proofs.
- **The comparison with Formal Conjectures is against copied text.** Formal
  Conjectures itself is on Lean 4.34.1 and was not built here. A copying
  mistake of mine in a definition would not be caught by the kernel.
- **Not effective.** The Erdős 373 argument uses the prime number theorem in
  short intervals in an "eventually" form, so there is no bound on `n`.
  Hickerson's conjecture (`16! = 14! 5! 2!` is the largest solution) and
  Surányi's conjecture stay open. The Artin densities are limits with no rate.
- **The universe-polymorphic `ERH.extended_riemann_hypothesis` of Formal
  Conjectures is not closed here.** The upstream theorem is for `K : Type`.
  Splitting fields over `ℚ` live there, which is all Hooley's hypothesis
  needs.
- **Novelty: N0, and the search that preceded this study failed.** Two short
  web searches found no announcement of either composition. Both had been
  public for six days, in repositories by the author of a package this study
  depends on, and one of them is cited in that package's own successor. I
  did not look at that author's other repositories, at the Palomar registry
  beyond the two entries I was using, or at this repository's open pull
  requests. One search result reported a separate claimed unconditional proof
  of the infinitude part of Artin's conjecture, with a Lean formalisation,
  that does not go through the Riemann hypothesis; I did not read it.

## Reproduce

Lean 4.36.0, Mathlib `fc4f59e`.

    cd lean
    lake exe cache get
    lake build                        # Erdos373Conditional; about a minute after the cache
    lake build Erdos373Closure        # builds upstream Theorems.Abc first, about 28 minutes on 4 cores
    lake build HooleyFromErh          # adds upstream Theorems.Riemann, 52 more modules
    git -C .lake/packages/FormalConjecturesProofs apply ../../../patches/hooley-lean-4.36.patch
    lake build ArtinClosure           # builds the 20 modules of the Hooley proof
    lake build PillaiClosure          # adds upstream Theorems.PerfectPowers, 7 more modules
    lake build PillaiEffective        # reads ../../abc-improved/lean/Effective/HallPillai.lean in place
    ulimit -s unlimited
    lake env leanchecker ArtinClosure # and the other four, one at a time

After the patch Lake warns that the package has local changes. That is
expected.

CI (`.github/workflows/erdos-373-artin-closures-ci.yml`) runs the first two
commands, replays `Erdos373Conditional` with `leanchecker`, and checks the
digests and axiom lines. It compiles the `Erdos373Abc` package, which is
third-party code pinned by commit. I read that package for build-time code
execution (`#eval`, `run_cmd`, `initialize`, IO, `unsafe`, `extern`, custom
elaborators) and found none.

## What to do next

1. **Do not register these as closures.** The earlier repositories are
   already packaged for the Palomar registry (challenge file, solution file,
   comparator configuration) and have priority. What could be registered from
   here is the Pillai statement, and for the others at most a note that a
   second proof exists over a different library. For Pillai, register
   `PillaiEffective.lean`, not `PillaiClosure.lean`: it carries a bound.
2. **Upstream the port.** The patch is small and its author may want it.
3. **Close the universe gap** for `ERH.extended_riemann_hypothesis`: a number
   field is countable, so it has a copy in `Type`, and the Dedekind zeta
   function is invariant under ring isomorphism. I have not checked whether
   Mathlib already states the second fact.
4. **Sweep for the same pattern.** Any Formal Conjectures statement proved
   under abc, the Riemann hypothesis for Dirichlet L-functions, or the extended
   Riemann hypothesis is now one composition from closed. The Hooley
   repository alone lists more bundles conditional on the extended Riemann
   hypothesis. `studies/post-abc-frontier-atlas/FC_COMPOSITIONS.md` has the
   list this study started from.
5. **An effective Erdős 373** would need the explicit abc constant and an
   explicit short-interval prime theorem. With the present double-exponential
   constant the bound would be far beyond any search, so Hickerson's
   conjecture is not in reach this way.
