# Erdős 373, Artin's primitive root conjecture and Pillai's conjecture, with their hypotheses discharged

**Status: Lean-checked on one machine, relative to public formal proofs by
other people that this study did not audit. No new mathematics.** Each result
below is a composition of two such proofs, or (Pillai) a restatement of one.
What is new is that the compositions exist, compile, and are checked against
the Formal Conjectures wording. For Pillai less than that is new: a stronger
theorem was already in this repository, and this study only puts it in the
Formal Conjectures form (see "Related work in this repository" below).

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

What this study adds:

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
- **Novelty: N0.** Two short web searches found no announcement of either
  composition. That is not a prior-art search. One search result reported a
  separate claimed unconditional proof of the infinitude part of Artin's
  conjecture, with a Lean formalisation, that does not go through the Riemann
  hypothesis; I did not read it.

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

1. **Register the compositions.** Formal Conjectures accepts a `formal_proof`
   link for a solved statement. A Palomar-style package (challenge file,
   solution file, comparator configuration) for these six statements would
   let the open labels be changed upstream. For Pillai, register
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
