# What is reachable now? A frontier atlas after the December 2026 proofs

Open · 19 December 2026 · AI-assisted; no human has reviewed this study yet.

Between 20 November and 18 December 2026 the Riemann hypothesis, its extensions
to Dirichlet, Dedekind and Artin L-functions, the abc conjecture with an
explicit constant, effective Roth, Subspace, Mordell and Siegel theorems,
Vojta's conjecture for points of bounded degree, Bombieri–Lang, Zilber–Pink and
several dozen consequences were proved in Lean and independently replayed. This
study asks one question: which other theorems, solutions and discoveries are we
now more likely to reach, and how should we go after them?

It contains a map, a set of strategies, and three things that are more than a
map.

## What is in this directory

| File | What it is | How it is checked |
|---|---|---|
| `STRATEGIES.md` | Nine attack plans, ordered by expected value, each with a first step and a kill test | reading; inputs are source claims |
| `ATLAS.md` | Tiered list of about 60 targets: compose two formal proofs (Tier 0), published theorems whose hypothesis is now proved (Tier 1), new short corollaries (Tier 2), programmes (Tier 3) | per-row provenance tags; rows tagged `recall` are from memory |
| `CURVES_SHORT_CERTIFICATES.md` | Hilbert's tenth problem in two variables is decidable; integer points on curves have polynomial bit-length; NP membership and NP-hardness statements | written proof relative to `Theorems.siegel_effective` and `Theorems.mordell_effective`; not machine-checked |
| `PRIZE_LADDER.md`, `ladder.py`, `CERT.json` | How small the abc constant must be to settle Waring's `g(k)`, Brocard's problem, and (as calibration) Fermat, against published search limits | exact integer arithmetic, 17 checks, three interpreter modes, certificate compared byte for byte |
| `lean/MahlerWaring.lean`, `lean/MahlerWaring.build.log` | Waring's ideal value `g(k) = 2^k + ⌊(3/2)^k⌋ − 2` condition holds for every `k ≥ 2^(2^113 + 6)`, from abc in the exact shape of the upstream theorem | Lean 4.36.0 with Mathlib `fc4f59e`; axioms `propext`, `Classical.choice`, `Quot.sound`; abc is a hypothesis, see below |
| `LEDGER.md` | Pinned sources, the toolbox by theorem name, and everything already taken by the release, by this repository's open studies, and by `openai/math` | read from the sources; nothing rebuilt |
| `portals.json` | The 16 main targets in the `aletheia.frontier_portal.v1` schema | strict JSON |

## The three findings

**1. Two-variable Diophantine equations are decidable, and more.** The
release's effective Siegel theorem bounds the logarithm of an integer point on
a curve with `2g + n > 2` by `(225 δ³)^(2·10⁸) H + (225 δ³)^(10¹⁵)`: polynomial
in the degree, linear in the coefficient height. Together with the classical
genus-0 algorithms this decides Hilbert's tenth problem in two variables, which
the literature lists as open pending exactly such a theorem. The polynomial
shape gives more than decidability: when a curve has finitely many integer
points they all have polynomial bit-length, so existence of an integer point is
in NP for every curve whose components have `2g + n > 2`, and the two-variable
problem over the natural numbers is NP-hard by Manders and Adleman. The same
reading of effective Mordell makes "is there a rational point" an NP question
for curves of genus at least 2 and leaves genus 1 as the only undecided case in
two variables over `ℚ`. I did not find these statements in the release, in its
verification notes, or in `openai/math`.

**2. Waring's problem has an explicit endpoint.** Mahler's 1957 theorem, that
the ideal value of `g(k)` fails for at most finitely many `k`, came with no
bound. The upstream formalisation is likewise qualitative. From the explicit
abc inequality at exponent 4/3 the bound is `k < 2^(2^113 + 6)`; this is proved
in Lean here with abc as a hypothesis of the upstream shape. The prize ladder
then quantifies the gap to a complete solution: the verification of Kubina and
Wunderlich reaches `k = 471,600,000`, which an abc constant of at most
11,819,467 bits would meet, against `2^(2^113)` bits available.

**3. The hypothesis-flavour harvest is large and mostly unharvested.** Checked
against the literature today: the generalized Fermat equation `x² + y³ = z¹¹`
(Freitas, Naskręcki, Stoll) needed GRH only for class groups of five number
fields and is now solved outright; every class-group computation certified by
Bach's bound is unconditional; the Elkies curve very likely has rank exactly
28. Artin's primitive root conjecture needs one line once two existing formal
proofs are built together. `ATLAS.md` lists about forty more, and names the
results that are *not* unlocked because they need GRH for modular L-functions.

## How strong is any of this

Everything that cites a theorem of `lsernau/abc-lean` is exactly as strong as
that theorem at commit `6b1a33c`. This study does not change, audit, or
independently verify it. The release's own caveats apply: hand-written
definitions for general type, Faltings height and Shimura varieties; partial
coverage of 15 of the 41 announced statements; no complete human reading.

The Lean file here proves a conditional theorem. Its hypothesis
`AbcExplicitShape 2 (2 ^ 2 ^ 113)` is the statement of `Theorems.abc_explicit`
at `n = 2`; the one-line bridge is included as a comment and was not compiled,
because that requires building the upstream development.

Novelty: N0 throughout. I ran short searches for finding 1 and found it only as
an open problem; that is not a prior-art search. No claim of priority is made.

Rows tagged `recall` in the atlas are from memory. A set of literature and
Formal Conjectures triage passes that I started for this study did not
complete; `ATLAS.md` therefore under-covers the 1,387 open number-theory
statements in Formal Conjectures. A systematic pass over them against
`LEDGER.md` is the obvious next job.

## Where it stops

- Nothing here settles a named problem completely. Finding 1 is relative to an
  upstream theorem; finding 2 is conditional in Lean and leaves a finite range
  beyond computation; finding 3 is a reading of other people's theorems.
- The genus-0 Pell-type corner of the NP statement is not done.
- No per-instance certificate (the route I believe leads to feasible bounds)
  has been produced.

## Reproduce

    cd studies/post-abc-frontier-atlas
    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -I -B ladder.py --check
    PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B ladder.py --check
    PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error ladder.py --check

Lean (needs Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`;
about a minute with a Mathlib cache):

    cd lean && lake exe cache get && lake env lean MahlerWaring.lean

The committed `lean/MahlerWaring.build.log` is the output of that command,
including the `#print axioms` lines.

## Credits

Lean proofs of the underlying theorems: L. Alpöge, an anonymous co-author and
Claude (announced 7 December 2026); readable rewrite by L. Sernau and Claude
(`lsernau/abc-lean`, Apache-2.0); independent verification by A. Sutherland.
Formal statements: `google-deepmind/formal-conjectures` (Apache-2.0).
The observations on the double exponential come from the open study
`studies/abc-erdos-closures`; the certificate-checker idea from
`studies/rational-abc-commentary`.
