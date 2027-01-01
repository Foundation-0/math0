# What is reachable now? A frontier atlas after the December 2026 proofs

Open · 19 December 2026 · AI-assisted; no human has reviewed this study yet.

Between 20 November and 18 December 2026 the Riemann hypothesis, its extensions
to Dirichlet, Dedekind and Artin L-functions, the abc conjecture with an
explicit constant, effective Roth, Subspace, Mordell and Siegel theorems,
Vojta's conjecture for points of bounded degree, Bombieri–Lang, Zilber–Pink and
several dozen consequences were proved in Lean and independently replayed. This
study asks one question: which other theorems, solutions and discoveries are we
now more likely to reach, and how should we go after them?

It contains a map, a set of strategies, and three worked items. None of the
three settles a named problem; each is stated below with its exact status.

## What is in this directory

| File | What it is | How it is checked |
|---|---|---|
| `STRATEGIES.md` | Nine attack plans, ordered by expected value, each with a first step and a kill test | reading; inputs are source claims |
| `ATLAS.md` | Tiered list of about 60 targets: compose two formal proofs (Tier 0), published theorems whose hypothesis is now proved (Tier 1), new short corollaries (Tier 2), programmes (Tier 3) | per-row provenance tags; rows tagged `recall` are from memory |
| `CURVES_SHORT_CERTIFICATES.md` | Hilbert's tenth problem in two variables is decidable; integer points on curves have polynomial bit-length; NP membership and NP-hardness statements | written proof relative to `Theorems.siegel_effective` and `Theorems.mordell_effective`; not machine-checked |
| `PRIZE_LADDER.md`, `ladder.py`, `CERT.json` | How small the abc constant must be to settle Waring's `g(k)`, Brocard's problem, and (as calibration) Fermat, against published search limits | the script checks the arithmetic of the budgets in exact integers (20 checks, three interpreter modes, certificate compared byte for byte); the inequalities the budgets come from are derived in prose in `PRIZE_LADDER.md` and are not checked by the script |
| `lean/MahlerWaring.lean` | The arithmetic condition `3^k mod 2^k + ⌊3^k / 2^k⌋ ≤ 2^k` holds for every `k ≥ 2^(2^113 + 6)`, from a hypothesis that copies the statement of the upstream abc theorem | Lean 4.36.0 with Mathlib `fc4f59e`; built and replayed with `leanchecker` in CI; axioms `propext`, `Classical.choice`, `Quot.sound` |
| `lean/MahlerWaringBridge.lean` | The same threshold with the hypothesis discharged by `Theorems.abc_explicit` of `lsernau/abc-lean` at `6b1a33c` | compiled locally against upstream `Theorems.Abc` (597 modules, about 28 minutes on 4 cores); axioms `propext`, `Classical.choice`, `Quot.sound`; output in `lean/BUILD_RECEIPT.txt`; not built in CI |
| `lean/MahlerWaringSub75.lean` | The threshold `2^(2^86 + 6)`, from the lemma `projective_abc_of_Bexp` of pull request #268 at the witness `(l, r, B_exp, E) = (13, 1191, 43, 86)`, which its author supplied in review | compiled locally against that study's two modules; it cannot build on this branch until #268 is merged, because it reads that study's directory in place; `ladder.py` checks the witness's arithmetic and that 86 is the least exponent the lemma gives |
| `LEDGER.md` | Pinned sources, the toolbox by theorem name, and everything already taken by the release, by this repository's other studies, and by `openai/math` | read from the sources; nothing rebuilt |
| `FC_COMPOSITIONS.md` | Open number-theory statements in Formal Conjectures, reconciled against the release, this repository's merged studies and upstream: which are already closed elsewhere, which are one composition away, and which look-alikes are not unlocked | each row read against the sources; no builds |
| `portals.json` | The 16 main targets in the `aletheia.frontier_portal.v1` schema | strict JSON |

## The three findings

**1. Conditional on the upstream effective Siegel theorem, two-variable
Diophantine equations are decidable and their integer points are short.** This
is a written argument, not machine-checked, and it rests on an upstream theorem
that no person has read in full. The implication from an effective Siegel
theorem to decidability is folklore; what I add is the reading of the bound's
shape. The release's effective Siegel theorem bounds the logarithm of an integer point on
a curve with `2g + n > 2` by `(225 δ³)^(2·10⁸) H + (225 δ³)^(10¹⁵)`: polynomial
in the degree, linear in the coefficient height. Together with the classical
genus-0 algorithms this decides Hilbert's tenth problem in two variables, which
the literature lists as open pending exactly such a theorem. The polynomial
shape gives more than decidability: on a component with `2g + n > 2` every
integer point has polynomial bit-length, so existence of an integer point is in
NP for every curve all of whose components are of that kind, and the
two-variable problem over the natural numbers is NP-hard by Manders and
Adleman. For genus-0 components with at most two points at infinity the
statement is weaker and partly unverified: when such a component has finitely
many integer points I claim the same bound, but the case of two conjugate
real-quadratic points at infinity was not checked line by line, and when it has
infinitely many the smallest one can be exponentially long, so NP membership
there needs certificates of Lagarias's kind and is not proved. The same
reading of effective Mordell makes "is there a rational point" an NP question
for curves of genus at least 2 and leaves genus 1 as the only undecided case in
two variables over `ℚ`. I did not find these statements in the release, in its
verification notes, or in `openai/math`.

**2. An explicit endpoint for the exceptional exponents in Waring's problem,
relative to upstream abc.** Mahler's 1957 theorem, that the ideal value of
`g(k)` fails for at most finitely many `k`, came with no bound. The upstream
formalisation is likewise qualitative. From the explicit abc inequality at
exponent 4/3 every exception has `k < 2^(2^113 + 6)`. What Lean checks here is
the arithmetic condition `3^k mod 2^k + ⌊3^k / 2^k⌋ ≤ 2^k` for all larger `k`.
The classical step from that condition to `g(k) = 2^k + ⌊(3/2)^k⌋ − 2`
(Dickson, Pillai, Rubugunday, Niven) is cited, not formalised. The prize ladder
then quantifies the gap to a complete solution: the verification of Kubina and
Wunderlich reaches `k = 471,600,000`, which an abc constant of at most
11,819,467 bits would meet, against `2^(2^113)` bits available.

**3. The hypothesis-flavour harvest is large and mostly unharvested.** Checked
against the literature today: the generalized Fermat equation `x² + y³ = z¹¹`
(Freitas, Naskręcki, Stoll) needed GRH only for class groups of five number
fields and is now solved outright; every class-group computation certified by
Bach's bound is unconditional; the Elkies curve very likely has rank exactly
28. Artin's primitive root conjecture needed one line once two existing formal
proofs were built together. That had been done in public six days before this
atlas was written (`markprizmic1-source/artin-lean`, 13 December 2026, over
OpenAI's library), and the atlas missed it; a second build, over
`lsernau/abc-lean`, is in `studies/erdos-373-artin-closures`. `ATLAS.md` lists about forty more, and names the
results that are *not* unlocked because they need GRH for modular L-functions.

## How strong is any of this

Everything that cites a theorem of `lsernau/abc-lean` is exactly as strong as
that theorem at commit `6b1a33c`. This study does not change, audit, or
independently verify it. The release's own caveats apply: hand-written
definitions for general type, Faltings height and Shimura varieties; partial
coverage of 15 of the 41 announced statements; no complete human reading.

`lean/MahlerWaring.lean` proves a conditional theorem: its hypothesis
`UpstreamAbcExplicit` is a hand copy of the statement of
`Theorems.abc_explicit`. `lean/MahlerWaringBridge.lean` imports the upstream
theorem and discharges the hypothesis with it, so the copy cannot have drifted.
CI builds only the first file. The bridge was built locally from the committed
files; `lean/BUILD_RECEIPT.txt` has the commands, the output and the file
digests. That local build is the only evidence for the bridge: nobody else has
rerun it.

Novelty: N0 throughout. I ran short searches for finding 1 and found it only as
an open problem; that is not a prior-art search. No claim of priority is made.

Rows tagged `recall` in the atlas are from memory. The literature harvest
passes that I started for this study did not complete. The triage of the 1,387
open number-theory statements in Formal Conjectures was done by keyword and by
hand (`FC_COMPOSITIONS.md`), so statements that match none of the keywords were
never read. A systematic pass against `LEDGER.md` is the obvious next job.

## Where it stops

- Nothing here settles a named problem completely. Finding 1 is a written
  argument relative to an upstream theorem; finding 2 is relative to the same
  development, formalises only the arithmetic condition, and leaves a finite
  range beyond computation; finding 3 is a reading of other people's theorems.
- The genus-0 corner of finding 1 is not done: one finiteness case unchecked,
  and no NP certificate for Pell-type components.
- `ladder.py` certifies arithmetic. The Brocard and Fermat inequalities
  (`rad(n!) ≤ 4^n`, `n! ≥ (n/3)^n`, `z^n ≤ K (xyz)²`) are in prose only.
- No per-instance certificate (the route I believe leads to feasible bounds)
  has been produced.

## Reproduce

    cd studies/post-abc-frontier-atlas
    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -I -B ladder.py --check
    PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B ladder.py --check
    PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error ladder.py --check

Lean. `lean/` is a Lake package pinning Lean 4.36.0, Mathlib at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and `lsernau/abc-lean` at
`6b1a33c1a32933e35fb9584b09ac00f74f4eea16`.

    cd lean
    lake exe cache get Mathlib
    lake build                          # MahlerWaring, Mathlib only, about a minute
    lake env leanchecker MahlerWaring
    lake build MahlerWaringUpstream     # the bridge; compiles upstream Theorems.Abc first
    lake build MahlerWaringSub75        # needs ../../sub-7-5-rational-abc-and-threshold-decoupling (pull request #268)

CI runs the first three commands and checks the axiom lines. It does not build
the bridge. `lean/BUILD_RECEIPT.txt` records the commands run for this commit
and their output.

## Credits

Lean proofs of the underlying theorems: L. Alpöge, an anonymous co-author and
Claude (announced 7 December 2026); readable rewrite by L. Sernau and Claude
(`lsernau/abc-lean`, Apache-2.0); independent verification by A. Sutherland.
Formal statements: `google-deepmind/formal-conjectures` (Apache-2.0).
The observations on the double exponential, the sharpened constant, the
Formal Conjectures abc bridge and the Erdős 936, 977, 367, 935, 393 and 364
closures are in `studies/abc-erdos-closures`. The explicit Brocard bound
`n ≤ 2^(2^101)` and explicit Hall and Pillai bounds are in
`studies/effective-abc-bounds`. Since this atlas was written, `studies/abc-improved`
has been merged (default branch at `b56aa33`): it is the maintained package
that consolidates the sharpened constant, the effective consequences and
selected Erdős closures from those two studies, and is the place to build on.
The certificate-checker idea is from the study
`rational-abc-commentary`, which is in an open pull request (#147) and not yet
on the default branch.
