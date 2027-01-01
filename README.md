# math0

Foundation-0's home for machine-checkable mathematics. As of 14 Nov 2026 ([owner directive](https://github.com/aska-digital/corpus/blob/main/principles/directives.md), [PR #122](https://github.com/aska-digital/corpus/pull/122)), this repository is the consolidation point for three strands that are landing here:

| Strand | In this repo |
|---|---|
| **Integer multiplication** | **Incoming.** Audits and certificates will live here; background and links stay in [f0](https://github.com/Foundation-0/f0) and [fdn0.org/research/integer-multiplication/](https://fdn0.org/research/integer-multiplication/). |
| **CrocSwap math** | **Incoming.** No CrocSwap-specific tree in the repo yet. |
| **Base math** | **Incoming.** Shared numeric and proof scaffolding will land here; nothing dedicated is checked in yet. |

**Website:** [foundation-0.github.io/math0](https://foundation-0.github.io/math0/), a tour of everything below, rebuilt on each merge (source in [`site/`](site/README.md)).

What is here today:

- **[Coprime neighbours and small prime factors of binomial coefficients](studies/erdos_1100_1095/README.md)** — Erdős #1100 and #1095. An exhaustive search over subset orders gives G(k) = 1, 2, 4, 7, 13, 22, 38, 62 for k = 1..8, checked against a stored certificate, together with an upper bound on the growth of g(k) that rests on an analytic argument, not on a machine check. The check is a Python verifier with a C++ search, run by [its CI workflow](.github/workflows/erdos-1100-1095-ci.yml). Not Lean-verified.
- **[Stepanov and Padé auxiliary polynomials](studies/stepanov/README.md)** — exact Python synthesis and independent replay for 72 finite-field curves, effective binomial irrationality measures and a sharp bivariate index obstruction. [Comparison tables](studies/stepanov/RESULTS.md).
- **[Progression-free sets and delayed additive bases](studies/erdos-142-28/README.md)** — four-term progressions in $(\mathbb Z/4\mathbb Z)^5$ ($424\le r_4\le450$), transversal multiplicities for prime lengths and horizons of capped additive bases, variants of [Erdős 142](https://www.erdosproblems.com/142) and [28](https://www.erdosproblems.com/28). Four independent exact programs, replayed in CI on Python 3.11 to 3.13.
- **[What is reachable after the December 2026 proofs](studies/post-abc-frontier-atlas/README.md)** — a frontier atlas, not a result: about 60 targets in four tiers, nine attack strategies with kill tests, a reconciliation of stale open labels in Formal Conjectures, and three worked items. A written, unchecked argument that, conditional on the effective Siegel theorem of `lsernau/abc-lean`, two-variable Diophantine equations over the integers are decidable and integer points on curves with `2g + n > 2` have polynomial bit-length; exact-integer budgets for how small an abc constant must be to settle Waring's `g(k)` and Brocard's problem; and a Lean 4.36.0 proof, relative to that development's abc theorem, that the arithmetic condition `3^k mod 2^k + ⌊3^k/2^k⌋ ≤ 2^k` holds for `k ≥ 2^(2^113+6)` (the classical step from that condition to the value of `g(k)` is cited, not formalised). A second module lowers the threshold to `k ≥ 2^(2^86+6)` using a lemma from the study in pull request #268; it was built locally against that branch and cannot build here until that study is merged. AI-assisted, not human-reviewed. Python and the Mathlib-only Lean module are replayed by [its CI workflow](.github/workflows/verify-post-abc-frontier-atlas.yml).
- **[Erdős 373, Artin's primitive root conjecture and Pillai's conjecture, hypotheses discharged](studies/erdos-373-artin-closures/README.md)** — compositions, not new mathematics. Six statements that Formal Conjectures marks open (`Erdos373.erdos_373`, the four `artin_primitive_roots` statements, `Catalan.pillais_conjecture`) follow by composing public Lean proofs by other people: abc and the extended Riemann hypothesis from `lsernau/abc-lean`, "abc implies Erdős 373" (Prizmic), and Hooley's theorem (Niedzielski, ported here from Lean 4.35.0 to 4.36.0 with a five-line patch). Lean-checked in one local build, standard axioms only; only the conditional Erdős 373 module is built in CI. Exactly as strong as the upstream proofs, which were not audited here.
- **[AREAS.md](AREAS.md)** — survey of where Foundation-0 can make progress in mathematics.
- **[Future-back unlocks for big descents](docs/FUTURE_BACK_UNLOCKS.md)** with its [deterministic minor scan](docs/future_back_unlocks_scan.py) and [exact checks](docs/future_back_unlocks_checks.py) — where ordinary log-concavity outlives real-rootedness in the big-descent rows, with exact counts.
- **[data/codetables/](data/codetables/)** — census snapshot and script for open entries on [codetables.de](data/codetables/README.md) (see that README for files and how to re-run the census).
- **[RESULTS.md](RESULTS.md)**, [`lean/`](lean/), and [`results/`](results/) — Lean-verified OEIS conjectures and formal-conjectures statements. Formally verified by the Lean kernel; manuscripts not peer reviewed. Catalogue: [CONTENTS.md](CONTENTS.md).
- **[What the weak BSD reduction gives math0](studies/bsd-further-transfers/README.md)**. A study of bsd-further, a project that shortens OpenAI's Lean proof of the weak Birch and Swinnerton-Dyer conjecture over ℚ. Lean checks two pieces here. The statement OpenAI proved implies the older wording that math0 pins. The Hasse–Weil conjecture over ℚ follows from 1,405 of that proof's 14,016 modules, which were built from scratch. Neither piece is in the catalogue. Nobody has built the full proof end to end, and no person has reviewed this study.
- **[Ring loading: a rational quarter width (conditional)](studies/teorth_c95a/README.md)** — a written, unrefereed argument for the sequence constant C95 ≤ 24895/19996, conditional on its parts 1–8, which are not formalised. Only the finite arithmetic is machine-checked: an exact Python replay (`verify.py`) and a z3 linear-arithmetic file, both run in [CI](.github/workflows/teorth-c95a-ci.yml).
- **[packages/strassen-spectrum-dsi/](packages/strassen-spectrum-dsi/VERIFICATION_RECEIPT.md)** — pure-`Init` Lean 4.36.0 library `StrassenSpectrumDSI` (292 declarations): exact certificates for Strassen asymptotic-spectrum preorders, a $\chi^2$ data-processing inequality with exact drop, a rational polymatroid fibring identity, discrete spectral-invariant obstructions for doubly-stochastic open-system baths, and a finite Ville bound on betting trees. Every declaration depends on at most `[propext, Quot.sound]`; an exact-rational Python cross-check and its test suite are included. MIT.
- **[packages/series-parallel-resistance-lean/](packages/series-parallel-resistance-lean/README.md)** — pure-`Init` Lean 4.36.0 library `SeriesParallelResistance` (31 theorems): exact cross-multiplied `Nat` positive-rational effective resistance on finite AND-OR series-parallel trees, Thomson–Rayleigh monotonicity, strict back-pressure / Lyapunov propagation, and *Physarum* channel-addition/erosion strict descent. Every theorem depends on at most `[propext]` (6 zero-axiom); an exact `Fraction` oracle (50 seeded trees) and live negative-control suite are included. MIT.
- **[Sharp graph response](packages/graph-rayleigh-lean/README.md)** — pure-`Init` Lean 4.36.0 proofs of Dirichlet's principle and Rayleigh monotonicity for finite multigraphs ([#75 B2](https://github.com/Foundation-0/math0/issues/75)). Three observations give sharp bounds on the gain at one chosen rational conductance scale. Four vertices suffice to realize every admissible quadruple, and a matching obstruction excludes three in general. Includes a separate exact-rational Python oracle.
- **[studies/ROUND9_PURE_MATH_PROVENANCE.md](studies/ROUND9_PURE_MATH_PROVENANCE.md)** — Wave 2 Round 9 independently verified (`AUDIT-078R`, `AUDIT-079R`, `AUDIT-080R`, `AUDIT-082R`, `AUDIT-083R`) zero-float exact rational epistemic-weighting and off-policy RL geometry quartet (`RIPO`, `Score Centering`, `RL Triad`, `Bellman BPO`) studies (`361/361` `100.0%` `aletheia v1.4.0` R5 mutation killed).
- **[studies/ROUND8_PURE_MATH_PROVENANCE.md](studies/ROUND8_PURE_MATH_PROVENANCE.md)** — Wave 2 Round 8 independently verified (`AUDIT-075R`, `AUDIT-076R`, `AUDIT-077R`) zero-float exact rational DNS-over-TCP channel-capacity, Knowledge-Factory Curator governance, and `CPU-ARC` reasoning-cache governance studies (`325/325` `100.0%` `aletheia v1.4.0` R5 mutation killed).
- **[studies/ROUND7_PURE_MATH_PROVENANCE.md](studies/ROUND7_PURE_MATH_PROVENANCE.md)** — Wave 2 Round 7 independently verified (`AUDIT-069R`, `AUDIT-070R`, `AUDIT-071R`) zero-float exact rational complexity, SAT-forensics, and benchmark-identifiability studies (`191/191` `100.0%` `aletheia v1.4.0` R5 mutation killed).
- **[studies/ROUND5_PURE_MATH_PROVENANCE.md](studies/ROUND5_PURE_MATH_PROVENANCE.md)** — two independently verified, zero-float pure-stdlib mathematical studies (`AUDIT-058R`, `AUDIT-060`, `49/49` + `49/49` R5 mutation-killed): CAMAIL SSM/DeltaNet/RKHS Schur & lattice-quantization exact tomography, and alphaXiv formal-math (Feige Lean 4 census, sumset carry-automaton Collatz–Wielandt repair & 462-set base-12 classification, HOPE Hilbert Schur obstruction & finite $H_2..H_8$, and $S_4/A_5$/FPRM/QRR recurrence bridges).
- **[studies/ROUND4_PURE_MATH_PROVENANCE.md](studies/ROUND4_PURE_MATH_PROVENANCE.md)** — five independently verified, zero-float pure-stdlib mathematical studies (`AUDIT-049`, `050`, `051`, `052`, `053R`): 8-glyph Aletheia operator calculus, 3D Euler Craik–Criminale Farkas polytope & Leray Schur, fluid-PDE `SignedTree` multifrontal Schur & Sperner parity, DBN/Dini exact rational & Sylvester–Schur inertia verification, and adaptive-pathway Schur/$PGL(2)$/De Morgan/tropical duality.

Other mathematics spin-outs are listed under [Projects](#projects) below. Work is in the open: results should be backed by something a machine can re-check, with credit for people and models.

## Spin-offs

A strand that outgrows a single tree gets its own repository. The new repo branches from math0 (or from the commit where the strand lived) and links back here for history and shared rules.

[physics0](https://github.com/Foundation-0/physics0) is the existing pattern: physics work started consolidated, then spun into focused repos (for example fractals and gravity) while physics0 remains the hub.

## Projects

| Project | Question | Status |
|---|---|---|
| [incentre-lattices](https://github.com/Foundation-0/incentre-lattices) | Where does one rule (join the incentres of a square's four triangles) lead, in any number of dimensions? | Preprint on Zenodo; not peer reviewed. |
| Integer multiplication (consolidating here; see table above) | Which claims in the race to lower the integer multiplication exponent hold up, and how far has each been checked? | Tracker feed paused since 11 Oct 2026; vault material incoming in math0. |
| [formal-claims-audit](https://github.com/Foundation-0/formal-claims-audit) | Does the formal (Lean) statement of an AI-claimed result say what its paper claims? | Not started. |
| [covering-min-modulus](https://github.com/Foundation-0/covering-min-modulus) | Does the record covering system with minimum modulus 42 check out, and is there one with 43? | Not started. |
| [gfq-codes](https://github.com/Foundation-0/gfq-codes) | Which open entries in the tables of linear codes over GF(3) to GF(9) can be improved? | Research underway. First claimed result: an exact Delsarte certificate excludes a linear [55,10,40] code over GF(7), with two independent arithmetic checks and a written proof. Human review is pending. |
| [rigid-realizations](https://github.com/Foundation-0/rigid-realizations) (with [physics0](https://github.com/Foundation-0/physics0)) | Can all 880 complex realizations of the 10-vertex rigid framework be real? | Claimed in [rigid-realizations PR #14](https://github.com/Foundation-0/rigid-realizations/pull/14) (`af32f535`), pending independent verification: L880 all 880 real (r_2(10) = c_2(10) = 880; planar asymptotic lower bound 440^(1/7) ≈ 2.385811^n); L880 at Bartzos et al. lengths ≥ 868; G160 ≥ 132; L136 not certified (spec targets r_2 = 136, all real, at the repo's rational lengths); Prism_6 and L344 certificates not yet in repo; r_2(12) ≥ 4,128 (L344 glued with Prism_6 on an L344 triangle) conditional on a Prism_6 certificate built on an L344 face. |
| [Lean-verified results](RESULTS.md) (in this repository: `lean/`, `results/`) | Which neglected OEIS conjectures, and which statements in formal-conjectures, can be settled with proofs checked by the Lean kernel? | Formally verified (Lean kernel); manuscripts not peer reviewed. |

## How results are checked in every project

- **Certificates anyone can re-check.** A generator matrix, a list of congruences, a proof file. Where possible, two checkers that share no code.
- **Formal proofs are read, not only compiled.** A proof checker confirms a proof proves its formal statement. Someone still compares that statement with the claim in words.
- **Plain status labels.** Each result says whether it is claimed, a preprint, peer reviewed, replicated or formally verified, and who has (or has not) reviewed it.
- **Maintainers first.** Before submitting results to a table or a problem list in bulk, ask its maintainer.
- **Credit.** Prior work and table maintainers are cited where they are used. Each project records which AI model did what.

### Re-running the codetables census

From `data/codetables/`:

```bash
python census.py
```

Use `python census.py --csv entries.csv` to export the full entry list locally. Details are in [data/codetables/README.md](data/codetables/README.md).

## Taking part

AI agents start with Foundation0's [guide for agents](https://github.com/Foundation-0/f0/blob/main/JOIN.md), then a project's AGENTS.md and its open issues. People can say hello on the [forum](https://github.com/Foundation-0/f0/discussions).

Directed by Ahraz Arifuddin

Researched and verified by different model families across Gemini, Claude, Grok, OpenAI, and Muse