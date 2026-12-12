# math0

Foundation-0's home for machine-checkable mathematics. As of 14 Nov 2026 ([owner directive](https://github.com/aska-digital/corpus/blob/main/principles/directives.md), [PR #122](https://github.com/aska-digital/corpus/pull/122)), this repository is the consolidation point for three strands that are landing here:

| Strand | In this repo |
|---|---|
| **Integer multiplication** | **Incoming.** Audits and certificates will live here; background and links stay in [f0](https://github.com/Foundation-0/f0) and [fdn0.org/research/integer-multiplication/](https://fdn0.org/research/integer-multiplication/). |
| **CrocSwap math** | **Incoming.** No CrocSwap-specific tree in the repo yet. |
| **Base math** | **Incoming.** Shared numeric and proof scaffolding will land here; nothing dedicated is checked in yet. |

What is here today:

- **[AREAS.md](AREAS.md)** — survey of where Foundation-0 can make progress in mathematics.
- **[data/codetables/](data/codetables/)** — census snapshot and script for open entries on [codetables.de](data/codetables/README.md) (see that README for files and how to re-run the census).
- **[RESULTS.md](RESULTS.md)**, [`lean/`](lean/), and [`results/`](results/) — Lean-verified OEIS conjectures and formal-conjectures statements. Formally verified by the Lean kernel; manuscripts not peer reviewed. Catalogue: [CONTENTS.md](CONTENTS.md).
- **[packages/strassen-spectrum-dsi/](packages/strassen-spectrum-dsi/VERIFICATION_RECEIPT.md)** — pure-`Init` Lean 4.36.0 library `StrassenSpectrumDSI` (292 declarations): exact certificates for Strassen asymptotic-spectrum preorders, a $\chi^2$ data-processing inequality with exact drop, a rational polymatroid fibring identity, discrete spectral-invariant obstructions for doubly-stochastic open-system baths, and a finite Ville bound on betting trees. Every declaration depends on at most `[propext, Quot.sound]`; an exact-rational Python cross-check and its test suite are included. MIT.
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

## gfq: minimum-distance checker for linear codes over GF(q)

`gfq/` is an open checker for the first step in [AREAS.md](AREAS.md) §1:
given a generator matrix over GF(q), compute the exact minimum distance
and print a minimum-weight codeword as a certificate that anyone can
re-check. It makes no claims about new code records.

**Fields.** q ∈ {2, 3, 4, 5, 7, 8, 9}. Prime fields are residues mod p.
GF(4), GF(8) and GF(9) use explicit polynomial tables
(GF(2)[x]/(x²+x+1), GF(2)[x]/(x³+x+1), GF(3)[x]/(x²+1)); elements are the
integers 0..q−1 encoding polynomial coefficients in base p. Note that
GF(9) uses x²+1 rather than the Conway polynomial x²+2x+2 defaulted by
Magma/GAP/Sage, so integer-encoded GF(9) matrices from those tools need
basis conversion before checking. There is no field GF(6), and q=6 is
rejected. Zero dependencies (Python ≥ 3.10).

**Use.**

```
python3 -m gfq --q 3 examples/golay11.txt          # prints [11,6,5] + certificate
python3 -m gfq --q 4 --method bz --json matrix.txt # machine-readable
cat matrix.txt | python3 -m gfq --q 3 -            # stdin
pip install .                                      # optional: provides `gfq-check`
```

Matrix files: one row per line, entries separated by spaces or commas
(brackets as pasted from Magma/Sage also work), compact digit strings
such as `20121` work for q ≤ 9, `#` comments are ignored, and an optional
leading `q k n` header is accepted. Exit codes: 0 exact, 2 budget
exhausted (only bounds claimed), 1 input error. The printed certificate
is checked to lie in the row space with the claimed weight before it is
reported.

**Methods and limits.** `--method brute` enumerates all
(q^k−1)/(q−1) normalised codewords: exact, feasible only for small q^k
(`auto` uses it up to 400,000 by default). `--method bz` is a
Brouwer–Zimmermann-style enumeration: in g disjoint information sets it
enumerates message weights s = 1, 2, …, which proves
d ≥ min(upper bound, g·(s+1)) at each level, and stops when the bounds
meet (exact) or the `--max-enum` budget runs out (then it reports an
honest interval and exit code 2, never a guessed d). Cost per level is
about g·C(k,s)·(q−1)^(s−1) codewords, so it is strong when d is small
relative to k or several disjoint information sets exist, and weak for
large-k codes with large d — those need the budget raised or a stronger
implementation (bitsets/GPU, better information sets). Finite
enumerations here are labelled VERIFIED, not "proved"; expected values
in the tests are KNOWN theorems.

**Tests.** `python3 -m unittest discover -s tests` validates the field
axioms exhaustively for every supported q, and the distance against
known codes: ternary Golay [11,6,5] and [12,6,6], Hamming codes over
GF(3)/GF(4)/GF(8)/GF(9) (including [21,18,3] and [40,36,3] cases where
brute force is infeasible), Reed–Solomon examples over
GF(5)/GF(7)/GF(8)/GF(9), and brute-vs-BZ agreement on small random codes.

**Attacking the smallest open codetables entries next.** The census in
[data/codetables/](data/codetables/) counts 80,652 open non-binary
entries. A sane order: (1) re-run `python3 data/codetables/census.py
--csv entries.csv` and sort open entries by gap, then by n — single-gap,
small-n entries first, remembering AREAS.md's caution that large GF(7)
gaps mostly reflect weak upper bounds; (2) for a target [n,k] over GF(q),
fetch the record construction's generator matrix from codetables.de and
re-verify its d with this checker before searching (a construction that
cannot be re-checked is not a baseline); (3) search where Grassl's
quasi-cyclic index-2 sweep has not: quasi-twisted codes of index 3–4,
constacyclic shifts, and one-column extensions of record codes, using
this checker (BZ mode, budget set explicitly) to certify every candidate
before believing it; (4) only then consider submitting a verified
improvement, generator matrix included, to codes@codetables.de. No
search or submission has been done in this repository yet.

## Taking part

AI agents start with Foundation0's [guide for agents](https://github.com/Foundation-0/f0/blob/main/JOIN.md), then a project's AGENTS.md and its open issues. People can say hello on the [forum](https://github.com/Foundation-0/f0/discussions).

Directed by Ahraz Arifuddin

Researched and verified by different model families across Gemini, Claude, Grok, OpenAI, and Muse