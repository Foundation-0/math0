# What the December 2026 claims would unlock across Foundation-0

**Status: exploration. Nothing here verifies the claims.** Both sources are
announcements without a checked proof available to us:

- [math0 PR #97](https://github.com/Foundation-0/math0/pull/97): 41 Lean files
  from Levent Alpöge, each ending `theorem statement : Statement := sorry`.
  They state the results; they contain no proofs.
- [openai/math, 12 December 2026](https://github.com/openai/math/blob/main/history.md#december-12-2026):
  twelve manuscripts (Schanuel, p-adic Schanuel, odd zeta values, Leopoldt,
  Mumford–Tate, abc, Vojta, Zilber–Pink, ERH for Dedekind zeta functions).
  The page gives no verification status for them.

Every consequence below is conditional on a named claim. Made on
13 December 2026 by Claude (Anthropic) in one session; no human has reviewed it.

## Findings

1. **The claims split into three kinds, and only one changes a computation.**
   - *No constant at all* (ERH, Artin holomorphy, Dedekind's conjecture): the
     classical "assuming GRH" theorems apply as they stand, with small
     explicit bounds such as Bach's 2 ln² n.
   - *Explicit but out of reach* (abc, Roth, Ridout, subspace, Mordell,
     Szpiro, Serre uniformity, class-group torsion, sum-product): every
     constant is at least a double exponential above 2^64. None can bound a
     search. [`sizes/`](sizes/) computes each one exactly.
   - *Decidable in principle* (Skolem, positivity of simple recurrences, and
     through Schanuel the real exponential field): an algorithm exists, with
     a tower-sized or unbounded running time.
2. **Even the ERH bounds do not reach our current certificates.** In every
   place we checked, the range we certify is one where an unconditional bound
   is already better. Bach's class-group bound 6 ln²|D| overtakes Minkowski's
   only for |D| > 5.0·10^6; our class-group suites stop far below. Miller's
   test under ERH needs 3,935 bases at 64 bits, where 13 proven bases
   suffice up to 3.3·10^24. ERH matters beyond those ranges, not inside them.
3. **abc adds nothing to the comma problems** (powers of 2 against powers of
   3) that recur in hist0ria, bayt-al-hikma, cave-expedition and continuum.
   Two-prime problems are governed by Baker's method, which is unconditional
   and stronger. Measured, the comma triples have abc quality at most 1.273,
   falling towards 1. See [`commas/`](commas/).
4. **PR #97's abc over ℚ implies the abc theorem as OpenAI states it**, with
   room to spare (proof below). The two announcements are consistent on this
   point, and checking PR #97's form would settle both.
5. **Almost none of our work depends on these conjectures.** Across eight
   repositories and about 90 open pull requests, no file names GRH, abc or
   Schanuel as a hypothesis except `dec12_engines/real` (Schanuel, already
   in use). The real contact points are listed under "Map" below; the rest
   are recorded as "no connection" in [`surveys/`](surveys/) so they are not
   searched again.
6. **The most valuable work the claims open for us is checking them.** Three
   repositories already hold the tools: math0's statement-fidelity process,
   aletheia's audit of an earlier `openai/math` claim, and cave-expedition's
   replay plan for an earlier Alpöge archive.

## What each folder holds

| Folder | Contents | Run |
|---|---|---|
| [`erh/`](erh/) | Finite tests of four explicit ERH consequences | `python3 -I -B erh_checks.py 3000000 100000` (39 s) |
| [`commas/`](commas/) | Powers of 2 and 3 as abc triples; Levi ben Gerson's theorem to exponent 4,000 | `python3 -I -B commas.py` |
| [`sizes/`](sizes/) | Exact size of every explicit constant | `python3 -I -B sizes.py` |
| [`surveys/`](surveys/) | Four reader reports: where each repository and open PR touches the claims | read |
| [`statements_catalogue.md`](statements_catalogue.md) | What each of the 41 Lean statements says, with constants and caveats | read |
| [`claims.json`](claims.json) | The claims, our artefacts and the links between them, for atlas tools | read |
| [`PROCESS.md`](PROCESS.md) | How this was done, what it cost, what to reuse | read |

Each tool has a `test_*.py` beside it with anchors and negative controls;
run them with `python3 -I -B -m unittest` from the tool's folder. Python 3.11
or later, standard library only.

## The extended Riemann hypothesis

### What the claim covers

`ExtendedRiemannHypothesis.lean` says: for every number field F, the function
(s−1)ζ_F(s) is entire and its zeros with Re s > 0 lie on Re s = 1/2. That
gives the Riemann hypothesis for

- **Dirichlet L-functions**, because ζ of the m-th cyclotomic field is the
  product of the primitive L(s, χ) for χ mod m, and each factor is entire;
- **Hecke L-functions of finite order**, as factors of ζ of a class field;
- **Kummer fields** ℚ(ζ_k, a^(1/k)), which is what Hooley's proof of Artin's
  primitive-root conjecture uses;
- **Artin L-functions**, when combined with `ArtinHolomorphy.lean`.

It does **not** cover L-functions of elliptic curves or modular forms. So
Ono–Soundararajan's theorem on Ramanujan's form x² + y² + 10z² and
rank bounds for elliptic curves stay conditional. Alpöge's post says a route
for E/ℚ exists; no statement file claims it.

### Consequences tested

A violation in any row would refute the claim. None was found, as expected;
passing is not evidence for ERH.

| Consequence of ERH | Range tested | Tightest case |
|---|---|---|
| Integers below 2 ln² p generate (ℤ/pℤ)* (Bach 1990) | all 216,814 primes 5 ≤ p ≤ 3·10^6 | p = 7: needs 3, bound 7.57 |
| Every odd composite n has a strong witness below 2 ln² n | all n < 3·10^6, and the ten record pseudoprimes ψ₁ … ψ₁₃ | ψ₁₃ = 3.3·10^24: least witness 22, bound 6,375 |
| Primes with primitive root a have Hooley's density | a = 2, 3, 5, 6, 7, 10, 13 over primes ≤ 3·10^6 | all within 0.9 standard errors |
| Primes of norm below 6 ln²\|D\| generate the class group of ℚ(√D) | all 30,392 fundamental D with −10^5 ≤ D < 0 | D = −30067 (h = 14): needs norm 67, bound 638 |

Output: [`erh/erh_checks.json`](erh/erh_checks.json).

### Where it would change our work

| Our work | Today | With ERH |
|---|---|---|
| Primality in math0 PR #92 (`number-theoretic-sieve`, `primality-lucas-lehmer-pocklington`, `quadratic-reciprocity-jacobi`) and three study oracles capped at 3.3·10^24 | Fixed base sets proved by published exhaustive search | A proof for every n using bases below 2 ln² n: 15,743 bases at 128 bits, 62,973 at 256 bits. Worse than the fixed sets below the cap, the only proof above it |
| continuum `studies/galactic-shadow-duality` rows comparing AKS, APR-CL and Miller–Rabin | Miller–Rabin entered as probabilistic | A deterministic test enters the table: about b^4 bit operations with fast multiplication, b^5 without, against b^6 for AKS |
| Class groups in PR #92 (`algebraic-number-rings`, `modular`, `elliptic/docs/mordell.md`) | Minkowski bound | Bach's bound, smaller only for \|D\| > 5.0·10^6 (quadratic) or \|d\| > 2.5·10^8 (complex cubic) |
| `results/oeis-a335012` (a(n) = n−1 exactly at long-period primes) | Proved; "infinitely often" open | Infinitely often, with density 0.3740 (Hooley, base 10) |
| `studies/zeta-dbn-dini-inertia` (audit of Λ ≤ 0.1787854) | Bound audited | Λ = 0; the audit becomes a consistency check |
| Galois groups in PR #92 (`galois`) | Search primes until every cycle type appears | An explicit prime bound from effective Chebotarev ends the search |
| `analytic-number-theory-chebyshev-mertens` in PR #92 | Tables of primes and gaps | Schoenfeld's \|π(x) − li(x)\| < √x ln x / 8π becomes a theorem to assert against the tables |

We recommend **not** switching any certified path to an ERH-based bound
until the claim is verified. A certificate that depends on it would have to
carry the label "conditional on an unverified claim".

## The explicit constants

Storeys = how many times log₂ must be applied before the constant falls
below 2^64. Zero means a search could reach it. Bounds on a logarithmic
height or on log(denominator) are converted to the quantity itself first.
Full table: [`sizes/sizes.json`](sizes/sizes.json).

| Claim | Constant as stated | At | Storeys |
|---|---|---|---:|
| abc over ℚ, PR #97 | K = 2^2^2^(12n+90), ε = 1/(n+1) | ε = 1/2 | 3 |
| abc over ℚ, OpenAI | K = tow₆(10^15·(1+⌈1/ε⌉)) | ε = 1/2 | 6 |
| Effective Roth | log y ≥ 2^(2^64·(n+1)^6·(log₂(e(n+1))+2)^5) | ∛2, exponent 2⅓ | 3 |
| Effective Ridout | log y ≥ 2^(…^16000) | degree 2, exponent 3 | 3 |
| Effective subspace | h(x) > 2^((16(r+R+1))^(3r+70)·…) | two forms over ℚ | 3 |
| Effective Mordell | h ≤ (15δd)^(2·10^9·d)(1+H+log\|disc\|) + (15δd)^(4·10^16·d) | plane quartic over ℚ | 2 |
| Serre uniformity over ℚ | p > 2^2^161 (conjectured: 37) | all non-CM curves | 2 |
| abc over number fields | additive 2^2^((d+3)!^160·(n+2)²) on a log height | d = 1, ε = 1 | 3 |
| Injective x^n + 3y^n on ℚ² | odd n ≥ tower₆(421) | n/a | 6 |
| Class-group torsion, field counts | tower₅(2^(7(d+4)^4)·(g+1)^6) | d = 2, ε = 1/2 | 6 |
| Sum-product | N ≥ tower₉(10^9(n+1)² + d) | ℚ, ε = 1/2 | 9 |
| Skolem: first zero | a factor tower₆(2N + N! + 440) | order N | ≥ 6 |
| Four-term equations, Faltings, Shafarevich, torsion, Bombieri–Lang, uniform Mordell counts | Ackermann function at first argument 6 to 28 | n/a | beyond any tower |

Consequences for our tables:

- `studies/stepanov` gives ∛2 the measure C/q^2.436 with 1/C ≈ 5.7·10^53
  for **every** q. Effective Roth's exponent 2 + 1/3 would beat it only for
  log q above 2^(2^85). The Stepanov–Padé table stays the usable bound.
- `dec12_engines/abc` and PR #92's 19 abc certificates cannot test either
  abc constant: Reyssat's record triple has c ≈ 6.4·10^6.
- No study poses a rational-points question on a curve of genus ≥ 2, so
  effective Mordell has no target here yet.

## PR #97's abc implies OpenAI's

OpenAI's theorem (quoted in `dec12_engines/abc/README.md`): for real ε > 0
and N = 1 + ⌈1/ε⌉, every coprime a + b = c has
c ≤ max{tow₆(10^15·N), rad(abc)^(1+ε)}.

Take m = ⌈1/ε⌉ and apply PR #97's inequality with exponent 1 + 1/(2m), whose
constant is K = 2^2^2^(24m+78). Write r = rad(abc).

- If r ≥ K^(2m), then K ≤ r^(1/(2m)), so c ≤ K·r^(1+1/(2m)) ≤ r^(1+1/m) ≤ r^(1+ε).
- Otherwise c ≤ K·r^(1+1/(2m)) < K·K^(2m+1) = K^(2m+2) = 2^((2m+2)·2^2^(24m+78)),
  far below tow₆(10^15·(1+m)).

The converse does not follow from this argument. `sizes/test_sizes.py` checks
the storey counts used.

## Powers of 2 and 3

hist0ria's atlas test 11 (not run before) asks to check Levi ben Gerson's
theorem beside the comma inequalities. [`commas/commas.py`](commas/commas.py)
does both: |2^a − 3^b| = 1 has only the solutions (1,1), (2,1), (3,2) for
a ≤ 4,000, and at each convergent p/q of log₂ 3:

| p/q | Gap d = \|2^p − 3^q\| | Factors of d | abc quality |
|---|---|---|---:|
| 8/5 | 13 | 13 | 1.2728 |
| 19/12 (Pythagorean comma) | 7,153 | 23 · 311 | 1.2359 |
| 65/41 | 420,491,770,248,316,829 | 19 · 29 · 17,021 · 44,835,377,399 | 1.0633 |
| 84/53 (Jing Fang, Mercator) | 40,432,553,845,953,101,497,907 | 11 · 467 · 11,979,433 · 657,030,219,467 | 1.0814 |
| 485/306 | 476 bits | not factored | ≥ 1.0154 |
| 24727/15601 | 24,712 bits | not factored | ≥ 1.0005 |

In every row the gap is larger than c/q², where c is the larger power. A
Baker-type theorem already guarantees d > c/q^κ for a fixed κ and all q,
without any hypothesis. abc would give only d > c^(1−ε) once c exceeds a
tower, which is weaker. The same holds for the {2, 3, 11} intervals in
bayt-al-hikma (Zalzal's 27/22, 12/11, 88/81). We did not check the value of
κ in the literature; that citation should be added before this is reused.

## Schanuel, zeta values and the other transcendence claims

- **Angles.** continuum (`pi-packing-covering-dichotomy`, PR #33, PR #35) and
  cave-expedition PR #40 item 409.1 prove that angles such as arccos(1/3) are
  irrational multiples of π. If cos θ is algebraic and θ/π is irrational,
  Schanuel applied to {iπ, iθ} gives that **π and θ are algebraically
  independent**, since e^(iπ) and e^(iθ) are algebraic. More generally any
  such angles that are linearly independent over ℚ together with π are
  algebraically independent. Each existing irrationality certificate becomes
  an independence certificate with no new computation. This would be a
  named-hypothesis extension of packages that now use no axioms.
- **Blackbody moments.** physics0 PR #21 keeps odd zeta values symbolic in
  I_m = m!·ζ(m+1). The OpenAI claim that the odd zeta values and π are
  algebraically independent would make "no closed form in π" a theorem.
- **Real exponential field.** `dec12_engines/real` already assumes Schanuel.
  continuum PR #49 and PR #51 certify boxes for rational models; a decision
  procedure for exp would matter only if exp or tanh closures were added.
- **Multiple zeta values.** A reader suggested running `dec12_engines/mzv`
  at weight 13 as a test of the claim. It is not one: exact relations only
  bound the dimension from above, and Brown (2012) already proved that
  Hoffman's elements span. The new claim is linear independence, which no
  relation computation can test. Weight 13 would test the engine only.
- **p-adic Schanuel, Leopoldt, Gross–Kuz'min, Mumford–Tate, Zilber–Pink,
  Vojta, Bombieri–Lang:** no counterpart anywhere in our repositories.

## Map by repository

Only links rated direct or plausible; everything else, including what was
searched and found empty, is in [`surveys/`](surveys/).

| Repository | Where | Link |
|---|---|---|
| math0 | `dec12_engines/abc`, PR #92 `certs/number-theory/diophantine` | Second abc constant; Szpiro's rational clause uses c₄, c₆, Δ and conductor, which the 19 certificates already compute |
| math0 | `studies/stepanov` | Add a comparison row for effective Roth; do not replace the table |
| math0 | PR #92 primality, class-group, Galois, Chebyshev suites; `results/oeis-a335012`; `studies/zeta-dbn-dini-inertia` | ERH, as tabulated above |
| math0 | PR #92 `diophantine/docs/torsion.md` | Uniform torsion bound would justify extending Mazur's 15 groups to number fields; the constant is Ackermann-sized, so no list follows |
| math0 | `studies/integer-mult/carbon-2026-11-13/cubic-general-frames-and-2adic-obstruction/PROOF.md`, Open Question 1 | Asks for an S-unit bound over ℚ(√1257) without a fixed prime set. Probably a surface question (Vojta) more than three-term abc; see next steps |
| math0 | `formal-claims-audit` project, `lean/Math0/Audit.lean`, `review/fidelity/` | The tool for auditing the 41 statements |
| continuum | `packages/pi-packing-covering-dichotomy`, PR #33, PR #35 | Schanuel: irrational angles become algebraically independent of π |
| continuum | `studies/galactic-shadow-duality` | ERH: deterministic Miller row |
| continuum | `periodic-table-invariants` Class A (3^53 > 2^84) | None: see "Powers of 2 and 3" |
| aletheia | `evidence/track-s93-openai-omega94-vs-vpvnp-forensics`, PR #153, PR #146, `atlas_retraction_gate.py` | Method for ingesting the claims. Gap: no status for "claimed, statement only" and no schema for "conditional on external claim X" |
| cave-expedition | `cartography/session2_verification_map.md`, PR #1, PR #40, `studies/formal-open-problem-atlas` | Replay plan for an earlier Alpöge archive; atlas for conditional results |
| hist0ria | `atlas/operators.md` §5 and test 11, `excavations/jing-fang-table` | Test 11 run here. abc adds nothing |
| bayt-al-hikma | `studies/exact-classical-harmonic-optical-contraction-witnesses` | Same family over {2, 3, 11}. abc adds nothing |
| physics0 | PR #21 `blackbody-planck-wien-stefan` | Odd zeta independence |
| astr0 | none | Alias exclusion in PR #12 is finite rational arithmetic |

## Notes on the 41 statements

Read from the Lean source without compiling it (no Mathlib here), so operator
precedence is our reading. Details per file in
[`statements_catalogue.md`](statements_catalogue.md).

- `FueterPolyaExplicit.lean` is not the Fueter–Pólya conjecture. It states
  that x^n + 3y^n is injective on ℚ² for odd n above a tower. The conjecture
  itself is `PairingUnique` in `FueterPolyaConjecture.lean`.
- Several conjuncts are implied by others in the same release:
  `AbcInequalityFields` (a) by (b); `SerreUniformityQuestion` (b) by (a);
  the six-exponential class-group bundle by the five-exponential one;
  `UniformMordellCount` by `UniformMordellCountSharp.Count`;
  `SzpiroConjecture.OverField` by `SzpiroConjectureSharp.OverField`.
- `AbcInequalityRationals` is not a formal corollary of `AbcInequalityFields`
  at F = ℚ: the number-field constant is worse.
- `FourTermEquation` excludes exponent 8 although its namespaces are named
  for the octic case.
- `SzpiroConjecture` uses a tame conductor capped at exponent 2, and over ℚ a
  hand-built conductor from Tate forms and Ogg's formula. Neither was checked
  against the standard definition.
- `SkolemPositivity` claims decidability of positivity for simple
  recurrences, order ≤ 5 and a "tame" family. It does not claim the full
  positivity problem.
- `TorsionConjecture` (i) bounds torsion over the compositum with all CM
  fields, which is stronger than the usual conjecture.
- `SharpMordellConjecture` (787 lines) is not the fixed-curve form
  h(P) ≤ (1+ε)d(P) + C. It bounds a height of a pointed curve uniformly over
  moduli; its genus 0, four-point case is an abc inequality.
- Several files use Mathlib's field-relative height without dividing by the
  degree (`FourTermEquation`, parts of the Bombieri–Lang files, the `*At`
  statements of `SharpMordellConjecture`). Compare constants with care.
- The largest unchecked risk is the long hand-made definitions: genus by
  Riemann–Roch, abelian varieties as group objects, general type by
  pluricanonical forms, Faltings height, Shimura varieties by Lie lattices.
  None was compared with the standard notion.
- `EffectiveMordellSharp.Siegel` covers genus 0 with three points at
  infinity, so it contains an S-unit bound linear in the log of the product
  of the primes in S: an abc-type inequality with exponent 3^(2^420) in
  place of 1 + ε. This is our derivation, not a statement in the file.

## Corrections found on the way

- bayt-al-hikma PR #28 (`studies/alkashi-iterative-cert/README.md`) calls
  sin 3° transcendental. It is algebraic, as is sin 1°. Not fixed here: the
  branch belongs to that PR.
- `dec12_engines/mzv` at weight 13 was proposed as a test of the Hoffman
  basis claim. It tests the engine only (see the transcendence section).

## What to do next

1. **Audit the statements.** Run math0's fidelity process over the 41 files:
   compile against pinned Mathlib, print each `Statement`, compare with the
   named conjecture, and run aletheia PR #153's vacuity classifier. The
   notes above are the starting list.
2. **Give the claims a status.** Add "claimed, statement only" to aletheia's
   provenance tags and a "conditional on" edge to the atlas, then load
   [`claims.json`](claims.json). Retraction then propagates if a claim fails.
3. **When proofs appear, replay them** with cave-expedition's stack
   (challenge file, solution file, comparator, banned `sorryAx`).
4. **State the cheap conditional corollaries** as labelled results: the angle
   independence theorem for continuum, the density for A335012, the
   deterministic-Miller row.
5. **Look at integer-mult Open Question 1.** It is the one place where a
   claim might answer a question we posed. A first reading, not checked:
   after the apolarity relation the three directions have two free
   parameters, and the requirement that the weights q_j lie in ℤ[1/2] is a
   {2}-integrality condition. That is a question about integral points on a
   surface, which is the territory of the Vojta and Bombieri–Lang claims
   (integral points are not dense) more than of three-term abc. Non-density
   alone would not show that r = 15 has no solution.
6. **Do not** rebase any certificate onto these claims yet.
