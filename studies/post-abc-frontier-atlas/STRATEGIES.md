# Strategies: how I would attack the frontier that opened in December 2026

Status: research strategy. These are my own proposals, written so that each can
be started on Monday and killed by a specific test. Nothing here is a result
unless it points to a file that says so. Inputs taken from the release are
source claims: I read the statements, I did not rebuild the proofs.

The order is by expected value per unit of work, highest first.

---

## 1. Read the bounds for their shape, not their size

The reflex on seeing `exp(2^(2^(12n+89)))` or `ack 9 (g + 1)` is to file the
result under "effective in principle". That reflex hides the most usable
feature of the release: several bounds are *polynomial in the input* with a
fixed, ridiculous exponent.

- `siegel_effective`: `log |x| ≤ (225 δ³)^(2·10⁸) (H + …) + (225 δ³ (1 + log d))^(10¹⁵)`.
- `mordell_effective`: `h(P) ≤ (15 δ)^(2·10⁸) (H + log rootDiscr) + (15 δ (1 + log d))^(10¹⁵)`.
- `skolem_explicit`: first zero at index at most `tower 4 (k + 121) · (H + 1)^(2k (2k⁴)!)`,
  polynomial in `H` for fixed order.
- `roth_effective`: the threshold is `log y ≥ C(d, t) (1 + log L)`, linear in
  the height of the algebraic number.
- `abc_numberField_all_degrees`: the error term is `C (1 + log d)^E`, polylogarithmic
  in the degree of the field.

A bound that is polynomial in the input, whatever the exponent, moves a problem
from "decidable" into a complexity class. `CURVES_SHORT_CERTIFICATES.md` does
this for integer points on curves (two-variable Hilbert's tenth problem:
decidable, and in NP off a genus-0 corner). The same reading should be applied
to every file of the release. Concretely, go through `src/Theorems/*.lean` and
for each explicit bound record three things: which parameters it is polynomial
in, which it is tower-like in, and what decision problem it therefore places in
which class. I expect at least these to fall out:

1. Rational points on plane curves of genus at least 2: existence in NP
   (Theorem D of the note above).
2. The Skolem problem at fixed order in `NP^RP` (certificate: the index in
   binary; verification: zero-test a compressed linear recurrence term). The
   literature has this only under the Skolem conjecture and p-adic Schanuel.
3. Thue, Thue–Mahler, superelliptic, and unit equations in two unknowns: the
   same "polynomial bit-length" statement, which Baker's method never gave
   (Baker bounds are exponential in the height on the logarithmic scale for
   some parameters).
4. Hyperbolic varieties: `lang_hyperbolic_computable` gives a computable height
   bound for rational points on any projective variety that is Kobayashi
   hyperbolic. For the families where hyperbolicity is a theorem (general
   hypersurfaces of large degree: Brotbek, Deng, Demailly; Fermat-type
   examples), "list all rational points" is now an algorithm.

*Why it matters beyond bookkeeping.* A polynomial bound is a falsifiable
prediction about every curve in every table. The release's statements have
hand-written definitions that nobody has proved equivalent to the textbook
ones; the cheapest serious audit is to throw extremal data at the polynomial
bounds. Large integral points on `y² = x³ + k`, on Thue curves with large
regulators, on genus-2 curves from the LMFDB: each either sits under the bound
or refutes a formal statement.

*Kill:* one curve with `2g + n > 2` and an integral point above the bound.

## 2. Do not improve abc; extract certificates for the instance

The prize ladder (`PRIZE_LADDER.md`) shows that no realistic improvement of the
general abc constant reaches any search limit. But each famous finite problem
involves one thin family of triples, and the general proof is being asked to
do far more than the family needs.

**2a. Waring endgame.** The whole of Waring's problem for `g(k)` is the
inequality `‖(3/2)^k‖ > (3/4)^k` for `k > 471,600,000`. Padé approximants to
`(1 − z)^k`-type binomial series give `‖(3/2)^k‖ > 0.5803^k` for all large `k`
with explicit thresholds (Beukers 1981: `2^(−0.9k)` for `k > 5000`; Dubickas;
Habsieger 2003; Zudilin 2007). The needed constant is 0.75. Two facts make me
think the gap is attackable now.

- The classical proofs use one auxiliary construction at the two primes 2 and 3
  and the archimedean place, and lose at the place where the Padé remainder is
  estimated trivially. The release's proof of abc is, at its core, a recipe for
  building auxiliary functions that vanish to high order *in Witt coordinates*
  (`New/WittVanishing`), which is a p-adic vanishing condition that Padé
  constructions never impose. A hybrid, the hypergeometric Padé approximant
  with extra vanishing imposed in the 2-adic and 3-adic Witt coordinates of
  `(3/2)^k`, is a finite-dimensional linear algebra problem for each `k` range.
- `studies/stepanov` already synthesises auxiliary polynomials with prescribed
  vanishing and certifies irrationality measures exactly. It is the right
  engine. The experiment: for the family `3^k + s = (q + 1) 2^k`, search for
  auxiliary polynomials `P(x, y)` of bidegree `(a k, b k)` vanishing to order
  `c k` at `(3, 2)`-adic approximations, and read off the exponent `θ` in
  `‖(3/2)^k‖ > θ^k`. Reproduce 0.5803 first. Then add Witt-coordinate
  conditions and see whether `θ` moves.

*Kill:* the reproduced Padé exponent does not move at all under the extra
conditions for parameters up to the size the engine can handle. That would be a
clean negative result worth recording.

**2b. Witt–Chabauty.** Chabauty–Coleman bounds points on a curve using one
prime and the p-adic integrals of regular differentials; it fails when the rank
is at least the genus. Quadratic Chabauty and Lawrence–Venkatesh extend it by
using more p-adic structure. The release's Mordell proof uses, per its own
head comments, "Witt coordinates at one large prime [that] act as derivatives".
For a specific curve the general proof's diagonal argument is unnecessary: one
can search directly for the object it proves to exist (a jet-vanishing section
at a chosen prime). If found, it is a certificate that bounds the heights of
rational points on *that* curve by something small, checkable independently of
the 44,000-module proof. Targets where existing methods are stuck and a table
entry is missing: non-split Cartan modular curves `X_ns^+(p)` for the next open
primes, genus-3 Picard curves of rank at least 3, the remaining generalized
Fermat signatures.

The study `rational-abc-commentary` (open pull request #147, not yet on the default branch) already proposes the first step:
"an exact certificate checker" for the tuple `{h, δ, q₁, q₂, κ, nodes}`. I
would promote that from a suggestion to the main line: the certificate format
is the interface between the unreadable proof and usable mathematics.

*Kill:* for the simplest curve where Chabauty already works (rank less than
genus), the extracted certificate is not smaller than the generic bound.

## 3. Harvest with a hypothesis-flavour matrix

Hundreds of published theorems begin "assume GRH" or "assume abc". They are not
all unlocked, and telling which are is mechanical once the flavour is recorded.
The matrix I used:

| Hypothesis as used in the paper | Proved? | Where |
|---|---|---|
| RH for `ζ` | yes | `Theorems.riemannHypothesis` |
| GRH for Dirichlet `L(s, χ)` | yes (zeros in the open strip) | `Theorems.generalizedRiemannHypothesis` |
| GRH for Dedekind `ζ_K`, all `K` | yes | `Theorems.extendedRiemannHypothesis` |
| Artin holomorphy; RH for Artin L-functions | yes | `Theorems.artin_holomorphy_riemannHypothesis` |
| GRH for Hecke L-functions of finite order | follows from Dedekind/Artin by class field theory (factorisation of `ζ_L`); claimed separately in `openai/math` family 384 | check before use |
| GRH for Hecke Grössencharacters of infinite order (CM forms) | **no** | — |
| GRH for `L(E, s)`, modular forms of weight at least 2, symmetric powers, Rankin–Selberg | **no** | — |
| Pair correlation, simple zeros, linear independence of zeros | **no** | — |
| abc over `ℚ`, any fixed `ε` | yes | `Theorems.abc_explicit` |
| abc over number fields with error `(1 + ε) log rootDiscr` (bounded degree) | yes | `Theorems.abc_numberField_explicit` |
| Uniform abc of Granville–Stark (coefficient `1 + ε` on the discriminant, uniform in degree) | **no**: the uniform statement has coefficient `2^(18n+40)` | `Theorems.abc_numberField_all_degrees` says so |
| Vojta for points of bounded degree, truncated | yes, as stated there | `Theorems.vojta_truncated` |
| Bombieri–Lang; Lang–Vojta; uniform versions | yes, with hand-written "general type" | `Theorems.bombieri_lang_*` |
| Zilber–Pink for pure and mixed Shimura varieties | yes, with hand-written Shimura data | `Theorems.ZilberPink` |
| BSD, finiteness of Sha, Tate, Hodge | no (partial claims in `openai/math`, mostly paper-only) | — |

Three harvests I checked against the literature today and consider solid:

- **`x² + y³ = z¹¹`.** Freitas, Naskręcki and Stoll (Compositio 2020) determine
  all primitive solutions assuming GRH, which they need only "to show
  correctness of the computation of the class groups of five specific number
  fields of degree 36". That is GRH for Dedekind zeta functions. The theorem is
  now unconditional: the primitive solutions are the trivial ones and
  `(±3, −2, 1)`.
- **Every class-group and unit-group computation "correct under GRH".** PARI,
  Magma and Sage certify class groups with Bach's bound, which is a theorem
  under GRH for Dedekind zeta functions. Every table and every paper that says
  "class groups were computed assuming GRH" is unconditional. This includes
  2-descent rank computations.
- **The Elkies curve of rank at least 28.** Klagsbrun, Sherman and Weigandt
  (Math. Comp. 2019) prove the rank is exactly 28 "subject only to GRH". From
  the abstract the 2-descent needs the class group of a cubic field (Dedekind
  GRH, now available), and the statement about analytic rank needs GRH for
  `L(E, s)` (not available). The algebraic statement "rank exactly 28" should
  now be unconditional. Someone should read section by section and confirm
  which GRH the descent uses; if confirmed, the same applies to the 2024 curve
  of rank at least 29.

And the trap list, which matters as much: Ono–Soundararajan on Ramanujan's
ternary form, Rouse's 451 theorem, Mestre-type rank bounds, effective
Sato–Tate, Rubinstein–Sarnak prime races. All need a hypothesis in the "no"
rows. `ATLAS.md` Tier 1 has the longer lists, with what I verified marked.

*How to run it as a programme.* One row per paper: result, hypothesis as
printed, flavour, verdict, the URL read. Then for each "yes" row, one of three
actions: record (a sentence in a ledger), bridge (a Lean theorem whose
hypothesis is discharged by the upstream name), or compute (the unconditional
statement makes a finite computation decisive).

## 4. Close what is already implied by two existing formal artefacts

Several formal statements are open only because nobody has composed two proofs
that exist. `ATLAS.md` Tier 0 lists them. The best one:

**Artin's primitive root conjecture.** In `google-deepmind/formal-conjectures`
(head `836bc68`, 19 December) the statement `artin_primitive_roots.parts.i` is
marked open, while `conditional_artin_primitive_roots.parts.i` and `.parts.ii`
are marked solved with a formal proof in the Palomar registry, under
`HooleyHypothesis a`, which is by definition `ExtendedRiemannHypothesis` for
the splitting fields of `X^k − a`. Formal Conjectures' `ExtendedRiemannHypothesis K`
unfolds to exactly the statement of `Theorems.extendedRiemannHypothesis K` with
the arguments in a different order. So Artin's conjecture, with the density, is
one `fun` away, once both developments are built on a common Mathlib. The work
is version alignment (Formal Conjectures is on Lean 4.34.1, abc-lean on 4.36.0),
not mathematics.

## 5. The next L-functions: a staircase beyond Artin

The release proves RH for L-functions of Galois representations with finite
image. The first step beyond is the smallest one, and I would take the steps in
this order.

1. **Hecke Grössencharacters** (CM elliptic curves such as `y² = x³ − x`, CM
   newforms). These are abelian, of infinite order, and are the L-functions of
   CM motives. Consequences if proved: Hecke's equidistribution of Gaussian
   primes in sectors with square-root error (primes `a² + b²` with
   `|arg(a + bi) − θ| < x^(−1/2 + ε)`), Lang–Trotter for CM curves with sharp
   error, and the first case of GRH for an elliptic curve.
2. **Modular forms of weight at least 2**, where continuation is known. This is
   the unlock for Ono–Soundararajan, the 451 theorem, analytic rank bounds, and
   effective Sato–Tate once symmetric powers are included.
3. **General motivic L-functions**, conditional on continuation.

Why I think step 1 is a method question and not a new-idea question: the team's
own audit `studies/stream-alpoge-deligne-audit098r` examined a short proof of
Deligne's bound "after Alpöge" and found the main argument sound. Deligne's
bound is the Riemann hypothesis for sheaves with *infinite* monodromy over
finite fields. So the function-field version of the method already passes from
finite to infinite monodromy. The task is to locate that step in the audited
proof and ask what its analogue is in the number-field proof, where the height
on the space of filtrations replaces intersection numbers.

*Kill:* the step in the short proof of Deligne's bound that handles infinite
monodromy uses a tool with no arithmetic analogue in the release (for example
a Rankin–Selberg squaring that needs a geometric Frobenius acting on
cohomology). Then record the wall precisely.

## 6. Sum-product over the reals is a uniformity statement

The release proves Erdős–Szemerédi for integers and in number fields with a
constant `tower 9 (700 h² (n + 1) + d + 1)` that depends on the degree `d` of
the field, and says plainly that nothing is claimed for real or complex sets.

Observation (standard transfer, N0): a finite set `A ⊂ ℂ` has a model
`A' ⊂ ℚ̄` with the same `|A'| = |A|`, `|A' + A'| = |A + A|`, `|A' A'| = |A A|`.
Reason: the coincidences `a_i + a_j = a_k + a_l` and `a_i a_j = a_k a_l` define a
variety over `ℚ`, the non-coincidences an open subset, and a nonempty
constructible set over `ℚ` has a `ℚ̄`-point (for real sets, a real algebraic
point, by Tarski–Seidenberg). The degree of the model is not bounded.
Therefore:

    Erdős–Szemerédi over ℂ  ⟺  Erdős–Szemerédi in number fields, uniformly in the degree.

So the real conjecture is exactly the removal of `d` from the constant. This
reframes a famous combinatorial problem as a question about one parameter in
one Lean file. First step: find where `d` enters `erdos_szemeredi_explicit`. If
it enters through abc over number fields, then
`abc_numberField_all_degrees` (polylogarithmic in `d`, but with a discriminant
coefficient `2^(18n+40)` instead of `1 + ε`) is the tool to substitute, and the
question becomes whether the sum-product argument tolerates a large coefficient
on the discriminant. If it enters through a subspace-theorem count, the
Evertse–Schlickewei–Schmidt bound is uniform in the field and the dependence
may be removable.

*Kill:* `d` enters through an estimate that is false uniformly (a family of
fields where the intermediate statement fails).

## 7. Correlations of primes: the "more than two factors" question

By its head comments the proof of RH bounds sums over primes "by an inequality
like Castelnuovo–Severi's", which over function fields is positivity on the
surface `C × C`. Over function fields the theorems beyond RH (Chowla and twin
primes over `F_q[T]`, Sawin and Shusterman) come from cohomology of
higher-dimensional varieties built from more than two copies. The continuum
study `arithmetic-places-and-pi-unit` extracted the same question from the
OpenAI route: "what can play the part of the determinant when a tensor has more
than two indices". The release's Seed (`New/Seed/Main.lean`) is a statement
about four-point configurations of a tensor functional whose induced metric is
not a tree metric.

The conjecture I would test: the height on filtrations admits a `k`-fold
version whose positivity bounds `k`-point correlations of the von Mangoldt
function to square-root accuracy, with `k = 2` the proved case. The first test
is not a proof but a calculation: write the `k = 2` inequality in the explicit
form the release uses, specialise to the function-field case, and check that
for `k = 3` the analogous expression reproduces the known function-field
bound. `openai/math` family 007 claims two-point Chowla with a power-of-log
saving; that is far weaker than what a positivity argument would give and is a
useful external benchmark.

This is the only route I see from the new methods toward twin primes or
Goldbach, and I rate it as a long shot. The parity barrier is not obviously
relevant to it, because the function-field proofs do not go through sieves.

*Kill:* the `k = 3` expression is not sign-definite in the function-field
model.

## 8. Audit before building: three definitions carry everything

The verification notes say that the definitions of Shimura varieties, Faltings
height and general type are hand-written and not proved equivalent to the
textbook ones, and that "no person has read the proof in full". Everything in
Tier 0 and Tier 1 inherits this. The audits with the best ratio of assurance
to work:

1. Sanity lemmas for `IsGeneralType`: curves of genus 0 and 1 are not of
   general type, curves of genus at least 2 are, products and blow-ups behave.
   The release has a `Sanity.lean`; extend it with adversarial cases.
2. Extremal-data tests of the polynomial bounds (strategy 1).
3. Cross-proof agreement: `openai/math` proves overlapping statements by a
   different route (tensor geometry) with different definitions. Where both
   have Lean statements, prove them equivalent or exhibit the difference. The
   study `alpoge-oai-tower-fidelity-bridge` (open pull request #98, not yet on the
   default branch) started this for abc; the
   Riemann, Vojta and Zilber–Pink statements are next.

## 9. What I think is *not* newly reachable

Stated so that effort is not spent there on the strength of the general mood.

- Legendre, Andrica, Oppermann, Cramér: RH gives gaps `O(√p log p)` and no more.
- Twin primes, binary Goldbach, Bunyakovsky, Schinzel, Bateman–Horn: untouched,
  except through strategy 7.
- Emptiness (as opposed to finiteness) of exceptional sets from abc: Brocard,
  three consecutive powerful numbers, Erdős–Woods exceptions, Wieferich
  density. The ladder shows why.
- BSD and Sha in general, ranks of elliptic curves, genus-1 decidability over
  `ℚ`.
- Problems in additive combinatorics and Ramsey theory with no Diophantine
  content.
- Collatz, odd perfect numbers, normality of constants.

The companion file `ATLAS.md` turns the above into a tiered list of targets
with inputs, first steps and kill tests.
