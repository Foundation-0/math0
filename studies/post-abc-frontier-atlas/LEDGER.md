# Ledger: what exists, and what is already taken

Status: inventory, read from pinned sources on 19 December 2026. Nothing here
was rebuilt. Use it before starting any target in `ATLAS.md`: if the statement
is in section B or C it is not new.

## Sources and pins

| Source | Pin | What it is |
|---|---|---|
| `lsernau/abc-lean` | commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16` (18 Dec 2026), Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, Apache-2.0 | Readable rewrite of the Alpöge–Anonymous–Claude proofs; `src/Theorems/*.lean` are the statements |
| Verification page of A. Sutherland | `math.mit.edu/~drew/alpoge-anon-claude/`, updated 16 Dec 2026; repository `AndrewVSutherland/alpoge-anon-claude` | 41 announced statements proved by 59 theorems in 56 files; 448 checks and 50 replays; axioms `propext`, `Classical.choice`, `Quot.sound`; 62 further theorems; 40 bridge theorems to Formal Conjectures |
| Statement archive | `alpo.ge/statements_only.tar.gz`, SHA-256 `8320c39d8c43ba74d4ba5d3b2e3bb87a6340764d1c2e5d923d3f99f848636796` | the 41 statements of 7 Dec |
| `google-deepmind/formal-conjectures` | head `836bc68` (19 Dec 2026), Lean 4.34.1 | 6,123 research statements; 2,341 marked open; 1,387 of those in AMS class 11 |
| `openai/math` | commit `d8a83e9` (14 Dec 2026) | 752 manuscripts in about 380 families from an unnamed internal model; README says about 42% formalised and `review: status: unchecked` |

Caveats that the verification page itself states and that every downstream use
inherits: 15 of the 41 statements are proved only for named parts; the
definitions of Shimura varieties, Faltings height and general type are
hand-written and not proved to match the textbook ones; "no person has read
the proof in full".

## A. Toolbox (theorem names in `abc-lean`, `Theorems.` prefix omitted)

**Zeta and L-functions.** `riemannHypothesis` (Mathlib's `RiemannHypothesis`);
`generalizedRiemannHypothesis` (every Dirichlet character, zeros with
`0 < Re s < 1`); `extendedRiemannHypothesis` (Dedekind zeta of every number
field); `artin_holomorphy`, `artin_holomorphy_riemannHypothesis`;
`dedekind_conjecture`; `brauer_conjecture`.

**abc.** `abc_explicit`: for coprime positive `a + b = c`,
`c ≤ exp(2^(2^(12n+89))) · rad(abc)^(1 + 1/(n+1))`. `abc_numberField_explicit`:
`h(x) ≤ (1 + ε)(rad(x) + log rootDiscr K) + 2^(2^((d+3)!^160 (n+2)²))`.
`abc_numberField_all_degrees`: uniform in the degree with error
`2^(18n+40) log rootDiscr + 2^(2^(12n+89)) (1 + log d)^(2^(6n+31))`; the
Granville–Stark form is explicitly not claimed. `abc_numberField_all_degrees_two`
(exponent `2 + ε`). Many-term abc; `unit_equation_finite`; Szpiro; Frey's height
conjecture.

**Diophantine approximation.** `roth`, `roth_effective` (threshold
`log y ≥ C(d, t)(1 + log L)`), `ridout`, `ridout_effective`,
`schmidt_subspace`, `schmidt_subspace_numberField`, `schmidt_subspace_effective`,
`thue`.

**Curves.** `mordell`, `mordell_uniform` (bound `ack 11 (g + d + 1)`),
`mordell_uniform_strong`, `mordell_effective`, `mordell_plane_curve_effective`,
`mordell_superelliptic_effective`, `fermat_curve_finite`; `siegel`,
`siegel_effective`, `siegel_hyperelliptic`, `siegel_elliptic`; Shafarevich for
curves, effective; sharp Mordell (Vojta's inequality for points of bounded
degree on curves).

**Higher dimension.** `vojta`, `vojta_truncated`, `vojta_all_degrees`,
`vojta_explicit`; `bombieri_lang`, `bombieri_lang_strong`,
`bombieri_lang_effective`, `bombieri_lang_explicit`, `bombieri_lang_uniform*`;
`lang_vojta`, `lang_vojta_effective`, `lang_special_set`, `kobayashi_lang`,
`lang_hyperbolic`, `lang_hyperbolic_effective`, `lang_hyperbolic_computable`;
Faltings's theorem on subvarieties of abelian varieties, Mordell–Lang,
effective forms; arithmetic Bogomolov–Miyaoka–Yau; Shafarevich for varieties.

**Abelian varieties and Shimura varieties.** `torsion_conjecture`,
`torsion_conjecture_explicit`, `torsion_conjecture_cm`; `serre_uniformity`
(large primes), explicit forms; Lang–Silverman with explicit constants and the
height gap; Zilber–Pink and André–Oort for pure and mixed Shimura varieties,
with effective and polynomial forms.

**Number fields.** `classGroup_torsion_le` (the ℓ-torsion conjecture) and an
explicit form; `card_numberFields_discr_le`; `malle_upper_bound` over `ℚ`;
discriminant multiplicity; fields unramified outside `m`.

**Other.** `erdos_szemeredi` (integers), iterated and three-set forms, number
fields with constant depending on the degree; `skolem_decidable`,
`skolem_explicit`, Skolem–Mahler–Lech explicit and computable; Positivity and
ultimate positivity for simple and tame recurrences; Fueter–Pólya and packing
polynomials.

## B. Taken by the release (do not report as new)

*Consequences in `abc-lean` itself:* Fermat–Catalan finiteness; Fermat for
large exponents; Beal finite; Pillai; weak Hall; `mordell_equation_finite`;
`mahler_waring` (qualitative); Erdős–Woods; infinitely many non-Wieferich
primes; `powerful_triples_finite`; `brocard_finite`; four-term equations and
diagonal surfaces for `N = 7` or `N ≥ 9`.

*The 62 further theorems on the verification page* include: uniform bounds on
preperiodic points; a polynomial torsion bound; Frey–Mazur over `ℚ` for
`p > 2^(2^161)` and over number fields; uniform endomorphism rings; rational
distance sets (at most `ack 12 5` points in general position; line or circle);
resolution of singularities in characteristic 0; transcendence for the
Ramanujan system; Büchi's problem over `ℤ`; powerful, perfect-power and square
values of polynomials; counts of integral points; elliptic primitive divisors;
power-free and squarefree values of polynomials in boxes, at primes, with power
saving, in short intervals; low-genus Fermat curves; octic equal sums;
seven-full sums; mixed-exponent four-term equations; asymptotic Fermat over
number fields; Goormaghtigh, effective; perfect powers in progressions; ten
explicit abc consequences (squarefree gap moments, powerful parts of products
of consecutive integers, consecutive powerful pairs, largest prime factor of
`n! + b` and `a^n + b`, non-Wall–Sun–Sun count).

*Formal Conjectures bridges done by the release:* `Buchi.buchi_problem`;
`ErdosUlamProblem.erdos_ulam_problem` (negation) and Solymosi–de Zeeuw;
`Erdos393`; `Erdos977.variants.factorial`; `Erdos398` (part); Fermat–Catalan,
Darmon–Granville, Beal (parts); Goormaghtigh (part); `ABC.abc` and variants;
`Erdos672` (part); `Erdos978` parts ii, iii; `Erdos367.parts.i`;
`Erdos935.parts.i`; `Erdos366` (part); `Erdos208.parts.i`; `Erdos145`; and
bridges for abc over `ℚ` and for ERH.

*This repository (`abc-erdos-closures`, `effective-abc-bounds`, `abc-curvature-rigidity`, `rational-abc-cutoff-constant` and `rational_abc_operator_peel` are on the default branch as of `7e3f336`; the others were in open pull requests when read):* `abc-erdos-closures` (sharpened constant
`⌊23n/2⌋ + 84`; Erdős #936, #977, #367, #935, #393, #364 finiteness;
Fermat–Catalan and Beal); `effective-abc-bounds` (Wieferich count, explicit
Hall and Pillai, Brocard `n ≤ 2^(2^101)`); `abc-curvature-rigidity` (slope-two
abc with `2^(2^70)`; `P⁺(2^n − 1)/n → ∞`; four-term equations `k = 7`, `k ≥ 9`);
`alpoge-oai-tower-fidelity-bridge`; `rational-abc-commentary`;
`rational-abc-cutoff-constant`; `rational_abc_operator_peel`.

### Missed by this inventory, found in review

The inventory above read the release, the rewrite, Formal Conjectures, two
Palomar entries and this repository's default branch. It did not read the
other repositories of the authors it was citing, nor this repository's open
pull requests. A reviewer of pull request #211 supplied what follows; each was
then checked by reading the source.

| What | Where | Bears on |
|---|---|---|
| Erdős 373 with no hypothesis, over OpenAI's Lean proof of abc | `markprizmic1-source/erdos373-lean`, first commit 13 December 2026 | `FC_COMPOSITIONS.md` row `erdos_373`; `studies/erdos-373-artin-closures` |
| The four Artin primitive root statements with no hypothesis, over OpenAI's Lean proof of the extended Riemann hypothesis | `markprizmic1-source/artin-lean`, first commit 13 December 2026 | `ATLAS.md` 0.1; the same study |
| Erdős 373 self-contained over `lsernau/abc-lean`, without the prime number theorem; Erdős 782, 939, 52 | pull request #224 of this repository (open; author's claim, not reproduced) | the same |
| abc with exact slope `11799/1600` in the exponent and per-index constants (`E(0) = 68`, `E(1) = 77`, `E(3) = 94`, `E(5) = 110`, against upstream `12n + 89`); a general lemma `projective_abc_of_Bexp` with arithmetic side conditions; a formal statement of why the stock vanishing step costs a quadratic in the Witt depth (`threshold_quadratic_m_wall`) | pull request #268 of this repository (open; its receipt reports a local build and replay) | `PRIZE_LADDER.md`; `ATLAS.md` 2.4 and 3.7; `lean/MahlerWaringSub75.lean` |

## C. Claimed in `openai/math` (weaker provenance; treat as claims)

"Lean" means the repository lists a Lean page for the family; the repository
has not been built here, and its own README warns that unformalised results
"could have issues".

| Family | Claim | Lean page |
|---|---|---|
| 384 | RH; ERH for Dedekind zeta; zeros of Dirichlet, finite-order Hecke and Artin L-functions on the line | yes |
| 383 | effective abc with a six-fold tower; abc over number fields; truncated Vojta for bounded degree; strong Bombieri–Lang; effective Zilber–Pink for mixed Shimura varieties | yes |
| 382 | Schanuel's conjecture over `ℂ`; algebraic independence of `e, π, log π, e^π, π^e`; four exponentials; `π, ζ(3), ζ(5), …` algebraically independent; Hoffman basis and Zagier's dimension conjecture; p-adic Schanuel on the exponential disc; Leopoldt and Gross–Kuz'min | yes; decidability of the real exponential field and Mumford–Tate are paper-only |
| 385 | Beal's conjecture and Fermat | yes; Erdős–Mollin–Walsh, Nagell–Ljunggren and signed rational Catalan are paper-only |
| 005, 017 | Catalan's constant irrational; irrationality exponent of `π` is 2 | yes |
| 007 | two-point Chowla with a power-of-log saving | yes |
| 003 | zero-free half-plane `Re s > 7/8` (superseded by 384) | yes |
| 002, 004, 006 | BSD formula when a Selmer corank is at most 1; Hilbert's tenth problem over `ℚ` undecidable; Goldfeld's conjecture | no |
| 029 | infinitely many primes with primitive root `a` for every admissible `a` | no |
| 032 | Hodge conjecture for CM abelian varieties | yes |
| 142 | deterministic factoring of polynomials over `F_p` without GRH | see catalogue |
| 159, 160, 182 | bounds in Szemerédi's theorem of quasi-polynomial type; van der Waerden lower bounds; square-difference-free sets | see catalogue |

Not found in that catalogue (so not taken by it): twin primes, Goldbach,
Legendre, pair correlation, Collatz, Cohen–Lenstra, Sato–Tate effective, Waring
`g(k)`, Brocard, perfect cuboid, Littlewood's conjecture, Lehmer's problem,
odd perfect numbers, sum-product over the reals, decidability of two-variable
Diophantine equations.

Consequences for `ATLAS.md`: if family 382 survives review, Tarski's problem on
the real exponential field (decidable under Schanuel, Macintyre and Wilkie
1996) becomes a formalisation target, and Formal Conjectures already carries
the conditional statement `isDecidable_completeTheory_realExp_of_realSchanuelConjecture`.
If family 385 survives, the Fermat–Catalan and Beal rows of the release are
superseded by complete statements. I have not relied on any family-38x claim
anywhere in this study.
