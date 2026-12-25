# Atlas: targets that became reachable in December 2026

Status: a map, not a set of results. Each entry says what the target is, what
makes it reachable now, the first concrete step, and what would kill it.
Provenance tags per entry:

- `verified`: checked in this study (script or Lean in this directory).
- `source_claim`: read from a pinned source and not rebuilt here. All theorems
  of `lsernau/abc-lean` (commit `6b1a33c`) are in this class for this study.
- `checked-lit`: I looked the reference up on 19 December 2026 and the summary
  I read supports the sentence.
- `recall`: from memory. Verify before relying on it.
- `hypothesis`: my own proposal.

Novelty is N0 everywhere unless stated: I have not done the prior-art searches
that a higher label requires.

Tiers: **0** compose two existing formal proofs; **1** a published theorem
whose hypothesis is now a theorem; **2** a new statement with a short proof
from the release; **3** a research programme. `LEDGER.md` lists what is already
taken, so that nothing below is rediscovered work.

---

## Tier 0. Already true, waiting to be composed

| # | Target | The two pieces | Step | Tag |
|---|---|---|---|---|
| 0.1 | Artin's primitive root conjecture: for `a` not a square and not `−1`, the primes with primitive root `a` have positive density, with the Artin-constant formula (Formal Conjectures `artin_primitive_roots.parts.i`, `.parts.ii`, two variants; all marked open) | Palomar registry entry `PALOMAR-2026-12-09-000042` proves them under `HooleyHypothesis a`; `Theorems.extendedRiemannHypothesis` proves that hypothesis for every number field | Build both on one Mathlib; the bridge is `fun Z ⟨hd, he⟩ s hp hl hz => extendedRiemannHypothesis K hd he hz hp hl` | done: compiled in `studies/erdos-373-artin-closures` (local build; see its `BUILD_RECEIPT.txt`) **Correction after review:** this was already closed in public on 13 December 2026, over OpenAI's library, in `markprizmic1-source/artin-lean`. The build named here is a second one over a different library. |
| 0.2 | Formal Conjectures `ERH.extended_riemann_hypothesis`, still marked open at head `836bc68` | same bridge | one line | `source_claim`; the verification notes list an ERH bridge as done separately, so this is a stale marker |
| 0.3 | `erdos_233.variants.upper_bound` (sum of squared prime gaps under RH), `cramer_conjecture.variants.conditional_rh` (`p_{n+1} − p_n = O(√p log p)`), `Mills.lower_bound_of_RH`, `ChebyshevBias.knapowski_turan_natural_density_false` (under GRH) | each is marked solved with a formal proof taking RH or GRH as a hypothesis; RH and GRH are proved | discharge the hypothesis; record the unconditional theorems | `source_claim` |
| 0.4 | Robin's inequality `σ(n) < e^γ n log log n` for `n > 5040`; Lagarias's inequality `σ(n) ≤ H_n + e^(H_n) log H_n`; positivity of all Li coefficients; Nyman–Beurling density; Weil positivity | Formal Conjectures `Paper/RiemannHypothesisEquivalents.lean` has the five equivalences with formal proofs | apply each equivalence to `riemannHypothesis` | `source_claim` |
| 0.5 | Our own conditional results: `studies/erdos-open-progress/erdos-1142` Theorems 1–2 ("conditional on ERH for Dedekind zeta functions") | the hypothesis is `Theorems.extendedRiemannHypothesis` | restate as "unconditional relative to the upstream theorem", in the wording `abc-erdos-closures` uses | `source_claim` |
| 0.6 | Our own ineffective inputs: `erdos_699` uses Ridout ("this finiteness result is ineffective"); `erdos_677` uses Thue–Siegel; `erdos_243` uses Siegel's `L(1, χ) ≫ k^(−ε)`; `erdos-647` keeps a possible exceptional character | `Theorems.ridout_effective`; classical Baker for Thue; GRH gives `L(1, χ) ≫ 1/log log k` effectively and removes exceptional characters | rerun each argument with the effective input and see what explicit statement comes out. For #699 the remaining indices `3, 4, 5, 6, 8` become a finite problem with an explicit, if enormous, bound | `hypothesis` on what comes out |
| 0.7 | Stale labels: about twenty Formal Conjectures statements still marked open that the release or `studies/abc-erdos-closures` already closes (`ABC.abc`, `erdos_936` variants, `erdos_977.variants.factorial`, `erdos_393`, `erdos_935.parts.i`, `erdos_367.parts.i`, Fermat–Catalan, the extended Riemann hypothesis, Büchi, and others) | proofs exist | a pull request to Formal Conjectures that flips the labels and cites the proofs | `source_claim` for the release's bridges, `verified` present on this repository's default branch; `FC_COMPOSITIONS.md` §A |
| 0.8 | One step left: `erdos_373` (closed before this atlas: `markprizmic1-source/erdos373-lean`, 13 December 2026, over OpenAI's library; also pull request #224 of this repository, self-contained over `lsernau/abc-lean`; a third build is in `studies/erdos-373-artin-closures`), `erdos_935.parts.iii`, `Catalan.pillais_conjecture` (already implied, with a bound, by `weighted_pillai_explicit_bound` in `studies/effective-abc-bounds`; the Formal Conjectures form is in `studies/erdos-373-artin-closures`), `SerreUniformity.serre_uniformity` | a formal proof from abc in Formal Conjectures or in this repository, and `fc_abc`; or an upstream theorem of the same name | apply, rename, or compare definitions | `verified` that both halves exist; `FC_COMPOSITIONS.md` §B |
| 0.9 | `density_hypothesis_zeta_zeros` in Formal Conjectures | `riemannHypothesis` plus the classical bound `N(T) ≪ T log T` | formalise the zero count | `hypothesis`; `FC_COMPOSITIONS.md` §B |

*Kill for the tier:* a definitional mismatch found when the two developments
are actually built together.

## Tier 1. Published theorems whose hypothesis is now proved

Use the flavour matrix in `STRATEGIES.md` §3. "U" means unconditional now.

### 1A. From GRH for Dedekind zeta functions and Artin L-functions

| # | Result | Reference | Verdict | Tag |
|---|---|---|---|---|
| 1.1 | All primitive solutions of `x² + y³ = z¹¹` | Freitas, Naskręcki, Stoll, Compositio 2020 (arXiv:1703.05058) | U: GRH was needed only for class groups of five fields of degree 36 | `checked-lit` |
| 1.2 | Class groups, regulators and unit groups computed with Bach's bound are correct; so are the 2-descents built on them | Bach 1990; Belabas, Diaz y Diaz, Friedman 2008 | U | `recall` for the references, the logic is direct |
| 1.3 | The Elkies curve has rank exactly 28 | Klagsbrun, Sherman, Weigandt, Math. Comp. 2019 (arXiv:1606.07178) | U for the algebraic rank if the descent uses only number-field GRH; the analytic-rank statement needs GRH for `L(E, s)` and is not unlocked | `checked-lit` on the abstract; needs a section-level read |
| 1.4 | Miller's primality test is deterministic and polynomial: the least witness is below `2 log² n` | Miller 1976; Bach 1990 | U (GRH for Dirichlet L-functions) | `recall` |
| 1.5 | A number ring with infinitely many units is Euclidean if and only if it is a principal ideal domain | Weinberger 1973 | U (GRH for Dedekind zeta functions) | `recall` |
| 1.6 | Euler's 65 idoneal numbers are all of them | Weinberger 1973 | U; Formal Conjectures already marks it solved | `source_claim` |
| 1.7 | Effective Chebotarev with square-root error; least prime ideal in a conjugacy class below `(4 log d_L + 2.5 n_L + 5)²` | Lagarias, Odlyzko 1977; Bach, Sorenson 1996 | U | `recall` |
| 1.8 | Serre's theorem that the primes `p` with `E(F_p)` cyclic have a density given by an explicit formula; Lang–Trotter upper bounds of Serre and Murty–Murty–Saradha; Serre's `O((log N)²)` bound for the least prime distinguishing two non-isogenous elliptic curves | Serre 1976, 1981; Murty, Murty, Saradha 1988 | U where the proof uses Chebotarev in division fields only | `recall` |
| 1.9 | Artin's conjecture in number fields and for higher rank; primitive points on elliptic curves | Lenstra 1977; Gupta, Murty 1986 | U for the parts that use Dedekind GRH only | `recall` |
| 1.10 | The GRH discriminant lower bounds of Odlyzko, Serre and Poitou, and everything proved with them: class number one for real cyclotomic fields of prime conductor up to 151, non-existence theorems for abelian varieties with prescribed reduction | Odlyzko 1976–1990; J. Miller 2014; Schoof 2005; Brumer, Kramer | U | `recall` |
| 1.11 | Hilbert's Nullstellensatz over `ℤ` is in the polynomial hierarchy (in AM) | Koiran 1996 | U | `recall` |
| 1.12 | Knottedness is in NP; recognising the 3-sphere is in coNP | Kuperberg 2014; Zentner 2018 | U (both use Koiran) | `recall` |
| 1.13 | Imaginary quadratic fields with class group of exponent at most 5, complete lists | Weinberger 1973; Boyd, Kisilevsky 1972; Elsenhans, Klüners, Nicolae 2020 | U | `recall` |

### 1B. From RH and GRH for Dirichlet L-functions

| # | Result | Reference | Verdict | Tag |
|---|---|---|---|---|
| 1.14 | `|π(x) − li(x)| < √x log x / (8π)` for `x ≥ 2657`; `|ψ(x) − x| < √x log² x / (8π)` for `x ≥ 73.2` | Schoenfeld 1976 | U | `recall` |
| 1.15 | A prime in `(x, x + (22/25)√x log x]` for `x ≥ 4`; hence a prime between consecutive cubes for every `n` after a finite check | Carneiro, Milinovich, Soundararajan 2019; Dudek 2016 | U | `recall` |
| 1.16 | The de Bruijn–Newman constant is exactly 0 | RH is `Λ ≤ 0`; Rodgers and Tao 2018 proved `Λ ≥ 0` | U | `recall` |
| 1.17 | Least prime in an arithmetic progression at most `(φ(q) log q)²`; least quadratic non-residue below `log² p` up to constants | Lamzouri, Li, Soundararajan 2015; Ankeny 1952 | U | `recall` |
| 1.18 | Character sums `≪ √q log log q`; `L(1, χ)` between `c / log log q` and `c' log log q` | Montgomery, Vaughan 1977; Littlewood 1928 | U | `recall` |
| 1.19 | Goldbach exceptional set of size `O(x^(1/2 + ε))`; every large even number is a sum of two primes and at most 7 powers of two | Hardy, Littlewood 1924; Heath-Brown, Puchta 2002; Pintz, Ruzsa 2003 | U | `recall` |
| 1.20 | Sharp conditional moment bounds for `ζ` on the critical line; `M(x) ≪ √x exp((log x)^(1/2) (log log x)^c)`; Lindelöf | Soundararajan 2009; Harper 2013 | U | `recall` |

### 1C. Not unlocked (do not spend time here)

| Result | Why not |
|---|---|
| Ramanujan's ternary form `x² + y² + 10z²` represents all odd integers above 2719 (Ono, Soundararajan 1997); Rouse's 451 theorem; Lemke Oliver's regular ternary forms | need GRH for L-functions of weight-2 newforms |
| Analytic rank bounds, Mestre's conductor bounds, effective Sato–Tate | need GRH for `L(E, s)` and symmetric powers |
| Prime number races with logarithmic densities (Rubinstein, Sarnak) | need linear independence of zeros |
| Montgomery's pair correlation; all zeros simple | not implied by RH |
| Granville–Stark: no Siegel zeros from uniform abc | needs coefficient `1 + ε` on the discriminant; in any case superseded by GRH |

### 1D. From abc, Vojta, Bombieri–Lang, Zilber–Pink (all `recall`; check each against `LEDGER.md` before starting)

| # | Result | Reference | Note |
|---|---|---|---|
| 1.21 | There is no algorithm to decide whether a system of diagonal quadratic equations over `ℤ` has a solution | Büchi's problem implies it (Büchi, 1970s; Lipshitz 1990; survey by Pasten, Pheidas, Vidaux 2010); `Buchi.buchi_problem` is bridged by the release | A strengthening of the negative solution of Hilbert's tenth problem. Tier 1 as mathematics; a pleasant formalisation target given Mathlib's MRDP progress |
| 1.22 | Infinitely many non-Wieferich primes in every admissible arithmetic progression | Graves, Murty 2013 | upstream has the count without progressions |
| 1.23 | Greenberg's conjecture `λ = μ = 0` for infinitely many real quadratic fields, for each prime | Ichimura 1998 | check the exact abc form used |
| 1.24 | Dynamical Zsigmondy: all but finitely many terms of a rational orbit have a primitive prime divisor | Gratton, Nguyen, Tucker 2013 | abc over number fields |
| 1.25 | Uniform boundedness of preperiodic points for polynomials; finite index of arboreal Galois representations for cubic polynomials | Looper 2019–2021; Bridy, Tucker 2019 | the release lists a uniform preperiodic bound of Morton–Silverman type; compare statements |
| 1.26 | Squarefree values of multivariable polynomials with the expected density | Poonen 2003 | upstream has boxes and primes; compare |
| 1.27 | Gaps between integers with the same radical; Dressler's conjecture type statements | Cochrane, Dressler 1999 | not in the release's list |
| 1.28 | Pell equations in polynomial families solvable for only finitely many parameters; relative Manin–Mumford | Masser, Zannier 2010–2020; follow from Zilber–Pink in mixed Shimura varieties | many cases were already unconditional |
| 1.29 | Finitely many perfect cuboids outside curves of genus at most 1 on the cuboid surface, with explicit height bound; same for the rational distance problem for the unit square | Bombieri–Lang for surfaces (van Luijk's thesis for the cuboid surface; Stoll, Testa 2010) | effective now: `Theorems.bombieri_lang_effective`, `lang_special_set`. Does not decide existence |

### 1E. Ineffective theorems that are now effective

| # | Classical statement | Was ineffective because | Now |
|---|---|---|---|
| 1.30 | `‖(3/2)^k‖ > e^(−εk)` for large `k` (Mahler 1957); Waring's ideal `g(k)` for large `k` | Ridout | explicit threshold: `lean/MahlerWaring.lean` (`verified`, with abc as hypothesis) |
| 1.31 | S-unit equations `x₁ + … + x_n = 1`, `n ≥ 3`: finitely many non-degenerate solutions (Evertse; van der Poorten, Schlickewei) | Subspace theorem; only the number of solutions was bounded | heights bounded: `Theorems.schmidt_subspace_effective` |
| 1.32 | Norm form equations (Schmidt 1972); decomposable form equations (Evertse, Győry) | Subspace theorem | effective; hence decision procedures |
| 1.33 | Growth of linear recurrences `|u_n| ≥ |α|^(n(1 − ε))` | Subspace theorem | effective; upstream used it for Skolem and Positivity |
| 1.34 | `gcd(a^n − 1, b^n − 1) ≤ e^(εn)` (Bugeaud, Corvaja, Zannier 2003); Pisot's d-th root conjecture (Zannier 2000); Hadamard quotient theorem | Subspace theorem | effective |
| 1.35 | Automatic irrational numbers are transcendental; complexity `p(n)/n → ∞` for algebraic irrationals (Adamczewski, Bugeaud 2007) | Subspace theorem | explicit transcendence and irrationality measures follow from the quantitative form |
| 1.36 | Darmon–Granville: `x^p + y^q = z^r` has finitely many primitive solutions for each hyperbolic signature | Faltings | effective for each signature via `Theorems.mordell_effective`; upstream has Fermat–Catalan from abc, a different route with a different bound |
| 1.37 | Integer points on affine curves with `2g + n > 2` (Siegel 1929) | Roth-type | effective and polynomial: `CURVES_SHORT_CERTIFICATES.md` |
| 1.38 | Rational points on curves of genus at least 2 (Faltings 1983) | — | computable; existence in NP: same note, Theorem D |

*Kill for the tier:* a row whose hypothesis, read in the paper, is not the
flavour recorded here. Rows tagged `recall` have not had that read.

## Tier 2. New statements with a short proof from the release

| # | Statement | Where | State |
|---|---|---|---|
| 2.1 | Hilbert's tenth problem in two variables is decidable | `CURVES_SHORT_CERTIFICATES.md` Theorem A | written proof; relative to `siegel_effective` |
| 2.2 | Integer points on a curve with finitely many of them have polynomial bit-length; `CURVE-ℤ` is in NP off a genus-0 corner; `CURVE-ℕ` is NP-hard | same, Theorem B, Corollary C | written; one gap named (Pell-type genus-0 certificates) |
| 2.3 | Rational points on curves of genus at least 2 are computable, existence in NP; two-variable equations over `ℚ` reduce to genus 1 | same, Theorem D | written |
| 2.4 | Waring's ideal value holds for all `k ≥ 2^(2^113 + 6)` | `lean/MahlerWaring.lean` | Lean, abc as hypothesis of the upstream shape; `lean/MahlerWaringBridge.lean` discharges it with `Theorems.abc_explicit` (compiled locally, see `lean/BUILD_RECEIPT.txt`) With the constant of pull request #268 at `n = 2` the threshold is `2^(2^86 + 6)`: `lean/MahlerWaringSub75.lean`, built locally; it needs that study's directory and so cannot build on this branch until #268 is merged. |
| 2.5 | Erdős–Szemerédi over `ℂ` is equivalent to degree-uniform Erdős–Szemerédi in number fields | `STRATEGIES.md` §6 | observation, standard transfer |
| 2.6 | A complexity ledger of the release: for each explicit bound, the class it puts a decision problem in | `STRATEGIES.md` §1 | proposed; items 1–4 there are the first rows |

Next statements I would try in this tier, in order:

1. `curve_integer_points_decidable` in Lean, modelled on `Theorems.skolem_decidable`.
2. The Pell-type certificate lemma that completes Corollary C.
3. Effective S-unit equation in three unknowns over `ℚ` as a formal corollary of
   `schmidt_subspace_effective`, with the bound's shape recorded.
4. Explicit Mahler bound `‖(3/2)^k‖ > (3/4)^k` for `k` above the same threshold
   (the Lean file proves the Waring form; the fractional-part form is the same
   inequality).
5. For Erdős #699: the explicit bound that `ridout_effective` gives on the bad
   cubic rows.

## Tier 3. Programmes

Each is described in `STRATEGIES.md` with its kill test.

| # | Programme | First deliverable | § |
|---|---|---|---|
| 3.1 | Certificates instead of constants: Waring endgame by Padé approximants with Witt-coordinate vanishing | reproduce `0.5803^k` in the Stepanov engine, then test extra conditions | 2a |
| 3.2 | Witt–Chabauty: per-curve certificates extracted from the Mordell proof | certificate checker for `{h, δ, q₁, q₂, κ, nodes}`; one curve where Chabauty works | 2b |
| 3.3 | GRH staircase beyond Artin: Grössencharacters, then weight 2 | locate the infinite-monodromy step in the audited short proof of Deligne's bound | 5 |
| 3.4 | Degree-uniform sum-product | trace `d` through `erdos_szemeredi_explicit` | 6 |
| 3.5 | Higher correlations by `k`-fold positivity | the `k = 3` expression in the function-field model | 7 |
| 3.6 | Definition and statement audit of the release | adversarial sanity lemmas; extremal-data tests; cross-proof equivalences | 8 |
| 3.7 | Collapse of the double exponential | see below | — |

**3.7 in detail.** The study `abc-erdos-closures` records why the constant
is a double exponential: in `New/Vojta/Abc/SlopeOne.lean`, "Witt vectors of
length `m + 1 = 2^l + 1` allow `r = 512 (l + 3)`, and `ε` is about `3000 / r`".
So the slope parameter grows like the logarithm of the Witt length, the Witt
length must be about `2^(6/ε)`, and the height cost is exponential in the Witt
length. A single exponential would need `r` linear in `m`. That study suggests
"additive-depth charts (such as Buium p-jets) paired with exponential slope
decay". I agree with the diagnosis and would add a cheaper first experiment:
compute, for small `l`, the true maximal `r` that the jet-elimination linear
algebra allows (it is a rank computation over `F_p`), and compare it with
`512 (l + 3)`. If the true value already grows faster than linearly in `l` for
`l ≤ 6`, the logarithm is an artefact of the proof and the constant falls by
one exponential without any new idea. If it tracks `512 (l + 3)`, the wall is
real and the Buium route is the only one.

*Kill:* the rank computation matches the logarithmic law.

**3.7, updated after review.** The experiment above has not been run. Part
of what it asks is answered by pull request #268 of this repository (open;
`studies/sub-7-5-rational-abc-and-threshold-decoupling`), which I read after
its author pointed to it:

- `r` and `l` are not tied as `r = 512 (l + 3)`. Its lemma
  `projective_abc_of_Bexp` takes `r` and `l` as separate parameters (a
  "decoupled" atlas of width `15r + 13`). Its witnesses use, for example,
  `(l, r) = (13, 1191)` at `n = 2` and `(24, 4235)` at `n = 5`. So the
  question "is `512 (l + 3)` the true maximal `r`" was the wrong question:
  that coupling was a feature of one wrapper, and it is already gone.
- What binds is the slope condition `(n + 2) · 11799 < 3200 l + 6900`: the
  Witt length exponent `l` must exceed about `3.69 (n + 2)`, against about
  `12 n` upstream. The double exponential stays, with a smaller rate. That
  study reports walls for one-variable constructions at `7.64` and `7.55`
  and reaches `7.374375` with a two-variable one.
- Its theorem `threshold_quadratic_m_wall` states that on the unmodified
  upstream vanishing step the height scale must grow at least quadratically
  in the Witt depth, and concludes that going lower "requires changing the
  core `OneDenominator` / `JetElimination` exponent coupling itself".

The experiment that is still worth running, restated: for small `n`, compute
the least `l` for which the interpolation system behind the auxiliary
polynomial has a non-zero solution (a rank computation over `F_p` on the
actual matrix, not on its dimension count), and compare with `3.69 (n + 2)`.
If the true least `l` is sublinear in `n` on the range that exact arithmetic
reaches, the rate is an artefact of the counting argument. If it is linear
with a slope near `3.69`, the rate is real for this family of auxiliary
polynomials. The reviewer suggested `l = 1..6` and offered help; I have not
set up the matrix and so have no data point to record.

*Kill (restated):* the least `l` tracks the slope condition within a constant
on the computable range.

---

## Where the method stops, as far as I can see

Recorded so the next reader does not have to rediscover it. RH-strength
information on primes does not give gaps below `√p`. abc gives finiteness and
never emptiness. Effective does not mean feasible: every bound in the release
is beyond computation, and the only way I see to feasibility is per-instance
certificates (3.1, 3.2). Genus 1 is outside everything here: no statement of
the release bounds heights of points on elliptic curves in a way that decides
existence.
