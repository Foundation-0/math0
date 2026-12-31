# Prior-Art Survey: Lonely Runner Spectrum (Giri–Kravitz, arXiv:2304.01462)

Survey date: December 2026. Scope: papers and PRs from 2023 through December 2026
citing or relating to the Lonely Runner spectrum S(n), the Giri–Kravitz paper
arXiv:2304.01462, and Conjecture 1.5 (accumulation points: acc(S(n)) = S(n-1)).

## 1. The Base Paper

**arXiv:2304.01462** — "The structure of Lonely Runner spectra"
Authors: Vikram Giri, Noah Kravitz. Submitted 2023-04-04 (v4).
Published: Math. Proc. Cambridge Philos. Soc. 180 (2026), 343–361.
doi:10.1017/S0305004125101497.

Key definitions and results:
- S(n) = set of L-infinity distances D(T) from 1-dim proper subtori T of (R/Z)^n
  to (1/2,...,1/2). Equivalently S(n) = 1/2 - S~(n) where S~(n) is the
  maximum-loneliness spectrum.
- Theorem (relationships): acc(S_k(n)) ⊆ S_{k+1}(n) ⊆ S*_{k+1}(n) = S*_0(n-k-1).
  All spectra have only upper accumulation points.
- Proved: acc(S(n)) = S(n-1) for n = 2, 3 (Section 8).
- **Conjecture 1.5** (label `conj:main-equality`, line 175): For all n ≥ 2,
  acc(S(n)) = S(n-1).
- Also states the Loneliness Spectrum Conjecture (Kravitz thesis, Conj. 1.2):
  S~(n) ∩ (0,1/n) = {s/(ns+1) : s ∈ N}. Proved for n=3 (Kravitz thesis);
  disproved for n=4 by Fan–Sun (see below).

## 2. Follow-Up Papers (2023–2026)

### 2.1 Fan & Sun — "Amending the Lonely Runner Spectrum Conjecture"
- **arXiv:2306.10417** (2023-06-17). Authors: Ho Tin Fan, Alec Sun.
- Disproves the Loneliness Spectrum Conjecture for n=4 via infinite family:
  ML(8, 4r+3, 4r+11, 4r+19) = (2r+7)/(4(2r+7)+2) for r ≥ 0.
- Proposes amended conjecture: S~(n) ∩ (0,1/n) ⊆ {s/(ns+k) : s ∈ N, 1 ≤ k ≤ n}.
- Confirms amended conjecture for n=4 when a pair of speeds shares a factor ≥ 3.

### 2.2 Jain & Kravitz — "Relative Lonely Runner spectra"
- **arXiv:2411.12684** (2024-11-19, v2). Authors: Vanshika Jain, Noah Kravitz.
- Defines relative spectra S_1(U) for subtori U. Proves rigid arithmetic
  structure: each relative spectrum has a complete characterization by a
  finite calculation. Builds on Giri–Kravitz (2304.01462) on how 2-dim
  relative spectra govern accumulation points of S(n).

### 2.3 Malikiosis, Santos & Schymura — "Linearly-exponential checking..."
- **arXiv:2411.06903** (2024-11-11). Authors: R.D. Malikiosis, F. Santos, M. Schymura.
- Improves Tao's bound: checking speeds up to binom(n+1,2)^{n-1} ≤ n^{2n}
  suffices for the Lonely Runner Conjecture (via zonotope formulation).
- Not directly about spectra but relevant to computability of S(n).

### 2.4 Cordella — "Odd denominators in the Lonely Runner spectrum for six speeds"
- **arXiv:2609.03444** (2026-09-03, v2). Author: Francesco Cordella.
- For n=6: all but finitely many tuples with ML < 1/6 satisfy
  ML = (P-1)/(6P) for P ≡ 1 or 5 (mod 6); denominator q is odd.
  Explains Fan–Sun observation that only k=1 and k=3 occur for n=6.
- For n=5: all but finitely many tuples with ML < 1/5 satisfy Kravitz's
  original conjecture (q = np+1).

### 2.5 Yi, Gill, Kim & Bu — "Barely lonely runners: four to seven speeds..."
- **arXiv:2610.40694** (2026-10-28, v3). Authors: Hyunjun Yi, Karam Gill,
  Rayoon Kim, Bryan Bu.
- **Settles n=4 case of Conjecture 1.5**: proves that the accumulation points
  of the four-runner spectrum are exactly the three-runner values, i.e.,
  acc(S(4)) = S(3). This is Theorem 1.8.
- Key lemma: loneliness of every coordinate-free subtorus of codimension two
  in (R/Z)^n equals the loneliness of three runners.
- Classifies primitive sets of 4–7 speeds with ML < 1/n:
  - n=4: {1,2,3,4k}, {x,y,x+y,x+2y} (gcd=1, y not≡ x,2x mod 4), {1,3,4,14}.
    Values are m/(4m+2), m ≥ 2, m ≠ 3. Confirms Fan–Sun Conjecture 4.1.
  - n=5: recovers Bonfioli's theorem.
  - n=6: three infinite families + nine further sets; values (P-1)/(6P),
    P ≥ 7 prime to 6. Confirms Cordella's conjecture.
  - n=7: {1,2,3,4,5,6,7s} + 27 further sets.
- Improves Beck–Everett bound on short odd relations.

### 2.6 Trakulthongchai — "Arithmetic structure of Lonely Runner spectra"
- **arXiv:2611.38398** (2026-11-28, v1). Author: Tanupat Trakulthongchai.
- Defines k-th order relative spectra S_k(U). Proves: when dim U = k+1,
  S_k(U) - D(U) is a union of reciprocals of finitely many arithmetic
  progressions up to finite symmetric difference. Extends Jain–Kravitz (k=1).

## 3. GitHub: google-deepmind/formal-conjectures

### PR #13236 (open, created 2026-12-30 by silverdavi)
- Title: "feat(Arxiv/2304.01462): formalize Giri-Kravitz Lonely Runner spectrum conjecture"
- Formalizes Conjecture 1.5 (`lonely_runner_spectrum_derivedSet`, open for
  n ≥ 5 per the Lean file) and solved cases n=2,3
  (`lonely_runner_spectrum_derivedSet_small`). Contains `sorry` for the
  open cases. The staged `pr13236.diff` is this PR's diff.
- Also includes `lonelyRunnerSpectrum_one` (S(1) = {0}) and
  `derivedSet_lonelyRunnerSpectrum_iff` (equivalence of derived-set identity
  for S(n) and S~(n)).

### Issue #13235 (open, created 2026-12-30 by silverdavi)
- Title: "Arxiv/2304.01462: accumulation points of Lonely Runner spectra
  (Giri-Kravitz Conjecture 1.5)"
- Tracks the formalization effort for Conjecture 1.5.

### PR #9303 (closed)
- "feat(Wikipedia/LonelyRunnerConjecture): eight and nine runners,
  four- and five-speed spectra" — related formalization work.

## 4. GitHub: 1337isnot1337/solved-conjectures

### Issue #7 (open, 2026-11-19)
- "Remaining proof: full five-speed loneliness spectrum below 1/5"
- Tracks the open task of fully classifying the five-speed spectrum below 1/5.

### Issue #2917 (open, 2026-12-25)
- "Conditional classification of the nine-speed Loneliness Spectrum below 1/9"
- Computational analysis of nine-speed tuples with loneliness < 1/9.

### Issue #2879 (open, 2026-12-24)
- "Potential improvement to the eight-speed loneliness spectrum norm bound"
- Follows up on Yi–Gill–Kim–Bu methods for eight-speed norm bounds.

### Issue #2485 (open, 2026-12-14)
- "Lonely Runner Conjecture for unrestricted speeds (ProofAtlas 409)"

### Other related items
- PRs #2914, #2903, #2550, #2150, #646, #755, #660, #1017, #850, #1933,
  #1914, #2617, #1739, #1185, #1924, #1283, #38, #36 — various lonely-runner
  formalization and verification tasks (mostly shifted runner / zonotope).

## 5. Status of Conjecture 1.5 as of December 2026

**Conjecture 1.5**: acc(S(n)) = S(n-1) for all n ≥ 2.

- **n = 2, 3**: Proved by Giri–Kravitz (2304.01462, Section 8).
- **n = 4**: Proved by Yi, Gill, Kim & Bu (arXiv:2610.40694, Theorem 1.8,
  2026-10-28). The accumulation points of S(4) are exactly S(3).
- **n ≥ 5**: **Open**. No proof or disproof found in the literature as of
  December 2026.

**Full n=4 spectrum** (beyond just accumulation points): Partially classified
by Yi–Gill–Kim–Bu (primitive sets with ML < 1/4 are fully classified; values
are m/(4m+2), m ≥ 2, m ≠ 3). The complete structure of S(4) (all values, not
just those below 1/4) is not fully determined in the literature found.

**Loneliness Spectrum Conjecture** (S~(n) ∩ (0,1/n) = {s/(ns+1)}):
- n=2: Proved (Kravitz thesis).
- n=3: Proved (Kravitz thesis).
- n=4: **Disproved** by Fan–Sun (arXiv:2306.10417).
- Amended version (with k ∈ [1,n]): Open in general; confirmed for n=4 under
  gcd conditions by Fan–Sun; confirmed for n=6 (k=1 or 3) by Cordella and
  Yi–Gill–Kim–Bu; confirmed for n=5 (k=1) by Cordella (all but finitely many).

## 6. Summary Table

| Paper/PR | ID | Date | Result on S(n) / Conj. 1.5 |
|----------|-----|------|---------------------------|
| Giri–Kravitz | arXiv:2304.01462 | 2023-04 | Defines S(n); proves Conj 1.5 for n=2,3; states Conj 1.5 for all n |
| Fan–Sun | arXiv:2306.10417 | 2023-06 | Disproves Loneliness Spectrum Conj. for n=4; amends it |
| Jain–Kravitz | arXiv:2411.12684 | 2024-11 | Relative spectra; rigid arithmetic structure |
| Malikiosis–Santos–Schymura | arXiv:2411.06903 | 2024-11 | Computability bound n^{2n} for LRC |
| Cordella | arXiv:2609.03444 | 2026-09 | n=6 odd denominators; n=5 Kravitz conj. (all but finitely many) |
| Yi–Gill–Kim–Bu | arXiv:2610.40694 | 2026-10 | **Proves Conj. 1.5 for n=4**; classifies 4–7 speed spectra below 1/n |
| Trakulthongchai | arXiv:2611.38398 | 2026-11 | Arithmetic structure of relative spectra |
| formal-conjectures PR #13236 | GitHub | 2026-12 | Lean formalization of Conj. 1.5 (open, with sorry) |
| formal-conjectures Issue #13235 | GitHub | 2026-12 | Tracking issue for Conj. 1.5 formalization |
| solved-conjectures #7 | GitHub | 2026-11 | Five-speed spectrum below 1/5 (open task) |
| solved-conjectures #2917 | GitHub | 2026-12 | Nine-speed spectrum below 1/9 (conditional classification) |

## 7. Open Questions as of December 2026

1. Conjecture 1.5 for n ≥ 5: acc(S(n)) = S(n-1) — **open**.
2. Full explicit description of S(4) (all values, not just below 1/4) — partially classified.
3. Full five-speed spectrum below 1/5 — open task (solved-conjectures #7).
4. Amended Loneliness Spectrum Conjecture for general n — open.
