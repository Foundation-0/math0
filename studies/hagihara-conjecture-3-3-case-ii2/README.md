# Hagihara Conjecture 3.3, case (II-2): necessity of the threshold condition

This directory proves the necessity direction of Hagihara's Conjecture 3.3 in its case (II-2). For
rational functions P, Q with no poles in ℕ, 0 ∉ Q(ℕ) and P(x) = −1/3 + p₁/x + O(x⁻²) with p₁ > 0, the
recurrence f(n+3) = f(n+2) + P(n)f(n+1) + Q(n)f(n) admits a robustly ultimately positive solution if
and only if Q ⪰₂ R_P = 1/27 − p₁/(3x).

The paper reports this direction as open (p. 18 of
[arXiv:2611.10920v2](https://arxiv.org/abs/2611.10920v2)). The proof here is elementary and
unconditional; the novelty tag is `N1_provisional` within a bounded search.

## Main result

> **Corollary 2.** Conjecture 3.3 holds in all of case (II-2): p₀ = −1/3, p₁ > 0. If Q ⪰₂ R_P fails,
> the ultimately positive solutions span a subspace of dimension ≤ 2, and if Q < 0 eventually there is
> no ultimately positive solution at all.

Corollary 2 follows from a general criterion proved in this study:

> **Theorem 1 (Kneser-Casoratian criterion).** With B(x) := 9P(x) + 3, a(n) := 1 − 27Q(n) − B(n−1) and
> b(n) := B(n−1), suppose B(n) ≥ 0, B(n) → 0 and a(n) ≥ K·max(b(n), n⁻²) for some K > 0 and all large n.
> Then the recurrence has no three linearly independent ultimately positive solutions.

## How the proof goes

Scale g(n) := 3ⁿf(n), so Δ³g = A·g + B·Δg with A := 9P + 27Q + 2. The functional
V(n) := Δ²g(n) − b(n)g(n) satisfies ΔV = −a·g and is strictly decreasing on any positive tail.

Step 1. A kernel lemma bounds g by a quadratic plus a bounded window of earlier values, which forces
V ≥ 0; then g is convex, nonincreasing and tends to 0, and an exact summation identity holds.

Step 2. If Q < 0 eventually, one step of the identity gives a sign contradiction.

Step 3. Three independent positive solutions would give a Casoratian W with W(n+1) = 27Q(n)W(n).
Comparing |W(n)| against the product of the g_i bounds rules out every limit of Q: negative, zero,
interior (by a renewal argument) and the threshold 1/27 (by a doubling argument).

## Further results

- **Corollary 3 (case II-3, partial).** For p₀ = −1/3, p₁ = 0 and P ≥ −1/3 eventually, every failure of
  Q ⪰₃ 1/27 − p₂/(3x²) at order x⁰, x⁻¹ or x⁻² excludes robustly ultimately positive solutions.

- **Corollary 4 (decision procedure).** For the real algebraic inputs of Hagihara's Theorem 3.6, the
  halting characterization extends to all admissible Q in case (II-2): run Procedure 1 if Q ⪰₂ R_P,
  else search for a non-positive term.

## Files

| File | Role |
|---|---|
| `CONJECTURE_3_3_CASE_II2_REPORT.md` | full proof, lemmas and check identifiers |
| `verify_wave2_exact.py` | standard-library verifier, 12 exact checks (V00-V11) |
| `independent_recheck.py` | independent re-checker written blind from `CLAIMS_SPEC.md`, 103 checks |
| `mutate_wave2_exact.py` | adversarial mutation suite over certificate and verifier source |
| `cert/wave2_certificate.json` | exact polynomials, examples and orbit data |
| `R4.json`, `run_R4.sh`, `SHA256SUMS` | three-mode run record and file manifest |
| `build_cert.py` | untrusted certificate builder, kept for provenance |
| `PRIOR_ART_WAVE2.md` | prior-art and triage notes |

## Reproduce

Run from this directory with Python 3.10 or later; every check uses exact rational arithmetic from the
standard library and no floating point.

```sh
python3 -I -B verify_wave2_exact.py     # ACCEPT (12 checks)
python3 -I -B independent_recheck.py           # ALL CHECKS PASS (103 checks)
python3 -I -B mutate_wave2_exact.py      # SUMMARY mutants=681 killed=681 survived=0 crashed=0
bash run_R4.sh                                 # 9/9 runs, rc=0, 0 stderr, identical stdout
sha256sum -c SHA256SUMS
```

## Verification record

- `verify_wave2_exact.py`: ACCEPT on all 12 checks (V00-V11), standard library only, no floats.
- `independent_recheck.py`: ALL CHECKS PASS on 103 checks, computed from the certificate alone.
- `mutate_wave2_exact.py`: 681 mutants, 681 killed, 0 survived, 0 crashed, baseline ACCEPT.

- `run_R4.sh`: 3 scripts in 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with
  `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`, 9/9 runs with exit code 0, zero stderr
  and byte-identical stdout per script, recorded in `R4.json`.
- `sha256sum -c SHA256SUMS` passes on the committed tree.

## Scope and caveats

- Conjecture 3.3 is not fully resolved: case (II-1) outside Theorem 3.4, (II-3) failures exactly at
  order x⁻³, and (II-3) with P eventually below −1/3 remain open.

- The machine checks cover the stored polynomials, closed forms and exact examples. The analytic steps
  (monotone convergence, Tonelli rearrangement, divergence, the renewal and doubling arguments) are
  mathematical proofs and are not machine-checked. No Lean formalization was done.

- `N1_provisional` records a bounded search (arXiv plus the repository's issues), not a full literature
  review; no claim of priority for each ingredient is made.
