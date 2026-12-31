# Hagihara Example 3.7: sign changes below alpha

This directory proves a sign theorem for the sum f(n,t) = sum over k of t^k C(2n-k, n+k) C(n,k) from [Hagihara's Example 3.7](https://arxiv.org/abs/2611.10920). For every real t below alpha, f(n,t) takes strictly negative values for infinitely many n and strictly positive values for infinitely many n. Here alpha = -0.15064425142615... is the unique negative root of p(t) = t^3 - 24t^2 + 3t + 1.

The proof is unconditional and uses no interval subdivision. It closes in one step the open gap (beta, alpha) left in [issue #3904](https://github.com/1337isnot1337/solved-conjectures/issues/3904), where beta = -200065405507/2^40, and the open case t < alpha of the paper.

## Main result

> **Theorem A.** For every real t < alpha, f(n,t) < 0 for infinitely many n and f(n,t) > 0 for infinitely many n.

Together with the paper's own positivity proof at t = alpha, alpha is the exact lower threshold: every t < alpha fails and t = alpha passes.

## The proof in three steps

One algebraic identity drives the argument, with g(w,t) = 2tw^3 + (1+t)w^2 - 1:

p(t) - 27t^2 g(w,t) = (3tw + 1 + t)^2 (1 + t - 6tw).

Step 1. Lagrange-Burmann inversion writes the generating function F(z) = sum_n f(n,t) z^n as F = phi(w)/(-g(w)) with w = z phi(w) and phi(y) = (1+y)(1+y+ty^2). A Cauchy root bound plus Liouville's theorem force the convergence radius R to satisfy 0 < R < infinity.

Step 2. The identity gives g(w,t) < 0 for all w >= 0 whenever t < alpha, so the real branch of F continues analytically across z = R.

Step 3. If the coefficients were eventually nonnegative, Pringsheim's theorem would make z = R a singular point, contradicting step 2. Applied to -F, the same argument gives infinitely many positive terms.

## Further results

**Theorem B.** For t < alpha the convergence radius is exactly R(t) = 1/|lambda_pm(t)|, where lambda_pm are the two non-real roots of Hagihara's characteristic polynomial chi_t. Both non-real boundary points are singular and the positive real point 1/lambda_0 is regular, so limsup |f(n,t)|^(1/n) = |lambda_pm| by Cauchy-Hadamard.

The singularity localization is stated only for finite nonzero points, since other sheets can ramify at z = 0.

**Theorem C.** An explicit order-3 recurrence a_3(n,t) f(n+3) + a_2(n,t) f(n+2) + a_1(n,t) f(n+1) + a_0(n,t) f(n) = 0 holds for all n >= 0, proved by a polynomial creative-telescoping certificate in the Zeilberger tradition. The full coefficient data lives in `cert/hagihara_certificate.json`.

## Files

| File | Role |
|---|---|
| `PROOF_REPORT.md` | full proof, lemmas and check identifiers |
| `verify_conjectures_exact.py` | standard-library verifier, 14 exact checks |
| `independent_recheck.py` | independent re-checker written blind, 19 checks |
| `mutate_conjectures_exact.py` | adversarial mutation suite |
| `cert/hagihara_certificate.json` | exact recurrence, root bracket and witness data |
| `R4.json`, `run_R4.sh`, `SHA256SUMS` | four-mode run record and file manifest |
| `build_certificate.py`, `explore/` | untrusted discovery scripts, kept for provenance |
| `PRIOR_ART_CONJECTURES.md` | prior-art notes for this and three related issues |

## Reproduce

Run from this directory with Python 3.10 or later; every check uses exact rational arithmetic from the standard library and no floating point.

```sh
python3 -I -B verify_conjectures_exact.py     # ACCEPT: all 14 checks passed
python3 -I -B independent_recheck.py           # ACCEPT
python3 -I -B mutate_conjectures_exact.py      # SUMMARY mutants=346 killed=346 survived=0 crashed=0
bash run_R4.sh                                 # 12/12 runs, rc=0, 0 stderr, identical stdout
sha256sum -c SHA256SUMS
```

## Verification record

- `verify_conjectures_exact.py`: ACCEPT on all 14 checks (A0-A1, B1-B12).
- `independent_recheck.py`: ACCEPT on 19 checks, computed from the certificate alone.
- `mutate_conjectures_exact.py`: 346 mutants, 346 killed, 0 survived, 0 crashed, baseline ACCEPT.

- `run_R4.sh`: 3 scripts in 4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, and `LC_ALL=C` with empty `CUDA_VISIBLE_DEVICES`), 12/12 runs with exit code 0, zero stderr bytes and byte-identical stdout per script, recorded in `R4.json`.

## Scope and caveats

- Theorem A covers this one sequence. It does not prove Hagihara's Conjecture 3.3, a general statement about classes of third-order recurrences.
- Positivity on the interval (alpha, 0) is not addressed.

- The analytic steps (Pringsheim, the inverse function theorems, the identity theorem, Liouville, Cauchy-Hadamard) are mathematical proofs and are not machine-checked. No Lean formalization was done.

- Exact first-negative witnesses and their prior art are due to [Davis, version 2](https://doi.org/10.5281/zenodo.24941466); this study reproduces them in exact arithmetic and adds four more inside the old gap. Theorem A supersedes the witness list.
