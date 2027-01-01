# Auxiliary rational arithmetic for forced gCLM and alpha-SQG spectral studies

This study supplies rational identities, finite polynomial checks, and interval computations for proposed spectral reductions of forced generalized Constantin–Lax–Majda (gCLM) and two-dimensional alpha-SQG models. It does not establish an H² stability threshold, a universal spectral index, or a Hopf theorem.

## Checked arithmetic

- `ForcedGCLMSQGHopf.lean` uses only `Init`. It proves odd-integer counting, finite polynomial identities, rational comparisons, sum-of-squares positivity, and an order-2 barrier evaluation. The 40-digit interval comparisons concern the supplied rational literal `A`; they do not bound any independently defined threshold.
- `verify_gclm_sqg_hopf.py` uses exact integer and Fraction arithmetic. It checks Sturm counts for seven finite polynomials, signs of supplied finite interval recurrences, curvature rectangle arithmetic, and candidate disc computations on six parameter rows. Its weight comparison samples n=2..48. The identity 9/4 − (2 + x(1−x)) = (1/2−x)² gives the general rational weight bound, but does not exclude growing modes.

## Proposed analytic interpretation (not established here)

For the candidate gCLM reduction, the script uses t = 3 − 2/a and a backward recurrence of the form h(s) = t + link(s,t)/h(s+1), starting from supplied Laurent-polynomial interval boxes. It propagates signs of h(1/2) − 3/2 at two endpoints A and A + 10⁻⁴⁰, where A = 1.0689464687299591909715673570615821497662. To interpret this as an actual threshold requires a derivation of the reduction from the operator, an enclosure of its infinite tail by the initial boxes, convergence and stability/monotonicity arguments, and a proof that these signs control growth in H². A shared continued-fraction prefix does not determine irrationality either.

Likewise the candidate SQG determinant and disc checks assume a reduction that is not derived from the linearized operator. The rational sum-of-squares identities do not establish the sign of an actual infinite-dimensional determinant or the existence of a Hopf eigenvalue. A full derivation and analytic tail and disc enclosure arguments are still needed; there is no verified citation for these premises in this study.

## Reproduce the arithmetic checks

Lean 4.37.1 and Python 3, from this directory:

```bash
lean -DwarningAsError=true --root=. -o ForcedGCLMSQGHopf.olean ForcedGCLMSQGHopf.lean
LEAN_PATH=. leanchecker --fresh ForcedGCLMSQGHopf
python3 -I -B verify_gclm_sqg_hopf.py
python3 -I -O -B verify_gclm_sqg_hopf.py
python3 -I -B -W error verify_gclm_sqg_hopf.py
sha256sum -c SHA256SUMS.txt
```

Successful replay certifies the listed arithmetic computations only.
