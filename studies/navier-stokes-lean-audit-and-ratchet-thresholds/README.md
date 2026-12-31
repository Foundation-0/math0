# Lean audit and ratchet thresholds

This study examines the unforced 3D Navier-Stokes claims in `openai/math` PR #12 at commit `a2bbc6fd`. It compares the Lean challenge with Charles Fefferman's [Clay problem statement and errata](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf), and studies a finite-dimensional model of amplification.

The Lean review is static: no Lean compilation, Comparator run, independent kernel replay or `#print axioms` check was performed. The long estimates in the five papers were read selectively and not independently re-derived. This study does not establish the claimed PDE theorems.

## Statement and source audit

The review found no loophole in the 11 definitions and four theorem statements in `ComparatorChallenges/NavierStokes.lean` when compared with the Clay statement and errata. The theorems use zero force and quantify over each positive viscosity. The textual comparisons and interpretation are described in [the statement audit](NS_LEAN_STATEMENT_AUDIT.md).

The static census covers 4,425 files and 1,658,494 lines in the Navier-Stokes source tree. It found zero code occurrences of `sorry`, `axiom`, `unsafe`, `implemented_by`, `native_decide` and `extern`. Another 505 dependency-closure modules outside that tree were scanned with the same result. Static token scans do not establish kernel correctness.

There is one extra `sorry` inside a definition at `ComparatorChallenges/NavierStokesVelocity.lean:454`, outside the Clay challenge file. The audit discusses its implications and the remaining trust boundary.

## Ratchet model

Let `R = U⁻¹DUD`, with diagonal contraction `D`. If `[D, UUᵀ] = 0`, then `‖R‖ ≤ 1`. Normality of `U` alone does not ensure this: the symmetric matrix `[[2,1],[1,1]]` gives an amplifying example. The [recursive analysis](RECURSIVE_WHY_PEEL_NS_FAMILY388.md) gives the exact shear norm and SL₂ spectral-radius thresholds in hyperbolic sine form, with their assumptions.

The verifier performs 46,506 exact integer and `Fraction` checks of identities and finite grids. These checks accompany the algebra; finite grids alone do not prove a theorem. The frozen model is separate from the PDE estimates.

The [five-paper synthesis](NS_FIVE_PAPER_SYNTHESIS.md) records three corrections to the proposed proof path: Paper V is downstream of the Clay result; the periodic (B) and (D) results appear only in Lean; and the open ball is in H³, L∞ or L³, rather than in C_c^∞. The normal counterexample corrects the fourth premise, that non-normality is necessary for amplification.

## Reproduce

Run from this directory:

```sh
python3 -I -B verify_ns_ratchet_toy.py
sha256sum -c SHA256SUMS.txt
```

To repeat the static scan, supply a checkout of the pinned source. `--repo-root` accepts either the checkout root or its `lean` directory. A complete scan of external imports also needs `--closure-root` pointing to a complete checkout of the same commit; the report identifies missing modules.

```sh
python3 -I -B audit_ns_lean_static.py --repo-root /path/to/checkout --closure-root /path/to/complete-checkout
```
