# Palomar Registry Submission Draft — Bala supercongruence classification

**Status:** `DRAFT_PENDING_FULL_UNIVERSAL_LEAN_FORMALIZATION`
**Submission URL:** https://submit.palomar-registry.org/
**Repository:** `Foundation-0/math0` on branch `feat/bala-supercongruence-classification` (no new repository)
**Commit:** *(pending final branch commit)*
**Project directory:** `studies/bala-supercongruence-classification`

## Copy-paste form fields

| Form Field | Exact Copy-Paste Value |
|---|---|
| Repository | `Foundation-0/math0` |
| Commit | *(pending final branch commit)* |
| Comparator configuration | *(not yet available: no universal formal comparator exists)* |
| Project directory | `studies/bala-supercongruence-classification` |
| Formalization metadata | *(not yet available: the universal theorem is not kernel-formalised)* |
| Existing Palomar ID | *(leave blank)* |
| Your relationship | I am a responsible author or maintainer of it |
| How that approval was given | *(leave blank)* |

### Notes (copy-paste verbatim, one paragraph)

```text
DRAFT_PENDING_FULL_UNIVERSAL_LEAN_FORMALIZATION. The written elementary classification says that, for fixed integer s at least 1 and rational c, the central-binomial difference v_{m,s}(np^r;c)-v_{m,s}(np^{r-1};c) is divisible by p^{3r} uniformly for every integer m, prime p at least 5 and positive n,r exactly when c=0 or when c=-4 and s is 1 or 2; the proof combines the reflected square-root generating function, half-block unit cancellation, a finite relative Jacobsthal estimate and a first-digit rigidity argument, and it excludes every nonzero rational or 5-adic deformation at higher steps. The accompanying Lean 4.36.0 module is deliberately narrower: it kernel-checks the algebraic radicand identity, inverse-square-root branch uniqueness, block arithmetic, finite expansion divisibility and concrete signed numerical controls with literal empty axiom lists, but it does not yet prove the universal quantified classification theorem, so this draft is not ready for submission as a fully formalised result.
```
