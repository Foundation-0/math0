# Eight-Paper Audit: Executive Summary

Independent cross-audit of the eight papers in the December 25, 2026 openai/math release against the raw texts. Zero shared code between the paper analyses and this audit. CPU-only.

## Verdicts

| Paper | Verdict | Key finding |
|-------|---------|-------------|
| 1 | CONFIRMED | Half-line interpolation operator intact |
| 2 | CONFIRMED | K3 triangle obstruction (chi - det M = -2) faithful |
| 3 | CONFIRMED | Consecutive-level lift verified |
| 4 | CONFIRMED | Period-height-regulator unification verified |
| 5 | CONFIRMED | Descent-of-Lie-coordinates theorem verified verbatim |
| 6 | CONFIRMED | 389A1 Gram corner 593303/4000000 gives #Sha = 1 |
| 7 | CONFIRMED with seam | Uniform erasure for adaptive edges unproven |
| 8 | CONFIRMED | Cyclotomic main conjecture excludes p=2; 32/64 sign-lift obstruction |

## Main findings

- Paper 2: the guarded acyclic triangle gives chi - det M = -2, faithful to the frame rules.
- Paper 7: genuine seam. Erasure is fixed-set only; transport needs adaptive uniformity. The W=t^2 to W=t toy removes the 1/6 gap.
- Paper 6: Gram = 593303/4000000; the odd square sieve leaves #Sha = 1.
- Paper 8: only 32 of 64 unit pairs lift through the sign map at p=2.

## Executable transfers (1,532 checks, zero bare asserts)

1. SRAM gather: 122 of 178 tiles optimal, 56 miss by 1; (h=16, p=35) gives 4 vs 3.
2. FWHT lift: squared-norm collision at 2,105,353; ties-even 0 vs ties-away 128.
3. qLDPC cochain dimensions confirmed for four codes; one mutation breaks 102 of 7,225 pairs; g_24 = 144.
4. Quotient-flow: the 3D constraint keeps 33 points safe; the 2D projection admits 13 unsafe.

## Braids (both survive)

- Braid A: Paper 2 triangle cycle-term (det - m = 2abc) x Paper 7 gather; 167 checks plus controls.
- Braid B: Paper 2 forest determinant x Paper 3 level scaling; 150 checks plus controls.

## Open studies

Uniform erasure for adaptive edges (Paper 7) and the general triangle slot constant (Paper 2), both high impact; the p=2 sign-lift gluing congruence (Paper 8), medium impact.
