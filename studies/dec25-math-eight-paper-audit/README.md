# Eight-paper audit of the December 25, 2026 openai/math release

This study audits all eight papers of the December 25, 2026 openai/math release
(arithmetic cohomology and the Birch and Swinnerton-Dyer conjecture) against the
raw texts. Three CPU-only Python suites re-derive the exact claims and run 35,474
checks, writing deterministic JSON receipts.

## The eight papers

| Paper | Title | Verdict |
|-------|-------|---------|
| 1 | Artin holomorphy and positive interpolation | Confirmed |
| 2 | Synthetic arithmetic cohomology I | Confirmed, with the K3 triangle obstruction |
| 3 | Synthetic arithmetic cohomology II | Confirmed |
| 4 | Synthetic arithmetic cohomology III | Confirmed |
| 5 | Synthetic arithmetic cohomology IV | Confirmed |
| 6 | Strong BSD for elliptic curves over Q | Confirmed |
| 7 | BSD for abelian varieties over number fields | Confirmed, with one open seam |
| 8 | Artin twists and equivariant BSD | Confirmed, with a p=2 obstruction |

## Verified claims

- Paper 2: on a guarded acyclic triangle the frame rules force chi - det M = -2.
  The independent audit found no axiom that modifies this deduction.

- Paper 6: for curve 389A1 the exact rational Gram corner is 593303/4000000.
  The odd square sieve then forces #Sha = 1.

- Paper 7: the proof has a genuine seam. The erasure bound is stated for fixed
  edge sets, but the transport argument needs it uniformly over adaptive edge
  selections. A toy model with W=t^2 replaced by W=t removes the 1/6 energy gap
  while every fiber keeps size 5, so the gap depends on the test polynomial.

- Paper 8: the cyclotomic main conjecture is proven at height-one primes that
  exclude 2. Only 32 of 64 truncated unit pairs lift through the sign map, so
  the p=2 gluing congruence stays open.

## Cross-domain transfers and braids

Four operators were transferred across domains with zero shared code and
re-verified independently (1,532 checks):

1. SRAM banked gather (Paper 7 operator): 122 of 178 tiles optimal, 56 miss by 1.
2. FWHT sign-spectrum lift: a squared-norm collision at 2,105,353.
3. Cyclic qLDPC cochain dimensions for four codes; g_24 = 144.
4. Quotient-flow safety: the 3D constraint keeps 33 points safe, the 2D
   projection admits 13 unsafe ones.

Two braids survive exact bare-operator transfer:

- Braid A: the Paper 2 triangle cycle term (det M - m = 2abc) composed with the
  Paper 7 gather operator (167 checks).
- Braid B: the Paper 2 forest determinant composed with the Paper 3
  consecutive-level scaling (150 checks).

## Files

- PAPERS_1_4_ANALYSIS.md, PAPERS_5_8_ANALYSIS.md: paper-by-paper analysis.
- CROSS_FAMILY_AUDIT_AND_BRAIDING.md: independent cross-audit and braiding.
- FINDINGS.md: executive summary.
- verify_papers_1_4.py, verify_papers_5_8.py, cross_audit_verify.py: check suites.
- run_all.py: runs all three suites and regenerates the receipts and SHA256SUMS.

## Verification

```
python3 -I -B run_all.py
python3 -I -O -B run_all.py
python3 -I -B -W error run_all.py
sha256sum -c SHA256SUMS
```
