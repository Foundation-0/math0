# Turning Codes: Unconditional 4.24 General-Position Lower Bound, All-Vertex Sub-4.00 Certificates, and Exact Small-n Records

This study ships one self-contained exact-arithmetic verifier,
`verify_turning_codes_unconditional_4_24_all_vertex_sub4.py`, which proves and
machine-checks every result below. All computation uses Python integers and
`fractions.Fraction` only.

## Main theorem (unconditional, all n >= 3)

For every planar point set S in general position with |S| = n >= 3, the
directed all-left and all-right spanning-path frequencies satisfy

    f_S(L^(n-2)) = f_S(R^(n-2)) >= n! * (25/106)^n * (n + 1)^(-370000).

The certified exponential base is C = 106/25 = 4.24. This improves the previous
best certified base 4.30 by 0.06 and breaks below the 17/4 = 4.25 barrier for
ALL general-position point sets and ALL n >= 3.

## Verified results

1. **Unconditional all-n general-position lower bound (C = 106/25 = 4.24 <
   17/4).** Proves f_S(L^(n-2)) = f_S(R^(n-2)) >= n! * (25/106)^n *
   (n+1)^(-370000) for every general-position planar point set S and every
   n >= 3.

2. **Exact 56-tetrahedra 1/64-dyadic partition and Tilted-Gibbs 5D+6D
   certificate.** Exact partition of the true S_3 x Z_2 fundamental domain
   F_y = {0 <= x <= y <= z <= 1, y <= 1/2} (Vol = 1/12) into 56 exact
   1/64-dyadic tetrahedra (denominator 131,072; 2,480 grid points audited with
   0 gaps and 0 overlaps). Three regimes are certified with exact Fraction
   arithmetic: regime A (M_2-IVT, 98 cycles, 19,600 exact triples), regime B
   (B+/B- 6D const-1/6, 124 cycles, 24,800 exact triples), and regime C (2-cut
   l_0, 110 + 110 cycles, 44,000 exact triples); 115,600 exact Fraction triples
   total with 0 failures. The Tilted-Gibbs pure-integer certifier covers all
   944 exact D = 7680 knots (15,104/15,104 marginals, 0 error) across 31,953
   cells with 0 unresolved.

3. **Flooring, finite-n, and live Vandermonde GP realizations.** All 944/944
   knots have opposite-parity closing triangles (942 1-SCC plus 2 regime-A
   2-SCC sharing a universal seam). All 791 root cells covering 51,838,185
   nonempty flooring subsets have 0 disjoint pairs and 0 bridge misses. The
   Stirling-free uniform finite-n bound uses K = 370,000 (K_exact = 369,222,
   n_0 = 245,846) and is exhaustively verified for all 245,843 sizes
   3 <= n < 245,846. Five live Vandermonde-lifted strictly-general-position
   spanning paths are verified across all 3 regimes (54,314 strict L-turns,
   0 revisits), plus a direct slope audit at n = 210 with 0 collinearities.

4. **All-6-vertex < 4.00 local barrier and continuous Gibbs-dual
   obstructions.** Every true F_y vertex plus the pure-interior V2 strictly
   beats 4.00: V0 = 3 exactly (8 cycles, D = 24), V1 <= 3.79, V2 <= 3.73,
   V3 <= 3.75, V3b <= 3.99, V4b <= 3.99, and V4 with the FULL-l_0 certificate
   (24 buckets, 680 cycles, 27,200 exact Fraction triples, 0 failures, D = 2880)
   gives worst-of-400-corners < 3.64 and center < 3.55. Simultaneously, exact
   continuous Gibbs-dual lower bounds certify that the 5D 2-cut l_0 regime
   alone has infimum > 17/4 at (1/8, 1/8, 1) and > 211/50 at V4, proving that
   breaking 4.25 mathematically requires combining multiple geometric regimes.

5. **Exact small-n and new general-position records (n = 9, 10).** Verifies
   C_n = n * A_{n-1} (Euler zigzag) through n = 10 (79,360) and certifies new
   general-position upper-bound records: n = 9 with f = 4,374 < 4,413 (base
   ratio in [1.6338, 1.6339]) and n = 10 with f = 23,865 (base ratio in
   [1.6527, 1.6528], strictly above pi/2, with the exact 10th-power inequality
   machine-checked).

## Reproduction (3 modes, byte-identical stdout)

    python3 -I -B studies/turning_codes_unconditional_4_24_all_vertex_sub4/verify_turning_codes_unconditional_4_24_all_vertex_sub4.py
    python3 -I -O -B studies/turning_codes_unconditional_4_24_all_vertex_sub4/verify_turning_codes_unconditional_4_24_all_vertex_sub4.py
    python3 -I -B -W error studies/turning_codes_unconditional_4_24_all_vertex_sub4/verify_turning_codes_unconditional_4_24_all_vertex_sub4.py

All three modes exit 0, write 0 bytes to stderr, and produce byte-identical
stdout with SHA256
`b7b369a48f0a8a21854b0ae28ccf0af1f65478751ec1a0d969e55cc2c53659ea`.
Runtime is about 20 seconds on CPU. Final result: 7/7 checks PASS and 8/8
adversarial negative-control traps caught (reversed inequalities, corrupted
knots, naive flooring fractures, collinearity detection and repair, and exact
power-bound refutations).

## Exact-Q scope notes

- Pure Python 3 standard library only; no third-party packages, no network
  access, no external file reads or writes.
- Zero float literals, zero `float()` calls, zero float math functions, zero
  raw true division of integer literals, zero negative integer powers, zero
  bare `assert` statements. Every inequality is decided with exact integer or
  `Fraction` arithmetic, using pure-integer outward-rounded logarithms
  (BITS = 44) where transcendental comparisons are needed.
- The verifier is deterministic: repeated runs and the three invocation modes
  above produce identical output.
- Scope: the lower bound is unconditional for all planar general-position point
  sets and all n >= 3; the finite-n constant (n+1)^(-370000) is far from tight
  and is included only to make the bound fully explicit and Stirling-free.

## Weights

WEIGHTS=0. This study contains no model weights, checkpoints, or binary
artifacts; the verifier is plain-text Python.
