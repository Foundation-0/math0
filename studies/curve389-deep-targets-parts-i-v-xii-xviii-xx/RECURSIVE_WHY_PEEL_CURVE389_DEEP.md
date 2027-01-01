# Why Peel: Curve-389 Deep Targets, False-Bedrock Sieve T1 to T4

## Purpose

The Curve-389 manuscript family claims infinite arithmetic/analytic
conclusions (Bloch-Kato order formulas, Frobenius semisimplicity,
weight-monodromy, cuspidal L-zero encoding, spectral-flow height
identities). Every one of those claims has a *finite algebraic shadow*
(finite-field point counts, finite-dimensional linear algebra, finite
module lengths). "Peeling" means: verify the finite shadows
exactly, and refuse, with explicit counterexamples, to let any finite
shadow result be promoted to the infinite claim. This document records
the mandatory T1 to T4 false-bedrock sieve applied to all scripts in this
study and the independent oracle's verdicts.

## The T1 to T4 false-bedrock sieve

- **T1: Float contamination.** No float literal and no float-producing
  division may appear in any exact claim. Audit: source grep plus
  runtime inspection of printed values (exact `Fraction` ratios only).
- **T2: Assert/debug dependence.** No bare `assert`; behavior must be
  identical when asserts are stripped (`-O`) and when warnings are
  errors (`-W error`). Audit: 3-mode byte-identical parity
  (`-I -B`, `-I -O -B`, `-I -B -W error`), 0-byte stderr, exit 0,
  `PYCACHE=0`.
- **T3: Toothless detectors.** Every detector must carry a matched
  null that can actually fail; tautological checks (`check(True)`,
  `check(0==0)`, self-comparisons, hardcoded constants, circular
  "verifications" that compare a formula to itself) are false bedrock.
- **T4: Forced links (NO_FORCED_LINK).** No finite shadow identity may
  be presented as evidence for an infinite arithmetic/analytic claim.
  Every promotion attempt must be met with an exact counterexample or
  an explicit boundary line.

## Sieve results

### T1: PASS on all three scripts

No float literals; all divisions are `Fraction`-typed; printed exact
values are integer or `Fraction` ratios (e.g. `25/2`,
`-2835.../47399...`). Independent oracle: 285 checks, zero floats.

### T2: PASS on all three scripts

3-mode parity byte-identical, 0-byte stderr, exit 0, no `__pycache__`,
on: the independent oracle, first companion script, second companion script.
The second companion script calls `main()` at module level without a
`__name__` guard. Parity still holds; noted, not a violation.

### T3: PASS on first companion script and on the oracle; PARTIAL PASS on second companion script (residual notes below)

First companion script defects (all confirmed by exact recomputation, all fixed
in the current version, re-verified):
1. Genus-2 curve `y^2 = x^5+x+1` is **singular at p = 3, 7, 23**
   (gcd(f,f') mod p nontrivial; common roots x = 1, 4, 16). The first version applied
   the genus-2 Weil bound there with no smoothness gate. The current version gates and
   skips, confirmed correct.
2. The first version's "N2 formula" lines compared the formula to itself (circular).
   The current version adds an independent brute-force F_{p^2} counter; its 8 counts
   (16, 36, 48, 144, 192, 324, 336, 576) match this oracle's own
   independent F_{p^2} implementation 8/8, and match the charpoly
   prediction; a wrong trace a+1 is detected by the count (55 != 48).
3. The first version's matched nulls varied D while checking S(P,P), which does not
   involve D, toothless. The current version varies G (S: 5 -> 10), has teeth.

Second companion script defects (first version) and current status:

First-version defects (all confirmed by source audit): `check(True, ...)`,
`check(0 == 0, ...)`, `check(1 == 1, ...)` and a self-equality behind
the printed "Bloch-Kato finite shadow verified" line; rational-only
integrality examples; hardcoded matched-null constants; circular
Pontryagin "dual" (`sorted` same exponent list); admitted Herbrand
quotient confusion in comments.

Current version (re-reviewed by this oracle): tautologies removed (grep-clean);
kernel/image/cokernel now computed by explicit enumeration
(|ker f| = p, |coker f| = p checked for p = 2,3,5); self-duality
f^ = f verified by exhaustive pairing enumeration, making the
dual-kernel inference sound; Pontryagin pairing verified left+right
nondegenerate by enumeration; Bloch-Kato shadow now enumerates
D^G, im(g-1), D_G, ker(N), H^0, H^1 for 4 group actions and verifies
the Herbrand quotient |H^0|/|H^1| = 1 (correct for finite modules);
integrality now uses a genuine exact Quad class in Q(sqrt(d)) with
minpoly monic-over-Z checks. Residual notes (not blocking, recorded
for the record):
1. p-adic length values are still hand-annotated from enumerated sizes
   (e.g. `len_Dinv = 1  # log_3(3)`) rather than computed as log_p.
2. The "7 elliptic curve Frobenius examples" use traces never verified
   against actual point counts; the one comment naming a curve
   ("y^2 = x^3 + x + 1 over F_5, #E = 4") is factually wrong. This
   oracle's independent count gives #E = 9, a = -3. The Quad algebra
   itself is genuine; the curve provenance is not.
3. No sharpness nulls on the integrality bounds (the lambda/p
   direction), covered by this oracle's nulls instead.
Genuine in the second companion script (acknowledged): Jordan-block minimal-polynomial
semisimplicity obstruction over Q; substitution-method proof
rank(<2,2,2>) >= 5 (block-structure argument valid; its code check
samples 624 coefficient vectors, the comment proof carries the weight);
Strassen rank-7 decomposition.

Oracle T3 self-audit: 64 matched nulls, all caught (NULL-CAUGHT),
0 missed; every VERIFIED line has a null that can fail.

### T4: ENFORCED (NO_FORCED_LINK), with exact counterexamples

Boundary lines are emitted by the oracle for every part. Exact
falsifications of unqualified manuscript readings in finite shadows:

- **Part XX**: finite positive-integral counts on a toy quartic graph
  fix only a finite Dirichlet polynomial; exact `Fraction` rational
  extensions R1 != R2 agree on all counted data (s = 0..4) yet carry
  different poles (7 vs 11). No finite count forces the claimed
  cuspidal L-zero poles 1/2 + 1/(4j) +/- i(y+1).
- **Part XVIII**: a nonzero skew operator has charpoly T^2 + 1/3,
  discriminant -4/3 < 0 exactly. No real eigenvalues, so real spectral
  flow s_j(u) = u*lambda_j has no finite-dimensional real shadow.
  Strict per-branch positivity is false whenever a stationary branch
  exists: P = (-3,1,-2) in ker D gives ||P_±||^2 = 0 exactly with
  ||P||^2 = 14 (demonstrated inside the first companion rank-3 toy).
  The height identity sum ||P_j||^2 = 2*hhat(P) is Pythagoras plus the
  normalization hhat = ||.||^2/2, a convention, not a theorem
  (rescaling hhat by 3 breaks it exactly).
- **Part V**: the Jordan block [[1,1],[0,1]] over every F_p
  (p = 3..23) is non-semisimple ((A-I)^2 = 0, A-I != 0); the
  semisimplicity hypothesis is not finite-stateable. Integrality bounds
  verified exactly with sharpness nulls; grade bound
  |j| <= min{w-2a, 2b-w} verified with violation nulls.
- **Parts XII/XIII**: ord(D) = 1 but ord(D^!) = 0 exactly for
  A = diag(1,2), q = 3 (A^! = q*A^-T). Tate-dual order invariance is
  not a finite-algebra identity; it is the global functional equation.
  dim H^1_f = ord L_fin likewise: both sides are finite-computable in
  toys yet no finite identity links them.

## Verdict

Finite shadows verified exactly where they are genuine (Weil bounds,
Frobenius charpoly identities with independent F_{p^2} counts, twist
trace-sign and twist-trivial-over-F_{p^2} identities, tensor-rank
brackets 4 <= rank(<2,2,2>) <= 7, Jordan obstructions, finite module
length conservations). Every infinite claim remains **unlinked** from
its finite shadow: NO_FORCED_LINK stands on all five parts. First
companion script accepted after re-review (independent F_{p^2} counts match this
oracle's third implementation 8/8; residual minor note: quartic section
ungated, though the Fermat quartic is smooth at all odd p). Second
companion script accepted with the three residual notes recorded above.
