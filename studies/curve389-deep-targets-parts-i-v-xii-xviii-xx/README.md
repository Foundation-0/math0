# Curve 389 Deep Targets: Exact Finite-Shadow Verification

This study verifies the finite algebraic shadows of five parts of the Curve 389 manuscript family (Parts I, V, XII/XIII, XVIII, XX) using exact integer and rational arithmetic. Three standalone Python scripts check tensor rank bounds, elliptic curve point counts, Frobenius semisimplicity, finite module lengths, and spectral flow identities.

An independent oracle script re-derives every number with zero shared code and falsifies naive readings of the infinite claims.

Upstream provenance: `openai/math` commit `a2bbc6fd`.

## Scripts

| Script | Purpose | Checks |
|--------|---------|--------|
| `verify_curve389_i_v_xii.py` | Parts I, V, XII/XIII finite shadows | All checks passed (exit 0) |
| `verify_curve389_xx_xviii.py` | Parts XX, XVIII finite shadows | All checks completed (exit 0) |
| `verify_curve389_deep_independent.py` | Independent oracle, zero shared code | 285 total: 200 verified, 14 falsified, 64 null-caught, 7 boundary, 0 fail |

All three scripts use pure stdlib `int`/`Fraction` arithmetic with zero bare `assert`s and zero floats in exact claims. Output is byte-identical across three modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`. Stderr is 0 bytes in all modes. No `__pycache__` is written.

## Part I: Tensor rank bounds

The script verifies `4 <= rank(<2,2,2>) <= 7` exactly. The lower bound 4 comes from flattening ranks (all three modes give rank 4). The upper bound 7 comes from Strassen's 7-term decomposition, verified entry-by-entry across all 64 tensor entries.

The substitution method proves `rank(<2,2,2>) >= 5` by checking 624 coefficient vectors. Site-map monotonicity (`rank(MAN) <= rank(A)`) holds over Q and mod p for p in {3,5,7,11,13,17,19,23}. A strict-decrease null confirms the bound can fail. Hankel matrix rank nulls confirm the detector has teeth.

## Part V: Frobenius semisimplicity and integrality

Jordan blocks `J_n(lambda)` with `n >= 2` are non-semisimple over every tested prime (minpoly not squarefree). The control `diag(1,2)` is semisimple.

Integrality bounds are verified on 7 elliptic curve Frobenius examples: `Q^(-a)*lambda` and `Q^b/lambda` are algebraic integers (monic minpoly over Z). Sharpness nulls confirm `lambda/p` is NOT an algebraic integer (coefficient 1/p). The grade bound `|j| <= min{w-2a, 2b-w}` is verified with violation nulls.

## Parts XII/XIII: Finite module lengths and Bloch-Kato shadows

Exact sequence length conservation (`len(B) = len(A) + len(C)`) is verified by explicit enumeration on 4 examples. Pontryagin duality is verified via the perfect pairing `<x,y> = xy/p^n mod 1` on Z/2^n for n=1..4.

Group cohomology `H^0`, `H^1`, `ker(N)`, `im(g-1)`, `D^G`, `D_G` are computed by iterating over group elements for 4 group actions. The Herbrand quotient `|H^0|/|H^1| = 1` holds.

The oracle falsifies Tate-dual order invariance as a finite-algebra identity: for `A = diag(1,2)`, `q = 3`, we get `ord(D) = 1` but `ord(D^!) = 0` exactly.

## Part XVIII: Spectral flow and height identities

A nonzero skew operator has charpoly `T^2 + 1/3` with discriminant `-4/3 < 0` exactly, so it has no real eigenvalues. Real spectral flow `s_j(u) = u*lambda_j` has no finite-dimensional real shadow.

Strict per-branch positivity is falsified: `P = (-3,1,-2)` lies in `ker(D)` for the rank-3 toy `D = [[0,2,1],[-2,0,3],[-1,-3,0]]`, giving `||P_±||^2 = 0` exactly with `||P||^2 = 14`. The manuscript claim "each term strictly positive for every nontorsion P" is false in the finite shadow.

The height identity `sum ||P_j||^2 = 2*hhat(P)` is Pythagoras plus the normalization `hhat = ||.||^2/2`. Rescaling `hhat` by 3 breaks it exactly, confirming it is a convention, not a theorem.

## Part XX: Curve point counts and Weil bounds

Elliptic curve point counts over F_p satisfy the Weil bound `dev^2 <= 4p` for all 8 tested primes (p = 3,5,7,11,13,17,19,23). Independent brute-force F_{p^2} counts match the Frobenius charpoly prediction `p^2+1-(a_p^2-2p)` exactly. Twist identities hold: `N + N_twist = 2(p+1)` over F_p, and twists become trivial over F_{p^2}.

The genus-2 curve `y^2 = x^5 + x + 1` is singular at p = 3, 7, 23 (gcd(f,f') mod p nontrivial). The verifier gates on smoothness and skips singular primes. The Fermat quartic `x^4+y^4+z^4=0` is smooth at all odd p and satisfies the genus-3 Weil bound `dev^2 <= 36p`.

## NO_FORCED_LINK boundaries

No finite shadow verified here promotes to any infinite arithmetic or analytic claim. The oracle enforces this with exact counterexamples:

- **Part XX**: Two exact `Fraction` rational extensions R1 and R2 agree on all counted data (s = 0..4) yet carry different poles (7 vs 11). No finite point count forces the claimed cuspidal L-zero poles.

- **Part XVIII**: The skew operator discriminant is negative, so real spectral flow has no finite-dimensional real shadow. Strict positivity fails on the stationary branch.

- **Part V**: Jordan block toys satisfy every finite Weil-Deligne-shaped condition yet violate semisimplicity. The semisimplicity hypothesis is not finite-stateable.

- **Parts XII/XIII**: `ord(D) = 1` but `ord(D^!) = 0` exactly. Tate-dual order invariance is the global functional equation, not a finite-algebra identity.

- **Part I**: Finite flattening and substitution bounds bracket tensor rank but do not promote to infinite Euler-product or spectral claims.

## Documents

- `CURVE389_I_V_XII_EXACT_STUDY.md`: Detailed verbatim extracts and verification results for Parts I, V, XII/XIII.
- `CURVE389_XX_XVIII_EXACT_STUDY.md`: Detailed verbatim extracts and verification results for Parts XX, XVIII.
- `RECURSIVE_WHY_PEEL_CURVE389_DEEP.md`: The T1 to T4 false-bedrock sieve (float contamination, assert dependence, toothless detectors, forced links) applied to all three scripts.

## Reproducing

```bash
python3 -I -B verify_curve389_i_v_xii.py
python3 -I -B verify_curve389_xx_xviii.py
python3 -I -B verify_curve389_deep_independent.py
```

Each script exits 0 on success. The independent oracle prints a summary line: `SUMMARY total=285 verified=200 falsified=14 survived=0 null_caught=64 boundary=7 fail=0 null_missed=0`.
