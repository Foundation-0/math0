# Audit log 007: cliff theorem, left neighbour, Claim 3

Clean-room audit. The auditor read only the brief (the three statements and their claimed proofs). No probe file and no other study file was opened. Script: verification/checks/check_007_cliff.py (standard library, exact integers, no floats in any decision).

Run: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`. All three exit 0, stdout byte-identical, sha256 of stdout 4fc003392851764e39f65f78cffecf741f4edee190c18d352d7f4d0ef074093b. About 3 s CPU per run.

Notation: t = m^R, n = m t + 1 = m^(R+1) + 1, X = m^(R+1), k = R + 1.

## Theorem 1 (cliff): mu(m^(R+1)+1, R) < m^R for R >= 2, m >= 2

Verdict: VERIFIED. Label: proof judged sound by reading (all R >= 2, m >= 2), plus exact finite checks.

Step-by-step reading.

- Step 1, windows. SOUND. Two elements with last coordinates in one window of t residues differ by a nonzero code element whose last coordinate has centred size at most t-1 (n > 2(t-1)), so some other coordinate has centred size >= t.
  - Two half-open cyclic intervals of length t are disjoint exactly when the centred difference of their starts is >= t, so the cubes are disjoint. Slicing: a cube meets exactly t slices x_d = z. Cubes meeting one slice overlap in coordinate d, so their sections are disjoint (d-1)-cubes.
  - Hence t N_d <= n N_(d-1). With N_1 = floor(n/t) = m (t >= 2) and induction, N_d <= floor((m t + 1) m^(d-1) / t) = m^d + floor(m^(d-1)/t) = m^d because m^(d-1) < m^R = t for d <= R. Each residue lies in exactly t windows, so the window counts sum to t n. Each is at most t, so each equals t.
  - Consecutive windows give f(z) = f(z+t). gcd(m^R, m^(R+1)+1) = 1 makes f constant, and the sum n makes f = 1. The coordinate map C -> Z/n is then a bijective homomorphism, so that coordinate of c is a unit. Symmetric in coordinates.
- Step 2, classes. SOUND. Index of K is n^k / |C| = n^R. A difference of two distinct points of B lies in (-n,n) x (-t,t)^R, so it is nonzero mod n, its last R coordinates have centred size < t, and its first coordinate has centred size >= t.
  - Points of one class therefore have distinct first coordinates, pairwise cyclically >= t apart: at most floor(n/t) = m, and m points force gaps t (m-1 times) and t+1 (once). The deficiency sum m n^R - n t^R counts empty classes with deficiency m.
  - The bound "full classes >= n^R - deficiency" only uses deficiency >= 1 per non-full class, so empty classes are handled. A full class gives exactly m-1 ordered pairs with q_1 - p_1 = t mod n (no non-adjacent pair differs by t, since those forward differences lie in [2t, n-t]).
  - Non-full classes can only add pairs. Lower bound (m-1) n (t^R - (m-1) n^(R-1)) is correct.
- Step 3, exact pair count. SOUND. c_1 = 1, so the first-coordinate map on C is a bijection and t c is the unique element with first coordinate t. For a pair (p,q) in B, q_i - p_i lies in (-t,t) and is congruent to eta_i.
  - Since 2(t-1) < n there is at most one such integer, equal to eta_i when |eta_i| <= t-1. Count: n choices of first coordinates times prod (t - |eta_i|), else 0. The tie at n/2 (n even, m odd) has |eta| = n/2 > t-1, so the count is 0 either way.
- Step 4. SOUND. t and a_i are units, so eta_i != 0. m t = n - 1 = -1 mod n, so m (t c) = -c = (-1, m eta_1, ..., m eta_R). If every |eta_i| < t/m then every |m eta_i| < t < n/2, so -c has distance < t, a contradiction.
  - So some |eta_i| >= t/m = m^(R-1), and since every |eta_i| >= 1, the count is at most n (t - t/m)(t-1)^(R-1). The case "some |eta_i| > t-1" gives count 0, which also satisfies this bound.
- Step 5, algebra. SOUND. Exact identities: (t - t/m)(t-1)^(R-1) = (m-1)(X-m)^(R-1) (no power of m remains), and t^R = m^(R^2) = m X^(R-1). So the Step 5 inequality, divided by m-1 > 0, is exactly m X^(R-1) <= (m-1)(X+1)^(R-1) + (X-m)^(R-1), and D_t = (m-1) D_X where D is "left minus right". Checked as integer identities for R = 1..10, m = 2..60.
- Step 5, analysis. SOUND. (1+e)^(R-1) <= exp((R-1)e). 0 < 1 - m e = 1 - 1/t, so (1-me)^(R-1) <= exp(-m(R-1)e). h'(s) = (m-1)e^s - m e^(-ms) < 0 iff s < ln(m/(m-1))/(m+1), so h(s) < h(0) = m on (0, s0]. Range: ln(m/(m-1)) >= 1/m, so (R-1)(m+1) < m^R suffices.
  - True at R = 2 (m+1 < m^2) and by induction (m^(R+1) > m(R-1)(m+1) >= R(m+1) for R >= 2). R = 2, m = 2: s = 1/8 < ln(2)/3. At R = 2 the X form is exactly mX > mX - 1. At R = 1 it is an equality (checked m = 2..60).

No gap found. No repair needed.

Exact finite checks (script):
- Step 5 in the t, n form and the X form, R = 1..10, m = 2..60 (590 pairs): strict for R >= 2, equality for R = 1, both identities hold.
- Exhaustive mu by canonical search (engine A): mu(9,2) = 3, mu(28,2) = 8, mu(65,2) = 14, mu(126,2) = 23, mu(17,3) = 7, mu(33,4) = 11, mu(82,3) = 25, all below t. Existence-only search: no code reaches 36 at (R,m) = (2,6), n = 217. None reaches 32 at (5,2), n = 65. Engine B (no symmetry reduction, box-membership test, no shared code) confirms n = 9, rank 2: distance 3 exists, 4 does not.
- Slicing bound: exhaustive backtracking shows no 5 pairwise disjoint t x t squares in the torus for (n,t) = (9,4), (17,8), (33,16). 4 are attained.
- Lemmas on real objects, rank one, n = m^2+1, m = 2..8: every generator of distance >= m has both coordinates units, f = 1 in both coordinates, every window holds exactly t, all n classes are full, and the gaps are (t,...,t,t+1).
  - The brute class-by-class pair count equals n (t - |eta|) and equals the lower bound (m-1) n, forcing |eta| = 1. Exactly two codes reach distance m for each m: <(1,m)> and <(1,-m)>.
- Rank two, n = m^3+1, m = 2,3: the Step 3 formula equals a brute class-by-class pair count for every (a,b) in (Z/n)^2 (81 and 784 pairs, not only units). For every unit pair, eta_i != 0. When some |eta_i| >= t/m the formula count is below the needed count (max 54 < 63 at n = 9, max 1344 < 1400 at n = 28). When all |eta_i| < t/m the code (1,a,b) has distance < t directly.

Not covered: R >= 3 with m >= 4, R >= 4 with m >= 3, R >= 6 by search (reading only). The slicing bound was tested only in dimension 2.

## Theorem 2: mu(m^3 - 1, 2) = m^2 - 1 for m >= 2

Verdict: VERIFIED. Label: proof judged sound by reading (all m >= 2), plus exact finite checks.

- Upper bound. SOUND. Pigeonhole on the d^3 integer points of [0, d-1]^3 against n^2 classes: if d^3 > n^2, two points share a class, their difference is a nonzero vector of sup norm <= d-1 < n, nonzero mod n, and lies in C. So distance d gives d^3 <= n^2.
  - (m^3-1)^2 - (m^2-1)^3 = 3m^4 - 2m^3 - 3m^2 + 2 > 0 for m >= 2, and (m^3-1)^2 < m^6, so floor(n^(2/3)) = m^2 - 1. Checked exactly for m = 2..1000.
- Lower bound. SOUND. j = 1..n-1 has base-m digits (d2 d1 d0), not all 0 and not all m-1. j m and j m^2 mod m^3 - 1 are the cyclic rotations (checked digit by digit for every j, m = 2..12). Residues in [m^2 - 1, m^3 - m^2] have centred size >= m^2 - 1.
  - A rotation with leading digit in [1, m-2] lies in [m^2, (m-1)m^2 - 1], inside that range. Otherwise digits are in {0, m-1}, mixed, so one or two of them equal m-1. The rotations (m-1,0,0) = m^3 - m^2 and (0,m-1,m-1) = m^2 - 1 cover both. For m = 2 the first case is empty and the second applies.
  - c_1 = 1 meets the prime condition.
- Exact finite: generator distance is exactly m^2 - 1 for m = 2..12. Exhaustive mu(7,2) = 3, mu(26,2) = 8, mu(63,2) = 15, mu(124,2) = 24 (m = 2..5). Engine B agrees at n = 7.

Not covered: exhaustive search beyond m = 5 (the proof covers all m).

## Claim 3: for m in {2,3,4,5}, 2 <= q <= m^2, mu(mq,2) >= q iff q <= (m-1)m or q = m^2

Verdict: VERIFIED. Label: exact finite (engine A exhaustive, engine B on the five smallest instances).

mu(mq, 2) for q = 2..m^2:
- m = 2: 2, 2, 4
- m = 3: 2, 3, 4, 5, 6, 6, 6, 9
- m = 4: 4, 4, 5, 6, 6, 8, 9, 9, 10, 11, 12, 12, 12, 13, 16
- m = 5: 4, 5, 6, 7, 9, 9, 10, 11, 12, 12, 13, 14, 16, 16, 16, 17, 18, 19, 20, 20, 20, 21, 21, 25

Engine B agrees at (m,q) = (2,2), (2,3), (2,4), (3,2), (3,3). The symmetry reduction used by engine A matches a full unreduced search for rank 2, n = 2..10, and rank 1, n = 2..29.

Not covered: m >= 6.

## Controls (each must be rejected, and all were)

C1 strict Step 5 inequality at R = 1. C2 the cliff at R = 1 (codes of distance m exist at n = m^2+1, m = 2..6). C3 mu(7,2) >= 4 (both engines). C4 the shifted pair formula n prod (t - |eta| + 1) against the brute count at n = 9. C5 mu(21,2) >= 7. C6 the perturbed generator (1, m, m^2+1) mod m^3 - 1 reaching m^2 - 1, m = 3..6.

## Observations

- The cliff bound is far from tight away from small cases: mu(33,4) = 11 and mu(65,5) = 26 (computed during the audit, not printed by the script) against t = 16 and 32. mu(65,2) = 14 and mu(126,2) = 23 against 16 and 25. For (R,m) = (2,2), (2,3), (3,2) mu = t - 1.
- At the R = 1 boundary the proof's chain is tight at every step (all classes full, pair count equal to the lower bound, |eta| = 1), which matches the equality in Step 5.
