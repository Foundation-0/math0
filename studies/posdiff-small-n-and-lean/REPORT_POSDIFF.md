# Positive-part difference sets: the optimal exponent is 1/2

For finite S in Z^d let D_+(S) = { (x - y)_+ : x, y in S }, with the positive part taken in each coordinate. Let h_d(n) be the minimum of |D_+(S)| over n-point S in Z^d, and h(n) = min over d of h_d(n). Both are nondecreasing in n, because D_+ of a subset is a subset.

## Prior-art and scope note

Audit date 2026-12-21. The pages for Erdos problem 539 and two classical papers (Granville and Roesler 1999, Hegyvari, Lev and Pach 2008) could not be read; their content is taken from the two preprints below.

**Already in the 2026 literature (not claimed as new here):**

- The exponent 1/2 and the bound h(n) <= sqrt(n) exp(C sqrt(log n)): ProofCouncil, arXiv:2607.09474, July 2026, Theorem A.1. Results 2 and 3 below rebuild the same separated suspension. The differences are minor: dimension 2^k (their construction uses 3*2^s - 1, so ours needs fewer dimensions, for example 4 against 5 for the same step) and the explicit constant 4.1.

- The lower bound of Result 1, ceil(sqrt(2n - 1)), is weaker than ProofCouncil Proposition A.4, (1 + sqrt(8n - 7))/2. The best known lower bound is sqrt(n) exp(c sqrt(log n / log log n)) (Sarfraz-Ahmed, Zenodo 23481037, October 2026, not refereed).

- Result 4, h_2(n) of order n^(2/3), is classical (Freiman and Lev; Granville and Roesler). Result 5, the fixed-dimension recursion e_d and its table, is Theorem 1.2 of Sarfraz-Ahmed.

**Not found in either preprint (claimed here):**

- Result 6: h(n) = n for n <= 6 and h(7) = 6 in every dimension, from exact decision trees over all extreme vectors (232802 of them for n = 6). It has not been checked against the two classical papers.

- A Lean 4 file with no imports (`PosDiffBounds.lean`) for the 2^k-dimension upper bound, the exponent 1/2, the product rule, the lower bound and the hexagon. Both preprints have Lean proofs that use Mathlib; the packaging is the only difference.

## 1. Results

| # | Statement | Origin | Python | Lean |
|---|---|---|---|---|
| A | h_1(n) = n | earlier | chains only | proved |
| B | Product rule: sizes of S and D_+ both multiply | earlier | example | proved (equal-size factors, covering form) |
| C | Hexagon S_7: 7 points, 6 values | earlier | checked | proved |
| 1 | h(n) >= ceil(sqrt(2n - 1)) in every dimension | earlier | tested on examples | weaker form n <= h(n)^2 proved |
| 2 | For q = 2^k and m >= 1, a set in Z^q with m^(2q-1) points and at most (3^q - 2^q) m^q values | earlier | small cases | proved |
| 3 | inf log\|D_+(S)\| / log\|S\| = 1/2, and h(n) <= sqrt(n) exp(4.1 sqrt(log n)) for n >= 2 | earlier | explicit cases | exponent proved; the exp(...) form is on paper |
| 4 | h_2(n) has order n^(2/3) | earlier | formulas and examples | paper proof |
| 5 | h_d(n) = O(n^(e_d)), e_d given by a recursion | earlier | recursion values | paper proof |
| 6 | h(n) = n for n <= 6, and h(7) = 6, in every dimension | earlier | complete certificate check | not formalized |

Result 3 settles the exponent: the best exponent found before it was log 6 / log 7, about 0.921. Result 6 proves that h(n) = n for n <= 6 and that h(7) = 6.

## 2. Lower bound (Result 1)

Let D = D_+(S). The vector x - y equals (x - y)_+ - (y - x)_+, so it is determined by a pair in D x D. Hence |S - S| <= |D|^2.
Order S lexicographically as s_1 < ... < s_n. The vectors s_i - s_1 and s_1 - s_i give 2n - 1 distinct differences. So |D|^2 >= 2n - 1.

## 3. Twisted doubling (Result 2)

Fix m >= 1. Let S_0 = {0, ..., m-1} in Z and N_k = m^(k+1). Write a + t for adding t to every coordinate of a. Define

S_(k+1) = { (a + z N_k, b + (m-1-z) N_k) : 0 <= z < m, a, b in S_k }.

**Size.** By induction the coordinates of S_k lie in [0, N_k). So z, a, b can be recovered from the point, |S_(k+1)| = m |S_k|^2, and |S_k| = m^(2q-1) with q = 2^k.

**Differences.** Let E_k = S_k - S_k. Each difference in S_(k+1) is determined by z - z' and two elements of E_k, so |E_(k+1)| <= (2m-1)|E_k|^2 and |E_k| <= (2m-1)^(2q-1).

**Positive parts.** Take two points with block indices z and z'.
- If z = z', the shifts cancel and the value lies in D_+(S_k) x D_+(S_k).
- If z > z', the first half is positive in every coordinate, so it equals a - a' + (z - z')N_k. The second half is 0. This gives at most (m-1)|E_k| values.
- If z < z', the same holds with the halves exchanged.

Therefore |D_+(S_(k+1))| <= |D_+(S_k)|^2 + 2(m-1)(2m-1)^(2q-1) <= |D_+(S_k)|^2 + 4^q m^(2q).

**Constant.** Claim: |D_+(S_k)| <= (3^q - 2^q) m^q. This is an equality for k = 0. For the step, (3^q - 2^q)^2 + 4^q = 9^q - 2*6^q + 2*4^q, and this is at most 9^q - 4^q exactly when 3*4^q <= 2*6^q. That is (3/2)^q >= 3/2, which holds for q >= 1.

## 4. The exponent is exactly 1/2 (Result 3)

By Result 2 the exponent is at most q(log m + log 3) / ((2q-1) log m). Let m tend to infinity, then q: the limit is 1/2. Result 1 shows no set with at least two points has exponent below 1/2. (The infimum is in fact not attained: 2n - 1 > n for n >= 2.)

For all n >= 2, put L = log n and choose q = 2^k with sqrt(L) <= q < 2 sqrt(L) (or q = 1 if sqrt(L) < 1). Let m be least with m^(2q-1) >= n, so m <= 2 n^(1/(2q-1)). By monotonicity

h(n) <= (3m)^q <= 6^q n^(1/2 + 1/(2(2q-1))).

For L >= 1, 2q - 1 >= sqrt(L), so the factor beyond sqrt(n) is at most exp((2 log 6 + 1/2) sqrt(L)) <= exp(4.1 sqrt(L)). For L < 1 we have n = 2 and h(2) = 2, which also satisfies the bound.

Exact examples:

| d | m | \|S\| | \|D_+(S)\| | exponent |
|---|---|---|---|---|
| 2 | 3 | 27 | 21 | about 0.924 |
| 2 | 8 | 512 | 176 | about 0.829 |
| 4 | 3 | 2187 | 877 | about 0.881, below 9/10 |
| 8 | 3^40 | m^15 | at most (3m)^8 | at most 41/75 |
| 64 | 3^100 | m^127 | at most (3m)^64 | at most 1616/3175 |
| 1024 | 3^1000 | m^2047 | at most (3m)^1024 | at most 128128/255875 |

The product rule keeps the exponent fixed, so tensor powers of any example give arbitrarily large sets with the same exponent.

## 5. The plane (Result 4)

**Upper bound.** For w >= 1 let L = 2w^2 and B_w = { x in [0,L]^2 : |x_1 + x_2 - L| <= w }. Then |B_w| = 4w^3 + w^2 + w + 1 and |D_+(B_w)| = 6w^2 - w + 1.

- Size: the line x_1 + x_2 = L + j has L + 1 - |j| points; sum over |j| <= w.

- Values with both coordinates of x at least those of y: u_1 + u_2 <= 2w. Each such u >= 0 occurs: choose y_1 with max(0, u_2 - w) <= y_1 <= min(L - w, L - u_1), set y_2 = L - w - y_1 and x = y + u. There are (2w+1)(w+1) of them.

- All other values are (t,0) or (0,t) with t <= L, realized by (t, L-t) and (0, L), and symmetrically. Those with t > 2w add 2(2w^2 - 2w).

Hence h_2(n) <= (13.5^(1/3) + o(1)) n^(2/3), where 13.5^(1/3) is about 2.381. The planar tower (k = 1) has m^3 points and, in every checked case, exactly 3m^2 - 2m values.

**Lower bound.** Let |S| = n, M = |D_+(S)| and r = ceil(sqrt(M)). Then **n <= (2r - 1)(r^2 + M - 1)**, so n <= (4 + o(1)) M^(3/2).

Proof. Subtracting all points from one with maximal first coordinate gives a distinct value for each distinct first coordinate, so there are at most M of these; likewise for second coordinates. Replace coordinates by ranks, which preserves order, so S sits in an M by M grid. Cut the grid into r by r blocks, at most K = ceil(M/r) <= r per side.

The blocks lie on at most 2r - 1 diagonals. On a diagonal, let y be a point of S in the lowest nonempty block. Every point x of S in a higher block of that diagonal exceeds y in both coordinates, so in the original coordinates (x - y)_+ = x - y; these values are distinct and nonzero, and there are at most M - 1 of them. The lowest block has at most r^2 points.

Sum over diagonals.

## 6. General fixed dimension (Result 5)

Let e_1 = 1 and, for d >= 2, e_d = s/(1+s) with s = min over a + b = d of (e_a + e_b).

| d | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|
| e_d | 1 | 2/3 | 5/8 | 4/7 | 31/55 | 26/47 | 67/123 | 8/15 |

At d = 2^k this is d/(2d-1). Claim: for each d there is C such that for every X >= 1 some A in Z^d has X <= |A| <= CX, |A - A| <= CX and |D_+(A)| <= C X^(e_d).

Proof. For d = 1 use an interval. Otherwise take the optimal split a + b = d and such sets A, B at scale X. All e_i > 1/2, so s > 1. Use m = ceil(X^(s-1)) blocks, shifted oppositely as in Section 3 with spacing beyond both diameters.

Then |S| = m|A||B| has order X^(1+s), |S - S| <= (2m-1)|A-A||B-B| has the same order, and |D_+(S)| <= |D_+(A)||D_+(B)| + (m-1)(|A-A| + |B-B|) = O(X^s). Since X is arbitrary, all scales are reached after changing C.

So sqrt(2n-1) <= h_d(n) <= C_d n^(e_d).

## 7. Small sets (Result 6)

**Theorem.** h(n) = n for n <= 6 in every dimension, and h(7) = 6.

Chains give h(n) <= n, and S_7 gives h(7) <= 6. Monotonicity gives h(7) >= h(6). It remains to show |D_+(S)| >= n for 2 <= n <= 6; n = 1 is trivial.

**Setup.** Label the points x_0, ..., x_(n-1) along a linear extension of the coordinatewise order, and put w_ji = (x_j - x_i)_+. Then w_ji is nonzero for j > i. A decision tree keeps a list of pairwise distinct values, starting with 0. Each node picks some w_ji and branches on which listed value it equals, or adds it as a new value.

A leaf either has n distinct values, or its assumed equalities force a contradiction: some w_ji = 0 with j > i, or two listed values equal.

**Why a finite check covers all integer coordinates.** An equality of vectors w holds separately in each coordinate. Fix one coordinate and the weak order of its n entries. On that closed order cone every (x_j - x_i)_+ is linear in the consecutive gaps g >= 0. The assumed equalities therefore cut out a polyhedral cone in g, which is generated by its extreme rays.

If two entries agree on every extreme ray, they agree on the cone. An extreme ray with k positive gaps is the unique solution line of k - 1 independent equations between sums of consecutive gaps; after cancelling common gaps these are equalities of two disjoint blocks. The verifier enumerates all such lines for k <= 5 and all placements of n points on them.

If a required inequality fails on all of these vectors that satisfy the assumed equalities, it fails in every coordinate, in every dimension.

| n | extreme vectors | contradiction leaves | count leaves |
|---|---|---|---|
| 2 | 2 | 0 | 1 |
| 3 | 12 | 1 | 2 |
| 4 | 122 | 13 | 7 |
| 5 | 3300 | 150 | 56 |
| 6 | 232802 | 2331 | 614 |

There are 1, 1, 3, 20, 266 positive gap vectors for k = 1, ..., 5, with maximal span 16.

**Bounded-box trees are insufficient.** Decision trees searched only over bounded coordinates can pass on the box and still fail on the complete list of extreme vectors; an n = 6 tree found that way contained a leaf that is not contradictory. The trees in `certs/` were generated from the complete list and are the only ones used.

## 8. Formalization

`PosDiffBounds.lean` has no imports. The lattice Z^(2^k) is the type `V k`, `pd` is the positive part, and `Covers k S D` says the list D contains all of D_+(S), so D.length bounds |D_+(S)| from above.

| Theorem | Content |
|---|---|
| `lower_bound` | \|S\| <= \|D\|^2 |
| `dim_one_lower`, `dim_one_upper` | h_1(n) = n |
| `upper_bound` | m\|A\| = m^(2^(k+1)) and \|D_+(A)\| <= (3m)^(2^k) |
| `card_D` | the sharper bound (3^q - 2^q) m^q, as \|D\| + (2m)^q <= (3m)^q |
| `exponent_half` | for every p >= 1, arbitrarily large A with \|D_+(A)\|^(2p) <= \|A\|^(p+1) |
| `product_bound` | product rule, covering form |
| `hexagon` | S_7 and its six values |

The lower bound is stated for dimensions 2^k. Any Z^d embeds in such a lattice by adding zero coordinates, which preserves |D_+|; this padding remark is not itself formalized. Results 4, 5 and 6 are not formalized.

## 9. Open

- Uniqueness of S_7 as the 7-point minimizer up to symmetry.

- The factor between sqrt(2n-1) and sqrt(n) exp(4.1 sqrt(log n)).

- The limit of h_2(n)/n^(2/3), if it exists. The proofs give asymptotic bounds 4^(-2/3), about 0.397, and 2.381. Earlier random tests (20000 planar sets) found no violation of n^2 + an <= 2abP, where a, b count distinct coordinates and P is the largest number of values from one fixed y. That would improve 0.397 to about 0.794, but it is unproved.

- The true exponent for each fixed d >= 3; only 1/2 <= exponent <= e_d is known.

- h(n) for n >= 8.

## 10. Verification receipts

| Command | Exit | Result |
|---|---|---|
| `python3 -I -B verify_posdiff.py` | 0 | ALL CHECKS PASSED |
| `python3 -I -O -B verify_posdiff.py` | 0 | identical output |
| `python3 -I -B -W error verify_posdiff.py` | 0 | identical output |
| Lean 4.36.0 (commit 611c117bfaf7) on `PosDiffBounds.lean` | 0 | 0 errors, 0 warnings |
| Lean 4.37.1 (commit 6be762c4573d) on `PosDiffBounds.lean` | 0 | 0 errors, 0 warnings, identical output |

The verifier needs the `certs/` directory beside it and takes about 7 seconds. It uses `int` and `Fraction` only, has no `assert`, and raises `RuntimeError` on failure.

Verifier output:

```
extreme gap vectors by support: [1, 1, 3, 20, 266] max span: 16
h(2) >= 2: 2 extreme vectors, 0 contradiction leaves, 1 count leaves
h(3) >= 3: 12 extreme vectors, 1 contradiction leaves, 2 count leaves
h(4) >= 4: 122 extreme vectors, 13 contradiction leaves, 7 count leaves
h(5) >= 5: 3300 extreme vectors, 150 contradiction leaves, 56 count leaves
h(6) >= 6: 232802 extreme vectors, 2331 contradiction leaves, 614 count leaves
h(n) = n for n <= 6 and h(7) = 6
m=3, k=2 (d=4): |S| = 2187, |D_+| = 877, exponent < 9/10 < log 6/log 7
d = 8, m = 3^40: exponent <= 41/75
d = 64, m = 3^100: exponent <= 1616/3175
d = 1024, m = 3^1000: exponent <= 128128/255875
e_d for d = 1..8: 1, 2/3, 5/8, 4/7, 31/55, 26/47, 67/123, 8/15
band w=1: |S| = 7, |D_+| = 6
band w=2: |S| = 39, |D_+| = 23
band w=3: |S| = 121, |D_+| = 52
band w=4: |S| = 277, |D_+| = 93
band w=5: |S| = 531, |D_+| = 146
lower bounds tested on all 511 nonempty subsets of [0,2]^2
ALL CHECKS PASSED
```

Lean axiom audit (standard axioms only):

```
'PosDiff.lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosDiff.dim_one_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosDiff.dim_one_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosDiff.upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosDiff.exponent_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosDiff.product_bound' depends on axioms: [propext, Quot.sound]
'PosDiff.hexagon' depends on axioms: [propext]
```

SHA-256:

```
c3140190f2fe1839780b41ef0286b78611bb0a75f39bd220a4f03c49e9801b90  PosDiffBounds.lean
75f9879ba36cbba73417e939f4e4f86f0c0f2f884af366f78cd5b803a4c5eef1  verify_posdiff.py
5904858693af6506a70490fce08fd390ef99f747103582e46a034a67f0d46a8a  certs/tree2.txt
efb283d5520ab83638c2edf68f08a2a3809305b84f6c3cb2b8d7f886f91961ce  certs/tree3.txt
b74e031551cf2d3ff3581cfa4506d0e1bf3404845289b2e48d32b74516b6e925  certs/tree4.txt
4621b5ad3e9276de7be130092a8ae43f240839b18fdd724b9306571f148d4536  certs/tree5.txt
975c5b6822f703f87a9ace4928cb3efb9e8b9d98d2580aec7156b7037534a6c4  certs/tree6.txt
```
