# Why-Peel, Round 2: positive-part difference sets on small point sets

For a finite set S in Z^d let D_+(S) = { (x - y)_+ : x, y in S }, with the positive part taken in each coordinate (so 0 is always a value). h_d(n) is the least |D_+(S)| over n-point sets in Z^d, and h(n) is the least over all d. Both are nondecreasing in n, since a subset of S has a subset of the values.

## 1. Results

### 1.1 Exact table

| n | h(n) | n - h(n) | Witness | Lower bound from |
|---|---|---|---|---|
| 1 to 6 | n | 0 | chain {0, ..., n-1} | classification with at most 7 values |
| 7 | 6 | 1 | 10 20 01 11 21 02 12 | same |
| **8** | **7** | 1 | 30 11 20 21 12 31 02 01 | no 8-point pattern has 6 values or fewer |
| **9** | **8** | 1 | 30 20 31 11 21 22 13 12 03 | no 9-point pattern has 7 values or fewer |
| **10** | **8** | **2** | 22 02 13 31 12 21 03 30 20 11 | h(10) >= h(9) = 8 |

Each two-digit word is a point of Z^2. The rows n = 8, 9, 10 are new in this round. Evidence: exact, by `verify_posdiff_why_peel.py`, which gets both bounds for every row and does not use the older decision trees.

**So h(n) = n - 1 holds for n = 7, 8, 9 and fails at n = 10, where h(10) = 8 < 9.**

### 1.2 One more value, on weaker evidence

| Claim | Evidence |
|---|---|
| h(11) <= 9 | exact: witness 23 30 32 34 24 42 31 22 40 33 41, checked by the script |
| h(11) >= 9 | exhaustive, but from one compiled run (8 values allowed, 20703271 label vectors) in the earlier session: one 10-point pattern, no 11-point pattern. **Not reproduced by the script** |
| 10-point minimizer pattern is unique | same compiled run. Its recorded pattern was matched separately to the witness above |
| h(12) <= 10, h(13) <= 10 | exact: Theorem 1 with L = 4, and monotonicity |

Until the 8-value run is repeated independently, h(11) = 9 is a computed result awaiting confirmation. The compiled run agreed with the Python classification on every count for 6 and 7 values.

### 1.3 Theorem 1 (three-layer band)

For L >= 2 let T_L = { (a, b) in [0, L]^2 : L - 1 <= a + b <= L + 1 }. Then |T_L| = 3L + 1 and |D_+(T_L)| = 2L + 2. Hence h(3L + 1) <= 2L + 2.

Proof. The three antidiagonals have L, L + 1 and L points. If x - y is nonzero with no negative coordinate, its coordinate sum is 1 or 2, so it is one of (1,0), (0,1), (2,0), (1,1), (0,2), and all five occur for L >= 2. If x and y are incomparable, (x - y)_+ is (t,0) or (0,t) with 1 <= t <= L. The values with t = 1, 2 are already listed.

Those with 3 <= t <= L occur as the positive part of (t, L - t) - (0, L), and symmetrically. The total is 1 + 5 + 2(L - 2) = 2L + 2.

T_2 is the 7-point witness and T_3 is the 10-point witness. The gap (3L + 1) - (2L + 2) = L - 1 grows without bound. This family alone gives only ratio 2/3. Wider bands and higher dimension do much better (section 5).

### 1.4 Theorem 2 (dimension)

h_1(n) = n for all n, and h_d(n) = h(n) for all d >= 2 and n <= 10.

Proof. In Z, subtracting all points from the largest gives n distinct values. For d >= 2, every row of the table has a witness in Z^2 (or a chain), which embeds in Z^d by adding zero coordinates, and the lower bounds hold in every dimension.

So the least dimension with h_d(n) < n is d = 2 for n = 7, 8, 9, 10. Extra dimensions do not help in this range.

### 1.5 Minimizers

Two sets have the same pattern if a bijection of points and a bijection of nonzero values carry the matrix of (x - y)_+ to each other. For n = 7 there is exactly one minimizing pattern, and for n = 8 exactly three (exact, by the script). This settles the pattern form of the earlier uniqueness question for the 7-point hexagon.

## 2. Why the lower bounds cover every dimension

Suppose S has at most M values. Name the nonzero ones 1, ..., m with m = M - 1, and record the matrix c(i, j) = name of (x_i - x_j)_+.

1. **One coordinate is one vector.** Each coordinate of Z^d assigns a nonnegative integer to each name, giving v in Z^m. Its length does not depend on d.

2. **The constraints are linear.** In one coordinate, one of (x_i - x_j)_+ and (x_j - x_i)_+ is 0. For three points, the largest absolute difference is the sum of the other two. So for a fixed choice of signs, the vectors that fit c form a cone given by v >= 0, v_a = 0 and v_c = v_a + v_b.

3. **Extreme rays suffice.** If two names agree on every extreme ray, they agree on the cone. So c occurs in some dimension exactly when the finite list of rays that fit c separates all names, including 0.

4. **Growth is complete.** Removing a point leaves a smaller pattern with no more values. Extending every pattern by one point in every way therefore finds all patterns.

| Values allowed | Vectors | Patterns for n = 2, 3, ... |
|---|---|---|
| 6 | 7951 | 2, 17, 81, 106, 43, 1, **0** (n = 8) |
| 7 | 318905 | 2, 18, 179, 424, 351, 111, 3, **0** (n = 9) |

The zeros are the lower bounds h(8) >= 7 and h(9) >= 8.

## 3. Recursive "Why?" peel

### 3.1 Stage A to B: the bare operator

Removing the number theory (gcd, prime exponents) leaves one map, (x, y) -> (x - y)_+, on a translation-invariant product order. For the values,

|D_+(S)| = 1 + c + g,

where c counts nonzero differences with no negative coordinate, and g counts the nonzero values that come only from incomparable pairs. A chain has c = n - 1 and g = 0. All savings come from keeping c small while incomparable pairs reuse values already paid for.

What preserves |D_+|: translation, permuting coordinates, positive scaling of a coordinate, and negating the whole set. General monotone recoding of a coordinate does **not**, because it changes which differences coincide.

### 3.2 Future-back inversion

Suppose h is known for all n. Which defaults would look wrong in hindsight?

- **"Small deficit is a stable law."** The run 1, 1, 1 at n = 7, 8, 9 suggests h(n) = n - 1. It is a gap between two complete bands, T_2 and T_3.
- **"The hexagon is sporadic."** It is the first member of the family T_L.
- **"More dimensions help at once."** They do not for n <= 10. Dimension matters for the asymptotic exponent.

### 3.3 The layers

**L0. Why is h(10) = 8 and not 9?** The upper bound is T_3 and the lower bound is h(9) = 8. Adding a tenth point costs nothing.

**L1. Why does the tenth point cost nothing?** The listed 9-point witness is T_3 without the corner (0,2). That corner creates no new value.

| Witness | c | g | Total 1 + c + g |
|---|---|---|---|
| n = 7 (T_2) | 5 | 0 | 6 |
| n = 8 | 5 | 1 | 7 |
| n = 9 (T_3 minus a corner) | 5 | 2 | 8 |
| n = 10 (T_3) | 5 | 2 | 8 |

**L2. Why does c stay at 5?** In a three-layer band, comparable points differ by at most 2 in coordinate sum. Only five nonzero vectors qualify, however long the band is.

**L3. Why does lengthening cost two values and buy three points?** Going from L to L + 1 adds one point on each of the three layers. The only new values are the axis vectors (L+1, 0) and (0, L+1). In the plane, the positive part of an incomparable difference keeps one coordinate and forgets the other, so many differences share a value.

**L4. Why does this need a second coordinate?** In Z any two points are comparable, so nothing is forgotten and h_1(n) = n. The threshold is d = 2, the first dimension with incomparable pairs.

**L5. Why does it not start before n = 7, and why can 8 and 9 points not do better?** Here the peel reaches a finite certificate. With at most 7 names, the cones of section 2 leave no 8-point pattern on 6 values and no 9-point pattern on 7 values. The unique 7-point pattern on 6 values has no one-point extension on 6 values. **No shorter conceptual reason is known, and none is claimed.**

**L6. Why is reuse limited at all?** The vector x - y is recovered from the pair (x - y)_+, (y - x)_+. So 2n - 1 <= |S - S| <= |D_+(S)|^2 in every dimension. This is the irreducible obstruction, but at n = 10 it gives only h >= 5, so it does not explain the small values.

### 3.4 Which obstruction is it?

- **Sign patterns: yes, in a precise sense.** Each coordinate chooses a sign for each pair, and the obstruction is that no collection of sign choices has enough extreme rays to separate the names. This is linear programming over sign patterns.

- **Helly or Radon: no.** Neither theorem is used, and no bound found here depends on dimension in the way those theorems do. Attributing the drop to them would be a relabeling.

## 4. False-bedrock sieve

| Test | Finding | Verdict |
|---|---|---|
| T1: prototype friction or relabeling | The verifier inherited from the earlier session had no entry point: it exited 0 while checking nothing. The driver was added before any parity run. Separately, "h(n) = n - 1" was a pattern read off three values | friction found and removed |
| T2: change of representation or dimension | Prime exponents turn D_+(S) into quotients a/gcd(a, b) with the same count. The lower bounds are dimension-free and the witnesses are planar | passes |
| T3: dual side, extremality assumed? | Minimizing patterns were enumerated: one at n = 7, three at n = 8. Uniqueness at n = 10 rests on the compiled run only | passes for n <= 8, provisional at n = 10 |
| T4: true bedrock | Upper side: Theorem 1, with a complete proof. Lower side: finite exact classification | certified for n <= 10; a conceptual lower-bound proof is open |

**Irreducible:** the reconstruction bound of L6, and the need for incomparable pairs (L4). **Certified but not explained:** the exact onset at n = 7 and the values at n = 8, 9 (L5). **Friction only:** memory and time limits at 8 or more values.

## 5. Unlocks

**U-1. Asymptotic scaling.** Known bounds are ceil(sqrt(2n - 1)) <= h(n) <= sqrt(n) exp(4.1 sqrt(log n)), and h_2(n) has order n^(2/3). Theorem 1 is the thin-band end of the planar construction, and widening the band moves the growth from (2/3) n to n^(2/3). Open: is h(n)/sqrt(n) unbounded? What is the first n with h(n) < h_2(n)? By Theorem 2 it is at least 11.

**U-2. Next strike, n = 11 and 12.**
- n = 11: repeat the 8-value classification with independent code. A single 11-point pattern on 8 values would refute h(11) = 9.
- n = 12: given h(11) = 9, both h(12) and h(13) are 9 or 10. Classifying with 9 values decides them. If no 12-point pattern appears, h(12) = h(13) = 10.

- Obstacle: the vector list grew from 7951 to 318905 to 20703271, so the next is likely near 10^9 (an extrapolation, not a count). Rays should be generated per pattern rather than listed in advance.

**U-3. Lean follow-up to math0#307.** None of the following is formalized yet.
1. State `band_upper`: for L >= 2, T_L has no repeated points, length 3L + 1, and is covered by an explicit list of 2L + 2 values. The existing `Covers` and `pd` at k = 1 fit, and the proof is linear integer arithmetic.
2. Check the witnesses for n = 8, 9, 11 by `decide`, in the style of `hexagon`.

3. Prove the one-coordinate lemma: a pattern gives a vector v satisfying the relations of section 2.
4. For the lower bounds, avoid formalizing extreme rays. Export a decision tree in which each contradictory leaf carries, for each sign choice, an integer combination of the relations proving that two names agree. The kernel then checks only linear identities.

5. Conclude h(8) >= 7 first, then h(9) >= 8. Tree size is the main risk and has not been measured.

**U-4. Structure.** Is T_L optimal, that is, h(3L + 1) = 2L + 2, for small L? True for L = 2, 3. It fails for large L because h_2(n) has order n^(2/3). Finding the first failing L is a finite question for each L.

**U-5. Cross-pillar audit.** A link counts only if the objects and the count both transfer.

| Candidate | Class | Reason |
|---|---|---|
| Quotients a/gcd(a, b) of positive integers | exact isomorphism | Prime exponents give (x - y)_+ exactly. So any 10 distinct positive integers have at least 8 distinct quotients a/gcd(a, b), attained by 2^a 3^b over T_3 |
| Tropical (min-plus) geometry | analogue with obstruction | (x - y)_+ = max(x, y) - y is a tropical expression, but no tropical rank or convexity statement was found that yields a value count |
| Residual codebooks for compression | analogue with obstruction | The positive part alone does not recover x from y; both parts are needed. No compression claim follows |
| Laplacian eigenvalue sums, odd-girth extremal graphs | rejected | Only the word "extremal" is shared. No map between the objects is known |

## 6. Novelty and evidence tags

Scale: N0 known, N1 independent rediscovery or minor variant, N2 candidate with no match found so far.

| Item | Tag | Evidence |
|---|---|---|
| h(8) = 7, h(9) = 8, h(10) = 8 | N2 candidate | exact |
| Pattern counts of minimizers at n = 7, 8 | N2 candidate | exact |
| h(11) = 9 | N2 candidate | upper bound exact; lower bound from one exhaustive compiled run |
| Theorem 1 | N1 | proved; an elementary thin case of known planar bands |
| Exponent 1/2 | N1 | proved earlier; prior source arXiv:2607.09474, Theorem A.1 |
| h_2(n) of order n^(2/3) | N0 | classical; see also Zenodo 23481037 |

**No literature search was made for the new values in this round.** The N2 tags rest on the earlier audit, which covered n <= 7 and could not read the classical papers. The sampled searches that suggested witnesses are not evidence for any lower bound.

## 7. Verification receipt

| Command | Exit | Time | Standard output SHA-256 |
|---|---|---|---|
| `python3 -I -B verify_posdiff_why_peel.py` | 0 | 8.522 s | 311ad3abe6a1987c361e1f2bb4b8ee9e7350f060c32dbf4ac63c8cc658eb58a4 |
| `python3 -I -O -B verify_posdiff_why_peel.py` | 0 | 8.337 s | identical |
| `python3 -I -B -W error verify_posdiff_why_peel.py` | 0 | 8.579 s | identical |

Python 3.14.8, with the three modes run at the same time. Standard error was empty. A syntax-tree scan found no `assert`, no float literal and no true division. Failed checks raise `RuntimeError`.

```
c6437f06fe237e164f8cf6542b3c2f47b1a462b05639183daf6c23092dd06a39  verify_posdiff_why_peel.py
```

