# Erdős 23, odd girth at least 11: a graph loses at most N²/121 edges to a bipartition

For a finite graph G on N vertices, let D₂(G) be the fewest edges whose removal leaves a bipartite graph. [Erdős problem 23](https://www.erdosproblems.com/23) asks whether every triangle-free graph has D₂(G) ≤ N²/25. Erdős conjectured more generally that odd girth at least 2k+1 gives D₂(G) ≤ N²/(2k+1)². This is Conjecture 14.12 in Füredi and Simonovits, [arXiv:1306.5167](https://arxiv.org/abs/1306.5167).

This study covers k = 5. The triangle-free case (k = 2) stays open.

**Result.** If G has N vertices and no odd cycle shorter than 11, then D₂(G) ≤ N²/121. The balanced blow-up of the 11-cycle on 11m vertices has D₂ = m² = N²/121, so the constant is sharp.

**Status.** The proof is a short lemma plus a finite exact check of `ERDOS23_K5_CERT.json`. It is computer-assisted. It is not formalised in Lean. A separate review session (an AI reviewer, no human referee yet) found no gap and reproduced the check with its own code. Priority is provisional, see "Prior work".

## Proof outline

Write f(w, χ) for the sum of w_u w_v over edges uv that lie on one side of the cut χ, where w is a probability weighting of the vertices. Let F(w) be the minimum of f(w, χ) over cuts. Suppose D₂(G) > N²/121. Uniform weights give F > 1/121. Take w maximising F, drop the vertices of weight 0, and write F for the maximum. Then 1/121 < F < 1/4, because a uniformly random cut gives F ≤ (1/2) Σ w_u w_v < 1/4.

1. **Colours.** For vertices u, v (possibly equal), let c(u, v) be the length of a shortest walk of positive length from u to v if that length is at most 4, and 0 otherwise. This is a definition, so every graph has this colouring. For three points, odd girth at least 11 forbids exactly 14 colour triples, which the verifier rebuilds itself.
2. **Random minimum cut.** At the maximiser, Gordan's theorem gives a probability measure μ on minimum cuts under which every vertex v has expected same-side neighbour weight 2F. Draw a cut from μ and four points independently from w.
3. **Rows.** Four kinds of inequality hold in expectation: cut rows (≥ 0), minimum-cut rows (= 0), stationarity rows (= 0) and positive semidefinite square rows (≥ 0).
4. **Contradiction.** The certified combination φ_F is affine in F. The verifier proves φ_{1/121}(h) ≤ 0 and φ_{1/4}(h) < 0 for all 1359 four-point patterns h. So φ_F(h) < 0 for every F in (1/121, 1/4], which contradicts the rows having non-negative expectation. No divisibility condition on N is needed.

The proof uses five colours (0 to 4) on four sample points, with minimum-cut labels on the vertices. Four colours at four points do not suffice in floating-point experiments (a positive margin at 101, a negative one at 102), though that is not an exact obstruction.

## Certificate

* 1359 pattern orbits; 260 cut rows, 8 minimum-cut rows, 42 stationarity rows.
* 11 square blocks Q = R P Rᵀ / den with integer R and positive definite P, with (size, rank) (38,31) (18,15) (26,11) (32,27) (36,27) (38,30) (18,8) (26,22) (32,22) (36,30) (15,11). There are 234 positive pivots.
* All entries are integers over one 172-bit denominator.
* Exactly 190 orbits have slack 0. They are the patterns of C₁₁ blow-ups with a minimum cut, including cuts that split a class. Every other orbit has average slack of at least about 5.2e-5.

## Sharpness

D₂(C₁₁) = 1 by exhausting all cuts. Choosing one random representative per class turns a cut of C₁₁[m] into a cut of C₁₁ whose expected cost is 1/m² times as large, so D₂(C₁₁[m]) ≥ m². Lifting a cut of C₁₁ gives equality, so D₂ = m² = N²/121.

## Checks

Run from this directory:

```
python3 -I -B verify_erdos23_k5.py
python3 -I -B independent_verify_k5.py
```

* `verify_erdos23_k5.py` uses `int` and `Fraction` only, with no `assert`. It rebuilds the rules, patterns, flags and all flag products itself. It also checks D₂(C₁₁) = 1 and rejects 10 corrupted certificates. It prints `VERIFIED: odd girth >= 11 implies D_2(G) <= N^2 * 1/121`.
* `independent_verify_k5.py` was written by the review session and shares no code with the first verifier. It prints `PASS`.
* Both give identical output under `python3 -I -B`, `-I -O -B` and `-I -B -W error`, and leave no `__pycache__`.

| Item | SHA-256 |
|---|---|
| `ERDOS23_K5_CERT.json` | `9486070a64a341defddc8e3dd96d457e83449d86e7f29a1ad37bd7678309179a` |
| stdout of `verify_erdos23_k5.py` | `61004cb26a51de4b46d7c08fcf03734a21eb557e3bec34618ab4eaa1c52cf142` |
| stdout of `independent_verify_k5.py` | `58e530a623e7127d266d0ee87dd3549a5e2d1dcbdaed459f717772b9681cfdc0` |

An earlier version of the corrupted-certificate tests accepted two one-unit nudges to entries of P (relative size about 1e-52). For one of them I confirmed that the flag involved never occurs in C₁₁, so only orbits with slack are touched and the result is still a valid certificate. I attribute the other to the same cause without a separate check. Both tests were replaced by invalid corruptions.

## Where this sits

| k | odd girth | bound | sample points | colours | cut labels | orbits |
|---|---|---|---|---|---|---|
| 3 | ≥ 7 | 1/49 | 5 | 3 | no | 127 |
| 4 | ≥ 9 | 1/81 | 5 | 4 | no | 777 |
| 5 | ≥ 11 | 1/121 | 4 | 5 | yes | 1359 |

The new ingredients are the minimum-cut labels and the stationarity rows. With them four points do what five points did for k = 3 and k = 4.

## Prior work and limits

* The k = 5 case is listed as open in the sources I checked. My prior-art search covered k = 3, k = 4 and the general conjecture. For k = 5 it was one web search, which found no proof. A dedicated k = 5 search is still needed, so the novelty claim is provisional and this is a report of what I found, not a claim of priority.
* Equality cases and stability for k = 5 are not proved.
* Nothing here is formalised in Lean.
* Erdős problem 23 itself (k = 2) is not addressed.

## Files

* `ERDOS23_K5_CERT.json`: exact rational certificate.
* `verify_erdos23_k5.py`: exact verifier.
* `independent_verify_k5.py`: second verifier with no shared code.
