# Weighted rank-3 spectral Turan: exact counterexamples and a copositivity mechanism

Setting: `A >= 0` symmetric, zero diagonal, supported on a graph `G` with clique number `omega`. The question is whether the sum of the squares of the `l` largest positive eigenvalues is at most `(1 - 1/omega) |A|^2` (Frobenius norm).

Labels: **EXACT** = checked in integers by `verify_weighted_spectral_exact.py` (some also in Lean). **PROVED** = short argument given here. **FLOAT** = multi-start numerical search, evidence only (the search logs are not part of this study). **OPEN** = not settled.

## 1. Results

| Question | Answer | Label |
|---|---|---|
| Violation at `omega = 3` | Minimal known witness: `n = 9`, ratio `21153253411616/31727930590809 = 0.666708` | EXACT |
| Compact 9-vertex witness | `194766224/292146085 = 0.666674` | EXACT, Lean |
| Smaller orders | `n <= 5` impossible (PROVED). `n = 6, 7, 8`: every maximal K4-free graph with chromatic number above 3 stays at `2/3` | FLOAT for 6 to 8 |
| So `n_min` | At most 9 is EXACT; equal to 9 rests on the FLOAT sweep | mixed |
| Best ratio found | `n = 10`: `6760457467824/10084301791405 = 0.670394`. An earlier 11-vertex witness had Gram ratio `466042/696303 = 0.669309` and spectral ratio `0.67002612386941626517...` (Section 5) | EXACT value |
| Compact 10-vertex witness | `30027/44911 = 0.668589`, coordinates at most 8 | EXACT, Lean |
| `omega = 4` | Violated: `n = 13`, `3596541599306/4782870540603 = 0.751963`; `n = 14`, `28133/37472 = 0.750774` and `40844622793753/54211560753646 = 0.753430` | EXACT, Lean for `28133/37472` |
| `omega = 5` | Violated: `n = 16`, `37689169582086/47050731899815 = 0.801033` | EXACT |
| `omega = 6` | Violated: `n = 22`, `160532286465298/192299638823703 = 0.834803` | EXACT |
| All `omega >= 3` | No family or proof found | OPEN |
| Unweighted or vertex-weighted, `omega = 3` | No violation found | FLOAT, plus a bounded EXACT check |

Every witness for `omega = 4, 5, 6` uses vectors in `Z^3`. So three eigenvalues already break the bound there, which is stronger than breaking it with `omega` eigenvalues.

The FLOAT optimum for `omega = 3` is the same number, `0.6703943762`, for annealing at `n = 10, 11, 12, 13, 14` and for the sweep of all 491 maximal graphs at `n = 11`. It looks like a plateau, not a proven supremum. For `omega = 4` the sweeps of maximal graphs at `n = 8, 9, 10` and annealing at `n = 11, 12` found nothing above `3/4`.

## 2. Three lemmas that carry the peel

**Certificate lemma (PROVED).** Let `S` be PSD of rank at most `l`. By von Neumann's trace inequality and Cauchy-Schwarz, `<A,S>^2 <= (sum of top l positive eigenvalue squares of A) |S|^2`. Take `S_ij = <x_i,x_j>` and `A_ij = max(S_ij, 0)` on edges. Then the spectral ratio is at least `N/D`, with `N = sum over edges of A_ij^2` and `D = sum S_ij^2`. Conversely, the best ratio over all `A` equals the best `N/D`. Adding edges never lowers `N`, so for edge weights only maximal graphs matter.

**Pinching lemma (PROVED).** If `G` is `c`-colourable, let `P(S)` be the block diagonal part of `S` along the colour classes. For PSD `S`, `S <= c P(S)`, so `|S|^2 <= c <S,P(S)> = c |P(S)|^2`. Hence `N/D <= 1 - 1/c`. A violation needs chromatic number above `omega`. Every K4-free graph on at most 5 vertices is 3-colourable, which settles `n <= 5`.

**Complete positivity lemma (PROVED).** Suppose `S = sum_a u_a u_a^T` with all `u_a >= 0`. Then `S o S = sum_{a,b} (u_a o u_b)(u_a o u_b)^T` is a sum of squares of nonnegative vectors. Motzkin-Straus applied to each term gives `N/D <= 1 - 1/omega`, in any rank and for any `omega`.

## 3. Why rank 2 holds and rank 3 breaks

**Step 1. Why does the third eigenvalue matter?** Because the certificate vectors move from the plane to space.

**Step 2. What does the plane have that space lacks?** If planar vectors are pairwise non-obtuse, they fit in a quarter plane. Rotate it onto the positive quadrant and the coordinates become nonnegative. So a rank-2 PSD matrix with nonnegative entries is always completely positive, and the lemma closes the case. In space, pairwise non-obtuse vectors need not fit in any rotated orthant. Points around a circular cone are the standard example.

**Step 3. Is that really the mechanism, or do the violations only use obtuse pairs?** This was tested with a penalty on negative inner products. A 9-vertex violation survives with every Gram entry positive (least entry 54):

`7036373351803/10554494680733 = 0.6666708 > 2/3` (EXACT)

By the lemma this rank-3 Gram matrix is entrywise nonnegative and PSD but not completely positive. Any non-obtuse violation must lie in the gap between those two cones. The gap is empty in rank 2, and this witness shows it contains violations in rank 3. Obtuse pairs raise the 9-vertex best only from `0.6666724` to `0.6667079` (FLOAT).

**Step 4. Does this prove all of rank 2?** No. It proves the non-obtuse planar case. With obtuse pairs, one natural extension (choose a single orthogonal frame and pinch along its quadrants) fails: some planar configurations have defect about `-0.0207` in every sampled frame (FLOAT). An announced proof of the full rank-2 statement was not used or checked here.

## 4. Edge weights versus vertex weights

**Step 1. Why can edge weights win?** The optimal `A` is the positive part of `S` on edges, so it has a free value on every edge. Vertex weights give only `n` parameters: `A_ij = s_i s_j` on edges.

**Step 2. Is there a proved obstruction?** Only a partial one. Pinching covers chromatic number at most 3. Motzkin-Straus alone controls `lambda_1`, not three eigenvalues. No Cauchy-Schwarz argument was found that separates the two classes.

**Step 3. What does the search say at `omega = 3`?**

- FLOAT: all K4-free graphs on 6 to 9 vertices that are twin-free with chromatic number above 3 (1, 15, 324 and 11919 graphs), with optimised vertex weights. None exceeds `2/3`. The 9-vertex layer had only 2 starts per graph.
- FLOAT: 21 and 123 such graphs among the maximal ones at `n = 10` and `n = 11`, 736 circulants with 10 to 21 vertices, and 22 named graphs (cones and Mycielskians of cycles, Clebsch, Shrikhande, Chvatal, Schlafli type, Petersen cone and others). None exceeds `2/3`.
- EXACT: all 426 K4-free graphs with chromatic number above 3 on at most 8 vertices in `data/`, 28 maximal ones on 9 vertices, 103 on 10 vertices, and 2496 blow-ups with class sizes 1 or 3 of the maximal ones on at most 8 vertices, are strictly below `2/3`. The verifier checks every listed graph; it does not check that the tables are complete.
- Control: the same code finds the 7-cycle at `omega = 2` with three eigenvalues (`0.50785 > 1/2`), so it can detect a violation. The exact verifier also confirms this control.

In these runs the optimal weights usually collapse onto a triangle or another 3-colourable part, where the value is `2/3`. That is an observed pattern, not a theorem.

**Verdict.** No unweighted or vertex-weighted counterexample was found, and no proof that none exists. This question is **OPEN**.

## 5. Copositivity, and an independent 40-digit check of the 11-vertex witness

**Copositivity.** Fix directions `x_i` and let `p_i >= 0` be squared lengths. Then `(1 - 1/omega) D - N = p^T M p` with `M = (1 - 1/omega) K - A_G o K+`, `K_ij = <x_i,x_j>^2`, and `K+_ij` the same with negative inner products set to zero. The inequality holds for these directions exactly when `M` is copositive.

- One integer vector `p >= 0` with `p^T M p < 0` is a complete exact certificate of a violation.
- A permutation fixing `M` maps witnesses to witnesses, so orbit quotients can shrink the search.
- A PSD test answers a different question. For three equal directions and one edge (`omega = 2`), `2M = [[1,-1,1],[-1,1,1],[1,1,1]]`. On `p >= 0` the form is `(p1-p2)^2 + p3^2 + 2 p3 (p1+p2) >= 0`, so `M` is copositive. But `(1,1,-1)` gives `-3`. A PSD test reports a failure that is not a violation, and its negative eigenvector gives no graph witness.

A copositivity search over `p` with directions held fixed found witnesses at `omega = 3` (10 vertices, `392228/587971 > 2/3`) and `omega = 4` (14 vertices, `28133/37472 > 3/4`), and exhaustively found none at `omega = 2` for the 5-cycle with six planar fans (maximum exactly `1/2`). Those search runs are not reproduced in this study; the witnesses themselves are in the verifier.

**Independent 11-vertex check (EXACT).** `verify_sturm_11vertex_independent.py` shares no code with the main verifier and has no file inputs. It takes 11 integer vectors in `Z^3` and a 35-edge host graph, and checks:

- the 330 four-subsets contain no `K4`, so the clique number is 3 (host and support);
- 28 of the 35 edges have positive Gram entry; the matrix `A` is the positive part of the Gram matrix on the host edges;
- `<A,S> = |A|^2` with `|A|^2 = 466042` and `|S|^2 = 696303`, so the Gram ratio is `466042/696303 = 2/3 + 1840/696303`;
- the characteristic polynomial of `A` by Faddeev-LeVerrier with an exact Cayley-Hamilton check, then a Sturm sequence on it with all roots real and distinct;
- the three largest eigenvalues, isolated by bisection at scale `10^42`, give the spectral ratio `R = (a1^2 + a2^2 + a3^2)/466042` with
`6700261238694162651655908747486736620665 < 10^40 R < 6700261238694162651655908747486736620666`,
so `R = 0.6700261238694162651655908747486736620665...`, strictly above `2/3`;
- three tampers are rejected: an added edge that creates a `K4`, an edited vector, and an edited symmetric matrix entry.

The same script also replays small-graph checks of the odd-girth stationarity and ball inequalities (all labelled graphs on at most 5 vertices and several named graphs). Those are not used elsewhere in this study.

## 6. Claimed barriers revisited

|Claimed barrier|Obstacle|Change of representation|Dual or quotient|Certificate|Status|
|---|---|---|---|---|---|
|"Rank 3 breaks at `n = 11`"|A sweep reaches only 9 vertices|Gram vectors replace eigenvalues|Dual certificate `S`|Integer witness at 9; lower bound proved only to 5|Moved to 9; 6 to 8 rest on FLOAT|
|"`0.669309` is the ratio"|Capacity limit of the search|Same|Same|None for the supremum|Improved to `0.670394`; supremum OPEN|
|"Failure is special to `omega = 3`"|Too few vertices were tried|Rank-3 vectors suffice|Same|Witnesses at `omega = 4, 5, 6`|False; all `omega` OPEN|
|"Rank 2 is special"|Not a bug|Rotation into the quadrant|Completely positive versus nonnegative PSD cone|Lemma, plus the non-obtuse 9-vertex witness|Proved for non-obtuse vectors only|
|"Vertex weights are safe"|Search could still be too small|Class sizes as squared weights|Pinching for 3-colourable graphs|None|OPEN|
|"PSD relaxation is enough"|Not a bug|Restrict to `p >= 0`|Copositive cone versus PSD cone|The 3 by 3 example|Settled: PSD is the wrong test|

**Scope and novelty.** The exact witnesses are for the *weighted* statement (nonnegative edge weights `A` supported on a `K_{omega+1}`-free graph). They say nothing about the unweighted statement. A violation already at three positive eigenvalues with clique number three is tagged provisional N2: the variational method has direct rank-two precedent, and two large-rank preprints were checked only through index records.

## 7. Lean certificate

`WeightedSpectralTuranCounterexample.lean` has no imports. For the compact witnesses at `n = 9`, `10` (`omega = 3`) and `n = 14` (`omega = 4`) it checks graph symmetry, clique-freeness, `<A,S> = |A|^2`, the strict integer inequality, and the exact ratio. The step from that inequality to eigenvalues is the certificate lemma above. It is pen and paper, **not** formalised.

## 8. Reproduce

```
python3 -I -B verify_weighted_spectral_exact.py
python3 -I -B verify_sturm_11vertex_independent.py
lean WeightedSpectralTuranCounterexample.lean
```

The first verifier reads the graph tables in `data/`. These are the maximal graphs on 9 and 10 vertices and all graphs on 4 to 8 vertices, kept small on purpose; the full 10-vertex table (about 128 MB) is not included, and none of the exact checks need it. FLOAT claims are not reproduced here.
