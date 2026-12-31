# Search and obstructions

## A nonsymmetric family with opposite holes

Write T(f) for the circulant with entry f(j−i). Use the [published Kharaghani array, Lemma 2](https://www3.stat.sinica.edu.tw/ss_newpaper/SS-2024-0379_na.pdf#page=18), with the antidiagonal permutation R. The exact block pattern is in [the formalization](../lean/KharaghaniWeighing.lean#L615) and independently in [the verifier](../verify_wave2_weighing_exact.py). Number the words from one. The residual at block position (1,2) is −D, where

$$
D=\sum_{r=1}^4(A_{2r-1}A_{2r}^T-A_{2r}A_{2r-1}^T).
$$

The same expression occurs at (3,4), (5,6) and (7,8), and its transpose at the reverse positions. All remaining off-diagonal blocks vanish. Each diagonal block equals the sum of the eight Grams. This gives necessity and sufficiency of D=0 once the correlation test passes.

Choose the words in order $(U,S,V,S,C,D_0,E,F)$. Require S, C, D₀, E, F and U+V to be even. Then the first two summands combine to the skew part of the product of the symmetric commuting circulants T(U+V) and T(S). The last two vanish separately. In each saved generator U(1)=V(−1)=0 and U(−1)=V(1) is a sign. Elsewhere U and V are even separately. In particular both words are nonsymmetric. The overlap count of zeros used in the former even-word obstruction no longer determines the autocorrelation modulo four.

Let P(h) denote the sum of the eight periodic autocorrelations. For the specified family the search proceeds as follows.

1. Account for the two required holes. Choose missing centers with matching status in U and V, then remove the remaining positions in batches of four. Each batch removes a radius ±x in U and V, in both copies of S, or in two of the last four words. The support indicators of U and V are reflections of each other. Hence their autocorrelations agree modulo two. The other words are even and have even multiplicity at each nonzero radius, so the fixed point of i ↦ −h−i gives no odd contribution to P(h) for h ≠ 0.
2. Write a sign change as an increment of ±2. Products of two increments vanish modulo four. Thus the congruences for P(h)/2 modulo two are linear in the changed signs. [hinge.cpp](hinge.cpp) solves this system in the paired rows, preserving the two distinguished symbols. Its nullspace supplies legal flips. Flipping a radius in any of the remaining even words preserves P modulo four. A separate annealer changes the sign of a vector of positions and updates P incrementally. In a single position the change at nonzero h is the increment times the sum of its two neighbors at distance h.
3. [split.cpp](split.cpp) enumerates the signs of the final four words and of S modulo overall negation. It uses the identity $\sum_i r_i^2=w$ for row sums $r_i$ to fix a sum of two squares for the first stored pair. At each nonzero frequency the sum of the eight squared Fourier magnitudes is w. Numerical transforms with slack 0.01 only prune partial choices. The algorithm stores a bounded table of hashes of pair PAFs, varies U,V,S and looks up the opposite residual using a second pair with precisely the missing squared sums. Index collisions can lose a solution. Every hit is checked on all integer shifts. Equality of the PAF sum to wδ₀ is also an exact Fourier certificate by the finite convolution identity.
4. The independent verifier expands every selected array and checks its full row Gram. A sign, transform or hash mistake cannot certify a false witness.

The join log gives n, weight, feasible initializations, size of the streamed lists charged through the hit, and success flag for 203 joins. The final list counts in full. The walk log records order, weight, feasible initializations, proposals and minimum energy for the separate walk. Neither search log is included in this archive. The broader search ran before the final literature exclusions. Only the selected parameters are packaged. The exploratory split at (248,125) missed in 17 feasible initializations and 145,551,247 charged pairs. Table 6 already supplies it. It is absent from the replay selection.

## Four-block search

[four.cpp](four.cpp) enumerates the nonnegative sorted four-square profiles with admissible support parities. A restart fixes each row's support size and sum. Within-row swaps preserve both. Sequential cooling cycles score the sum of squared nonzero half-range PAF residuals. [four.csv](four.csv) reports the number of profiles, proposals evaluated and best score. The 110 cyclic trials by parameter include all Table 3 gaps at 164,172,188 and the six targets in the order-180 inventory. None reached zero. At 180 the [separate noncyclic search](../group/NOTES.md) succeeded. The [padding argument](../padding/NOTES.md) later supplied cyclic witnesses for 50 weights at the other three orders. The block orders 41,43,47 are prime and 45 is odd. Neither a dihedral group of even order nor the quaternion group of order eight has the required size here.

## OBSTRUCTION for common signed multipliers

For m = 41,43,47 no four circulants of order m attaining weight 4m−5 can have a common nonidentity multiplier even if the four signs and translations are chosen separately. At weight 4m−4 a common multiplier cannot have order divisible by any odd prime. These statements concern the given parametrization only.

A nonidentity affine map on a prime cycle can be centered at its unique fixed point by translating the word. This preserves every PAF. Pass to a prime-order subgroup. At odd prime order p the signs become positive. Outside zero, each orbit has p points. For d = 4 or 5 zeros there can be at most one long zero orbit. With none, d=4 and all four centers are zero. Every row sum is divisible by p, but p² fails to divide 4m−4 for the indicated odd prime divisors of m−1. With one orbit, a common decimation makes it the subgroup itself. The only possible extra hole in that same word is its center. The other words have at most one hole each. At any nonzero lag h the unsigned support overlap equals 4m−2d plus the aggregate overlap of holes, so that last number must be even. [obstruction.py](obstruction.py) finds an odd overlap for every possible long orbit and center choice.

For the involution at d=5 each word is even or odd under reflection. Modulo two, pairing opposite products shows that at every nonzero radius the number of missing pairs is even. Thus there is one missing center, and two rows miss the same opposite pair, normalized to ±1. Only the row with missing center can be odd. In each word the involution on product positions pairs terms with the same sign. Their sum modulo four depends only on the supports. The fixed product depends additionally on the reflection sign. Consequently representatives with every available positive-radius entry equal to +1 suffice. All 48 configurations fail modulo four. These checks are part of the offline replay.

## Discovery replay

Run from the workspace root. The scripts create temporary products inside .work. Different standard libraries can change shuffle order. The offline certificates require no search.

```sh
sh weighing/search.sh
sh weighing/four.sh
python3 -I -B weighing/package.py
```

The last command rebuilds the index and records. The separate group and pair searches are documented in their own directories.
