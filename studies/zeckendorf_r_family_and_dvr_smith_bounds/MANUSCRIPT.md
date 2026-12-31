# Exact carry-free Fibonacci maxima and truncated Smith content

The first theorem characterizes which sizes can occur simultaneously in labelled families of Fibonacci words whose sums require no carries. It also gives the largest sumset in a range of prefix windows. The second theorem gives the greatest change in truncated matrix content at a prescribed determinant valuation in any rank.

The two-family size region, corner deficit and prefix maximum are already established in [carry-free-zeckendorf-duality](https://github.com/Foundation-0/math0/blob/b1356b24424d1c9a3067aa07065c48a114ce1ded/studies/carry-free-zeckendorf-duality/FINDINGS.md). Part 1 generalizes that argument to three or more labelled families; Part 2 is a separate application of Smith normal form and valuation bookkeeping. Neither part asserts global priority.

## 1. Carry-free Fibonacci words

Use `F_0=0`, `F_1=1`, and `F_(j+2)=F_(j+1)+F_j`. A legal word uses each Fibonacci number from `F_2` onward at most once, and its support contains no consecutive indices. Zeckendorf's theorem gives each nonnegative integer a unique legal word, with the empty word for zero.

The classical references are Lekkerkerker (1952) and Zeckendorf (1972). [Historical references](https://encyclopediaofmath.org/wiki/Zeckendorf_representation)

A path `P_m` has `m` vertices. An independent set is a set of vertices containing no edge. There are `F_(m+2)` independent sets of `P_m`. The counts for zero and one vertex are 1 and 2, and excluding or including the final vertex gives the Fibonacci recurrence. Legal words on `F_2,...,F_(m+1)` correspond to these independent sets.

The legal words on these `m` positions are precisely the words for `[0,F_(m+2))`. This follows by induction. For `m=0,1` the sets of values are `{0}` and `{0,1}`. For `m>=2`, words with the last bit off fill `[0,F_(m+1))`. Words with it on have the preceding bit off, so they fill `F_(m+1)+[0,F_m)`. The two intervals join at `F_(m+1)` and end at `F_(m+2)`.

In particular, the `n+1` positions `F_2,...,F_(n+2)` would give `F_(n+3)` words if all were usable. In the full window `[0,F_(n+2))`, the last position is fixed to zero. The usable path has `n` vertices. We use the extra position in the block budget to account for a separator at the end of the path.

### Joint compatibility and the size region

For `r>=2`, take nonempty labelled families `S_1,...,S_r` in the full window. They are jointly carry-free if for every selection of one word from each family, the chosen supports are pairwise disjoint and their union contains no consecutive positions.

The sum then has the union as its legal word and belongs to the full window.

**Size region.** A positive integer tuple `(s_1,...,s_r)` occurs for jointly carry-free families if and only if there are integers `a_i>=0` with `sum a_i=n+1` and `s_i<=F_(a_i+1)` for every `i`.

This is an existence criterion for size tuples. Compatibility of a specified collection also depends on its supports.

For necessity, let `T_i` be the union of the supports touched by family `i`. Any sites from two different touched sets can occur together in a selection, since the other families are nonempty. Consequently the touched sets are disjoint and no two consecutive touched sites carry different labels.

Let `t_i` count the sites in `T_i` and `k_i` count its maximal consecutive runs. For `T_i` nonempty, compress its runs into a single path of length `t_i+k_i-1` vertices, keeping one unused vertex between successive runs. Each family word maps injectively to an independent set on this path.

Hence its size is at most `F_(t_i+k_i+1)`. Assign budget `a_i=t_i+k_i`. If `T_i` is empty, the family is `{0}` and budget zero gives the bound `F_1=1`.

Across all labels the touched runs are separated by at least one unused vertex. If there are `k>0` runs and `t` touched vertices, then `t+k-1<=n`. Thus the assigned budgets sum to at most `n+1`. The all-empty-support case has budget zero. Adding any unused budget to one family preserves its bound.

For sufficiency, partition the `n+1` consecutive positions into blocks of the prescribed sizes in label order, omitting blocks of size zero. In every positive block reserve its last vertex as a separator and use the other `a_i-1` vertices for words from family `i`. These words number `F_(a_i+1)`.

The final reserved vertex is the fixed zero at `F_(n+2)`. A zero block contributes the empty word. Choose any `s_i` words in each block.

### Maximum product and sumset

Assume `n+1>=2r` and every family has size at least two. Let `F_(n+1)<N<=F_(n+2)` and require each summand to be in `[0,N)`. Each sum determines its summands because its legal support splits uniquely along the disjoint touched sets. The product of the family sizes therefore equals the sumset cardinality for every feasible tuple.

Every allocation bounding such a tuple in the full window has `a_i>=2`. To maximize the product of block capacities, consider two sizes `a,b>2`. The Fibonacci addition identity gives

```
F_(a+b-1) = F_(a+1) F_(b-1) + F_a F_(b-2).
```

This identity follows by induction on `b-2` from the Fibonacci recurrence, starting at `b-2=0,1`. Substituting `F_(b+1)=2F_(b-1)+F_(b-2)` and `2F_a-F_(a+1)=F_(a-2)` gives

```
F_3 F_(a+b-1) - F_(a+1) F_(b+1) = F_(a-2) F_(b-2) > 0.
```

Replacing `(a,b)` by `(2,a+b-2)` therefore strictly improves the product and decreases the number of sizes above two. Iteration leaves `r-1` sizes equal to two and a remaining size `n+3-2r`, with all sizes two at equality `n+1=2r`. This proves the upper bound `2^(r-1) F_(n+4-2r)`. If `n+1<2r`, the same size region rules out a tuple with all sizes at least two.

To attain the bound, place the long block at the bottom and the `r-1` short blocks above it. Each short block contains zero and one singleton, with greatest singleton `F_(n+1)`. The long block has `n+2-2r` usable positions and hence its words are below `F_(n+4-2r)<=F_(n+1)`.

Every summand survives the smallest cutoff `N=F_(n+1)+1`. The separator construction keeps every sum legal in the full window.

If the cutoff is also imposed on sums, the claimed maximum can fail. For `n=3,r=2,N=4`, the only possible separated touched sites for two nontrivial families are the positions of 1 and 3. The two families are `{0,1}` and `{0,3}` up to order. Their sumset is `{0,1,3,4}`.

At `N=F_(n+1)` the top usable vertex drops out, leaving budget `n`. If feasible, the product bound is `2^(r-1)F_(n+3-2r)`, strictly smaller. If infeasible, there is no tuple with all sizes at least two. Smaller cutoffs can only remove choices.

Allowing singleton families also changes the bound. At the full cutoff let one family be the entire window and every other family be `{0}`. The product is then `F_(n+2)`, for example 8 instead of 6 at `n=4,r=2`.

## 2. Truncated content over a discrete valuation ring

Let `R` be a discrete valuation ring with uniformizer `pi`. Its valuation `v` gives the exponent of `pi` in a nonzero element, and `v(0)=+infinity`. A vector is primitive if at least one entry is a unit. Define its depth-`n` content by `c_n(w)=min(n, min_j v(w_j))`, for an integer depth `n>=0`.

Let `M` be a nonsingular `r` by `r` matrix over `R`. Smith normal form diagonalizes `M` by invertible row and column changes, with diagonal entries `pi^(e_i)` and `0<=e_1<=...<=e_r`. This is standard invariant-factor theory over principal ideal domains, originating with Smith (1861). Set `h_i=min(n,e_i)`. [Smith's paper](https://doi.org/10.1098/rstl.1861.0016)

**Loss at prescribed determinant valuation.** Take an independent frame `V=[v_1 ... v_r]` with primitive columns, and prescribe `delta=v(det V)`. Its loss is

```
L(V) = sum_j c_n(M v_j) - sum_i h_i.
```

For `r>=2` and every integer `delta>=0`, the exact maximum is

```
max L(V) = min(delta, r h_r - sum_i h_i).
```

The formula also holds at rank one for the sole admissible cost `delta=0`. In all ranks, an invertible frame over `R` has cost zero. A positive cost requires a frame that spans over the fraction field and has determinant divisible by the uniformizer. In the constructed integer witnesses its determinant has absolute value `p^delta`.

### Upper bound

Write `M=P D_e Q` with `P,Q` invertible over `R` and `D_e=diag(pi^(e_i))`. Invertible changes preserve vector content because they preserve the ideal generated by the coordinates. Replacing `V` by `QV` preserves primitivity and determinant valuation. We can therefore work with `D_e` in Smith coordinates.

For any integral vector, changing `D_e` to `D_h=diag(pi^(h_i))` preserves truncated content. In a row with `e_i<n` the exponent is unchanged. In a row with `e_i>=n` both versions give coordinate valuation at least `n`. A primitive input has a unit in some row `i`, so the untruncated content of its image under `D_h` is at most `h_i<=h_r<=n`. The ordinary content for this image therefore equals its truncated content.

Factoring the column contents out of `D_h V` leaves an integral nonsingular matrix. Its determinant has nonnegative valuation, so `sum_j c_n(D_e v_j)<=v(det(D_h V))=sum_i h_i+delta`. The per-column bound also gives a sum at most `r h_r`. Subtracting `sum_i h_i` gives the stated minimum as an upper bound.

### Attainment

In Smith coordinates let `u_i` be the coordinate vectors. For `i<r` take column `u_r+pi^(d_i) u_i` and take `u_r` as the final column, for integers `d_i>=0`. The unit in row `r` gives primitivity. Subtracting the last column from each earlier column gives a diagonal matrix and shows that the determinant valuation is `sum_(i<r) d_i`.

The content of column `i<r` after applying `D_h` is `min(h_r,h_i+d_i)` and the last column has content `h_r`. The resulting loss is `sum_(i<r) min(d_i,h_r-h_i)`. Fill the capacities `h_r-h_i` in order until the cost is spent or every capacity is filled. In the second case put any excess on the first column. This attains the bound in both regimes.

Transforming the columns back by `Q^(-1)` gives a witness for the original matrix. At rank one a primitive column is a unit and its content after applying `M` is `h_1`. In the integer model over the localization at `p`, the construction uses `pi=p`. For `h=(0,2)` and `delta=2`, the columns `(p^2,1)` and `(0,1)` both have image content two, giving loss two.

## 3. Exact finite verification

The **primary verifier** is the program that recomputes the finite claims using a dynamic program for block products, explicit unions of word supports, and constructed Smith-coordinate frames. The **independent oracle** is a separate program that greedily decodes integers, enumerates admissible labelings of touched sites, and tests integer sums for distinctness and legality.

For matrices the primary verifier factors each constructed frame by column subtraction and checks its column valuations. The oracle searches allocations by exact determinant cost, then uses fraction-free elimination to find the determinant of its witness and a column gcd to obtain content. It also tests the upper bound on whole small matrices outside the witness construction.

Above rank two, both engines sample arbitrary rank-three frames with small entries and check the bound on each. Both also enumerate a small exhaustive frame class and confirm the maximum is attained exactly at every determinant valuation up to the capacity. A nonprimitive contrast frame shows the primitivity hypothesis cannot be dropped.

The certificate lists the size-region counts and digests for `0<=n<=7` and `2<=r<=5`. The digest for each region covers the sorted list of its realized size vectors. The maxima rows record `n,r`, first and last admissible cutoffs, the common maximum, the maximum at the preceding cutoff, and the full-window maximum when singleton families are allowed.

Each maxima row ends with the extremal families listed from the lowest block to the highest. A zero maximum at the preceding cutoff records infeasibility.

The matrix rows give the prime, rank, total case count, counts within and above the loss capacity, and a digest of cases in profile, depth and cost order. Profiles `t=0,1,2,3` use `e_i=t+(i-1)(t+1)`, depths run from 0 to 6, and costs from 0 to 8 subject to rank-one admissibility. Each digested case stores the profile, depth, cost and attained loss.
