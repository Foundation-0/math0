# Proofs and certificate conventions

Rows are listed from top to bottom. Columns run from left to right. Parts beyond the end of a partition are zero. All labels and permutation values begin at one. The exhaustive results have the bounds stated in the [coverage table](README.md#coverage).

## Hook lengths and dimensions

For a cell in row $i$ and column $j$, with indices starting at one, the hook length is

$$h(i,j) = (\lambda_i-j) + (\lambda'_j-i) + 1.$$

[The dimension checks](hooks.py) use three separate computations on the same input shape.

1. Count each leg by scanning lower rows. Multiply all hook lengths and require zero remainder on division of $n!$ by the product. Reconstruct the matrix from the conjugate and repeat the dimension calculation on the transpose.
2. Place labels in increasing order in a blank grid. The next label may occupy the first vacancy in any row whose cell above is already filled or absent. These choices are necessary and sufficient for strict rows and columns. Each finished tableau determines its unique sequence of choices. Check the shape, alphabet, inequalities and uniqueness of every output.
3. Compute the Young lattice recurrence with the empty shape assigned one. The largest label must occupy a removable corner. Deleting that cell partitions all tableaux into disjoint classes indexed by lower covers. Each smaller tableau extends uniquely at the chosen corner.

Partition generation fixes the first part and recursively bounds the remaining parts by it. A separate coefficient calculation in $\prod_{j=1}^{12}(1-t^j)^{-1}$ checks that the list of distinct partitions is complete at each size.

For each size the verifier checks the Frame–Robinson–Thrall quotient against both other counts, transposition invariance, the Frobenius–Burnside sum of squares and the Frobenius–Schur involution count.

$$
\sum_{\lambda\vdash n}(f^\lambda)^2 = n!,
\qquad
\sum_{\lambda\vdash n} f^\lambda =
\sum_{j=0}^{\lfloor n/2\rfloor}\frac{n!}{2^j j!(n-2j)!}.
$$

The term for $j$ counts involutions with $j$ disjoint transpositions. The denominator forgets the order inside each pair, the order of the pairs and the order of the fixed points. Through size seven the verifier also tests $\pi(\pi(i))=i$ directly and counts diagonal RSK pairs.

## RSK, inversion and Greene maxima

[Row insertion](rsk.py) bumps the first larger label into the next row and records the time of the new cell. Reverse bumping removes the cell of largest recording time and exchanges its entry with the rightmost smaller entry in each row above it. The inverse uses backward linear scans. The forward algorithm uses binary search.

For each permutation the checks recover the word, insert the inverse permutation, require exchanged tableaux and test that self-inversion is equivalent to equal tableaux. Each pair must be new. The entire image must equal the union over shapes of the Cartesian squares of the independently enumerated standard tableaux. This verifies both directions of the bijection on the stated domain.

For a set $S$ of positions, let $c(S)$ be the minimum number of increasing subsequences that partition it. Put $c(\varnothing)=0$. For nonempty $S$, enumerate every increasing chain $C$ containing the first position in $S$. Then

$$c(S) = 1 + \min_C c(S\setminus C).$$

The first position belongs to exactly one chain in every partition. Conversely each choice extends a partition of the complement. The computation visits masks in increasing order. A candidate tail after the first position must consist of larger values and itself have chain count one, or be empty. Both the tail and the complement have smaller masks.

For each $k=1,\ldots,n$, maximize $|S|$ subject to $c(S)\le k$. A maximizing family can be split to use exactly $k$ nonempty chains since at least $k$ singleton positions are feasible. Negating entries gives the decreasing problem. Compare these two maxima with the sums of the first $k$ rows and columns respectively. Independent dynamic programs for the longest subsequences ending at each position check LIS and LDS again.

In `inc_masks` and `dec_masks`, bit zero marks the first position. Entry $k-1$ lists the disjoint chains for budget $k$. The verifier replays their order, disjointness and total length. Families stop when all positions are covered. The arrays `increasing` and `decreasing` include every budget through $n$.

## Kostka support

A semistandard tableau has weak rows and strict columns. Content $\mu$ prescribes $\mu_i$ copies of label $i$. Write $L_k$ and $M_k$ for the first $k$ partial sums of $\lambda$ and $\mu$. Column strictness forces labels at most $k$ into the first $k$ rows. Thus a negative difference $L_k-M_k$ proves impossibility. A zero count stores the first such $k$ in `deficit`.

Conversely suppose $L_k\ge M_k$ for all $k$. Set $r=\ell(\mu)$ and $d=\mu_r$. Remove $d$ rightmost boxes greedily from bottom to top, taking at most $\lambda_i-\lambda_{i+1}$ from each row. The total capacity is $\lambda_1\ge d$. These row intervals have disjoint columns, so the removed cells form a horizontal strip. The remaining widths interlace the old widths.

The capacity strictly below row $k$ is $\lambda_{k+1}$. For $k<r$ the remaining prefix satisfies

$$L_k - \max(0,d-\lambda_{k+1}) = \min(L_k,L_{k+1}-d) \ge M_k,$$

since $\mu_{k+1}\ge d$. The remaining partition therefore dominates the truncated content, including equality of totals. Recurse to the empty shape and put label $r$ in the removed strip. Its cells occur at row ends and column bottoms, with no two in a column. This constructs a valid witness.

[The implementation](schur.py) checks that each constructed witness occurs in a direct cell-by-cell enumeration. An independent recurrence sums over all interlacing shapes obtained by removing the largest label. The two counts must agree. Standard content is also checked against the standard tableaux. The first incomparable pairs occur at size six, namely $(3,3)$ with $(4,1,1)$ and $(2,2,2)$ with $(3,1,1,1)$.

## Jacobi–Trudi

For integer inputs $x$, start with $h_0=1$ and all positive degrees zero. For each variable $v$, update $h_d$ to $h_d + v h_{d-1}$ in ascending degree. This multiplies the generating series by $(1-vt)^{-1}$. Negative indices give zero.

Construct $A_{ij}=h_{\lambda_i-i+j}$. Bareiss elimination uses row exchanges with determinant sign changes. Each update divides a two-by-two minor of the current matrix by the previous pivot, initially one. Every division checks its remainder. A missing pivot in the active column gives determinant zero. Independently enumerate all semistandard fillings over the input alphabet and add $\prod_{u\in\lambda}x_{T(u)}$. Each record stores the matrix, both results and the number of terms.

For three variables the points $(a,b,1)$ with $a,b\in\{-3,-2,\ldots,4\}$ determine the entire polynomial in the tested degrees. Each determinant term and tableau monomial is homogeneous of degree $n\le7$ when nonzero. Setting the last variable to one leaves degree at most seven in each other variable. Eight distinct roots in each coordinate force the difference to vanish by univariate interpolation twice. Homogeneity recovers the third variable. The other evaluations are pointwise checks, including repeated, zero, negative and large inputs.

## Binary64 diagnostics

The exact quotient and branching count must agree before a floating-point result is examined. Multiply factorial factors in increasing order and hooks in row-major order, starting both accumulators at `1.0`. Divide once. Hex strings store finite binary64 values exactly. Nonfinite results are strings to keep each JSON record valid.

Exceeding $2^{53}$ removes the guarantee that consecutive integers can be represented. Some larger integers remain exact. In particular $23!$ has 75 bits with 19 trailing zeros, leaving 56 significant bits. Shape `(15,8)` gives `245157.00000000003` instead of `245157`. Actual exponent overflow occurs at $171!$. Shape `(170,1)` yields infinity with a finite hook product. At `(171,1)` both products overflow and division yields NaN. The exact dimensions are 170 and 171.

## Fixed-width arithmetic

In row-major order, every hook is a subset of the positions at or after its cell. Hence the product for $n$ cells is at most $n!$. The native bound $n\le20$ makes every valid partial product fit in a signed 64-bit integer. SIMD multiplication splits the running product into two 32-bit halves and multiplies each by the small hook factor. The diagram checker compares row and column occupancy at every coordinate. Invalid lanes contribute zero.

Dominance inputs have nonnegative parts. The first prefix exceeding the signed range sets the sign bit on vector addition. A failed lane stays rejected. The scalar path checks available capacity before adding. Standard fillings must cover all $n$ low bits of a label mask with exactly $n$ cells, which precludes missing, repeated or out-of-range labels.

[Native reference tests](native/main.c) compare against suffix sums, explicit hook cell scans and all same-row and same-column cell pairs. [The Python bridge](crosscheck.py) also checks the native output against the exact datasets. Corruption tests exercise mathematical checks and alter each field of a representative record from each dataset with a recomputed hash.
