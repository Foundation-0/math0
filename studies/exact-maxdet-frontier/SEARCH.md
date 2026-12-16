# Structured search and exact local tests

The six scaled determinants in `hunt.txt` match the reference values. No search improved a benchmark. The construction program takes no input files. It uses known Gram patterns as mathematical targets at four orders and constructs the signs afresh. Agreement of a lower bound with a known witness alone cannot establish global optimality.

| Order | Scaled absolute determinant | Factorization | First winning method, default budget | Default samples | Deep samples | Deep escape ties out of 512 | Axis pairs |
|---:|---:|---|---|---:|---:|---:|---:|
| 15 | 25515 | $3^6·5·7$ | Bordered Legendre pair and ascent | 156 | 2470 | 271 | 210 |
| 19 | 3411968 | $2^{12}·7^2·17$ | Projected moments | 158 | 2505 | 478 | 342 |
| 22 | 195312500 | $2^2·5^{11}$ | Two circulants and two borders | 97 | 1519 | 512 | 462 |
| 23 | 662671875 | $3·5^6·67·211$ | Projected moments | 128 | 2004 | 411 | 506 |
| 27 | 198087192576 | $2^{12}·3^{12}·7·13$ | Incidence search | 162 | 2525 | 512 | 702 |
| 34 | 9007199254740992 | $2^{53}$ | Two circulants and two borders | 98 | 1530 | 512 | 1122 |

## Replay

Run from the repository root. The search needs the compiler's signed 128-bit integer extension. The separate C verifier links to GMP.

```sh
export CUDA_VISIBLE_DEVICES=""
gcc -std=c11 -O3 -march=native -Wall -Wextra -Werror search.c -o /tmp/sign-search
gcc -std=c11 -O3 -march=native -Wall -Wextra -Werror check.c -lgmp -o /tmp/sign-check
/tmp/sign-search --log | cmp - hunt.txt
python -I -B neighborhood.py hunt.txt
/tmp/sign-search --archive > /tmp/sign-default.txt
/tmp/sign-search --deep --log --archive > /tmp/sign-deep.txt
for f in /tmp/sign-default.txt /tmp/sign-deep.txt
do
    sha256sum "$f"
    /tmp/sign-check sign "$f"
    python -I -B check.py sign "$f"
done
```

Each line gives the order, $|\det X|/2^{n-1}$ and the row-major signs. The default output retains the first maximum at each order. The archive streams every positive determinant submitted for scoring, including duplicate matrices, the first nonsingular seed when trial zero succeeds, all completed climbs and all escape endpoints. Intermediate arithmetic moves are transient. Both independent verifiers accepted both streams.

| Stream | Lines | SHA-256 |
|---|---:|---|
| Default | 799 | `420841d7428e705ae4e4dc010c6c8edc7ddaafffa5bddb684cf6a0137d78352f` |
| Deep | 12553 | `315866138f40f02f06c3ffcbe3a6696c2f4be14febf4c890eb85e6dddbb3d9e6` |

The two budgets use 32 and 512 trials per family and the same number of incumbent escapes per order. An unsigned xorshift generator starts at $107+n$. Each family gets fresh random borders where applicable, a row permutation, and up to $n$ attempted entry flips before ascent. Singular starts are checked modulo three primes and skipped. Escapes alternate between rows and columns. They change up to $\lfloor n/2\rfloor$ disjoint pairs using the polygon method below, even accepting losses, then try up to seven random flips and ascend again. The 3072 deep escapes gave zero improvements. Ties can include a return to the starting point or an equivalent design. The two budgets can return different matrices with the same score.

## Structured seeds

**Complementary circulants.** Enumerate binary necklaces up to global negation and test every nonzero lag of the periodic autocorrelation, using reflection symmetry. At each order use the Goethals–Seidel array with the first four-word solution whose summed correlations vanish. Check the resulting order-$4\lfloor n/4\rfloor$ core is orthogonal. Append random borders.

For odd orders use two words of length $(n-1)/2$. Sum $-2$ at each nonzero lag gives a Legendre pair. Sum $+2$ gives an Ehlich–Wojtas core where available. Insert the circulants into
$$
K=\begin{pmatrix}A&B\\-B^T&A^T\end{pmatrix}
$$
and append one random row and column.

**Even construction.** At $n=2k+2$ with $k=10,16$, find two length-$k$ words whose autocorrelations sum to $-4$ on odd lags and zero on nonzero even lags. The sum over all lags including zero vanishes, so each word has sum zero. Append to $K$ the two columns constant on the two halves with values $(1,1)$ and $(1,-1)$, their transposes as rows, and the ordinary order-two Hadamard corner. This uses the bordered circulant approach described in [Orrick's historical notes](https://willorrick.wordpress.com/2012/10/07/the-hadamard-maximal-determinant-problem-website-up-to-date/).

The two core Gram blocks after bordering are $2k I+2vv^T$ with $v$ alternating. Off-block products vanish by commutativity of the circulants. Each border row links by 2 to one full half and by zero to the other, and the borders are mutually orthogonal. Each enlarged block has determinant $(2k)^{k-1}(4k)(2k+2-2)$ by a Schur complement along the all-ones vector perpendicular to $v$. Thus the absolute sign determinant is $4k(2k)^k$.

**Incidence search.** At 15 and 27 target the Ehlich partitions $(k,k,k,k-1)$ for $k=4,7$ respectively. See the [order-15 analysis](https://arxiv.org/abs/math/0401179) and [Tamura's order-27 Gram](https://maths-people.anu.edu.au/~brent/maxdet/order27/). Choose a symmetric off-diagonal border incidence pattern. At 15 each group of four has three rows missing one distinct point and one full row on the last three coordinates. Use an all-minus corner. At 27 split the edges of the complete graph on six points into three five-edge sets, each with two vertices of degree one and four of degree two. Fix a Hamiltonian path for the first set. Each group of seven encodes the two singletons of degree one followed by its five edges. Use the corner $J-2I$.

For each bulk row choose plus counts on the three equal blocks by cyclically shifting $(0,2,3)$ or $(3,2,6)$ according to its group. Add one to each count on full-border rows at 15, or subtract one on singleton rows at 27. Enumerate all bit masks of those weights. Require the target distances to the last rows and then backtrack against prior rows. These profile choices restrict the search. Success is checked on the resulting signs.

**Projected moments.** At 19 and 23 target $XX^T=X^TX=G$. The support patterns come from the reference signs in [A. Ukhalov's 2019 dataset](https://doi.org/10.17632/hzf94h43c5.1) ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), data from W. Orrick and B. Solomon) after switching columns with odd negative weight and forming the Gram. See also [Brent et al., Fig. 1](https://maths-people.anu.edu.au/~brent/pd/rpb244.pdf#page=14) and [Orrick et al., order 23](https://arxiv.org/abs/math/0304410). No source signs are embedded in the search.

Put $R=G-(n-3)I$. Then $XR=RX$, hence $XR^hX^T=GR^h$. First enumerate each row's sums on classes of identical columns of $R$. These sums determine $xR$ and all its moments $xR^h x^T$ for $h\ge1$. Require even negative weight and the three diagonal moments for $h=1,2,3$. Expand the surviving sums to bit patterns. Backtrack by checking pairwise products for $h=0,1$ and breaking ties among equal partial columns in the same class. This procedure finds witnesses and makes no completeness claim for the whole sign space.

## Exact arithmetic

Switch to positive first row and column. Write the inner block as $J-2B$. Subtraction gives $|\det X|=2^{n-1}|\det B|$. Fraction-free Gauss–Jordan elimination on $[B\mid I]$ with row pivoting gives a signed scale $d$ and $dB^{-1}$. By block inversion, with switches undone, store $C=2dX^{-1}$. All divisions are checked. For an entry $x=X_{ij}$ the flip update is
$$
 d'=d-x C_{ji},\qquad C'=(d'C+x C_{:i}C_{j:})/d.
$$
A neutral row permutation permutes inverse columns and preserves the chosen scale. When single flips stall, test all unordered pairs. For a second entry $y=X_{k\ell}$ the score numerator is
$$
(d-x C_{ji})(d-y C_{\ell k})-xy C_{jk}C_{\ell i}
$$
over $d$. If the intermediate flip would be singular, rebuild after applying both. Each accepted ascent step increases absolute determinant strictly.

The binary minors in elimination are bounded by $34^{17}/2^{33}<2^{54}$ via the reverse border construction. Identity columns expand away. Cofactor scaling gives $|C_{ij}|\le33^{33/2}/2^{32}<2^{52}$. Even the temporary sum of $33^2$ scaled cofactors fits signed 64 bits. Products, signed differences, and areas use signed 128 bits. The sum of 34 cofactor magnitudes is below $2^{58}$. For every scored sign matrix a separate elimination on its original entries reconstructs the centered determinant modulo $998244353·1000000007·1000000009>2·34^{17}$. Hadamard's inequality ensures uniqueness. No floating point is used.

## Arbitrary replacements of two whole rows or columns

For any two distinct rows $i,j$ project a candidate row $s$ to
$$
 P(s)=\sum_h s_h(C_{hi},C_{hj}).
$$
Replacing the rows by $s,t$ multiplies the absolute determinant by $|\det(P(s),P(t))|/(4d^2)$ by multiplying on the right by $X^{-1}$. The convex hull of all projections is a planar sum of symmetric segments. The absolute area is convex separately in each argument, so a maximizing pair of vertices exists. Every vertex is exposed by a direction that chooses each nonzero generator's sign by its dot product. The sign changes occur only perpendicular to generators. The C search visits both sides of every such direction, up to global negation, with exact determinant and dot tests for collinear ties. For each first vertex it selects the second signs to maximize oriented area term by term.

The Python audit independently inverts the matrices over rational numbers, orients all generators in one half-plane, sorts by rational slope and traverses half the boundary. Central symmetry lets it test all pairs of the resulting points by absolute area. Both checks cover the transposes as well. On the six saved winners none of the 3344 pairs admits an improvement. This local statement leaves larger coordinated changes open.

To reproduce the packed factorizations from the two raw streams above,
run `python -I -B archive.py --pack /tmp/sign-default.txt /tmp/sign-deep.txt | cmp - data/samples.txt`.
The verifier reconstitutes each row-major sign stream and checks its
digest. The packer splits factors deterministically by trial division
and Pollard rho. It checks the product and uses the twelve-base prime
test only inside the proven 64-bit range. Each archived value is positive.
