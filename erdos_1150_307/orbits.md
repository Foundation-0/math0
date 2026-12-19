# Simultaneous fourth moments in the five Hadamard classes of order 16

A column signing can turn one prescribed Hadamard row into any sign word. The restriction appears when the same operation has to work for every row. At order 16 the best possible worst row ties the length-16 Rudin–Shapiro polynomial in fourth moment. Every row of every optimiser attains the tie, and all sixteen admit a common Golay construction.

For $x\in\{1,-1\}^n$ write $P_x(z)=\sum_{j=0}^{n-1}x_jz^j$. Use normalised arc length on the circle, and put

$$
c_k(x)=\sum_{j=0}^{n-1-k}x_jx_{j+k},\qquad
E(x)=\sum_{k=1}^{n-1}c_k(x)^2,\qquad W(H)=\max_{x\text{ row of }H} E(x).
$$

The Fourier coefficients of $|P_x|^2$ are $n$ at zero and $c_k$ at both $\pm k$. Parseval therefore gives $\|P_x\|_2^2=n$ and

$$
\frac{\|P_x\|_4^4}{n^2}=1+\frac{2E(x)}{n^2}
=1+\frac1{F(x)},\qquad F(x)=\frac{n^2}{2E(x)} .
$$

## Sharp minima

Write $H_i$ for the five matrices constructed in [`orbit.py`](orbit.py) and tabulated independently in [`orbit_oracle.py`](orbit_oracle.py). They are intended to be the representatives [had.16.0](https://neilsloane.com/hadamard/had.16.0.txt), [had.16.1](https://neilsloane.com/hadamard/had.16.1.txt), [had.16.2](https://neilsloane.com/hadamard/had.16.2.txt), [had.16.3](https://neilsloane.com/hadamard/had.16.3.txt), [had.16.4](https://neilsloane.com/hadamard/had.16.4.txt), in that order, but they were generated from XOR generators and have **not** been compared with Sloane's files. The values $B_i$ do not depend on the row and column order. The values $S_i$ and the row statements below are about the matrices as constructed here. $H_0$ is Sylvester in binary order. Define

$$
S_i=\min_{D} W(H_iD),\qquad B_i=\min_{D,\Pi} W(H_iD\Pi)
$$

with $D$ diagonal with sign entries and $\Pi$ a permutation matrix. The order of the supplied columns matters to $S_i$. The value of $B_i$ is invariant under signed row and column permutations. Transposition is a separate operation.

**Theorem 1 (finite enumeration).** In the following table the count for $S_i$ identifies $D$ with $-D$. The count for $B_i$ counts resulting matrices up to row signs and row permutations only. In particular, reversal and alternating column signs can give different matrices in the count. The last two columns give the optimal worst normalised fourth moment and minimum merit factor for the full orbit.

| $i$ | $q$ | $S_i$ | Signings | $B_i$ | Matrices | $1+B_i/128$ | $128/B_i$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 15 | 40 | 160 | 40 | 136 | $21/16$ | $16/5$ |
| 1 | 27 | 72 | 64 | 40 | 168 | $21/16$ | $16/5$ |
| 2 | 45 | 88 | 64 | 48 | 9 | $11/8$ | $8/3$ |
| 3 | 78 | 96 | 2 | 56 | 4 | $23/16$ | $16/7$ |
| 4 | 57 | 104 | 72 | 52 | 2 | $45/32$ | $32/13$ |

All 304 global minimisers have $E(x)=40$ for every row. The maximum number of pairwise orthogonal sign rows with $E<40$ is ten. The bound concerns partial families without a completion requirement.

Before any operation, the first best row of $H_3$ is row 10 (numbering from zero), with $E=120$, $F=16/15$ and fourth moment ratio $31/16$. For $H_0$ it is row 14, with $E=248$, $F=16/31$ and ratio $47/16$. The best unmodified row favours $H_3$ by a factor $31/15$ in merit. The optimised worst row under signed permutations favours $H_0$ by $7/5$. In fact $120$ is exactly the expected energy of a fair length-16 sign word, since in each $c_k^2$ only the diagonal terms have nonzero expectation. The length-16 Rudin–Shapiro word has $E=40$. At its own length, Barker's length-13 word has $E=6$ and ratio $181/169$.

### How the enumeration covers the orbits

The classification input is M. Hall Jr., *Hadamard matrices of order 16*, JPL Research Summary 36-10, vol. 1 (1961), 21–26. There are [five signed equivalence classes](https://neilsloane.com/hadamard/index.html). For each pair of distinct rows take the entrywise product up to overall sign. Let $q$ count the distinct such products. Column signs cancel, column permutations relabel the products and row signs disappear in the quotient. The five different $q$ in the table therefore identify the classes completely. In particular $H_4=H_3^\top$ has a different minimum.

Choose the sign of each row to make its first entry positive. Encode $+$ by 0 and $-$ by 1, with the first entry in the most significant bit. The space of sign words modulo overall sign is the binary vector space $\mathbb F_2^{16}/\langle\mathbf1\rangle$. The chosen representatives identify it with 15-bit words, addition being XOR. A signed column permutation acts affinely on this space. Orthogonal words differ in eight positions, so a whole basis lies in one weight parity. The two programs use all $2^{15}$ words. For fixed order each possible signing is a translate by one word. The first attaining masks in numerical order are $857,1334,4382,10910,1545$.

For arbitrary column order there are two exhaustive cases.

1. For $H_0,H_1,H_2,H_3$ the first eight rows and last eight rows each form an affine three-dimensional space. This follows directly by adding the first row of each half to its eight words and checking closure. Every signed image is therefore a union of two affine blocks of eight pairwise orthogonal words.
2. The rows of $H_4$ form eight pairs with a common difference $d$, initially $255$. This property also survives the affine action. For each weight-eight $d$ form the candidate pairs $\{x,x+d\}$ in the eligible list and join two pairs exactly when their four rows are mutually orthogonal. The test on $x,y$ from two pairs is that $x+y$ has weight four both on the support of $d$ and off it. Enumerate all eight-cliques.

For the first case, binary row reduction gives any affine block in increasing order as

$$
x,\ x+d,\ y,\ y+d,\ z,\ z+d,\ h,\ h+d,\qquad h=x+y+z .
$$

Indeed the three pivot bits in decreasing significance order the eight words lexicographically. Toggling the least significant pivot switches consecutive partners by the same difference $d$. The last pair then follows by affine closure. In the first six entries, orthogonality tests give weight eight for every nonzero direction in the span of $d,x+y,x+z$. Thus the last pair only needs a membership and ordering check.

How do we match two blocks? On removing the signs of the first row, each column of a block is one of eight characters of its direction space. Each occurs twice because the nonconstant character sums vanish by row orthogonality. Consequently the column Gram matrix of a block has diagonal 8, entries $\pm8$ within the corresponding pairs of positions and zeros elsewhere. Two blocks complete a basis precisely when their pairings agree and the signs within every pair are opposite.

The first program grows the ordered blocks by a third pair and uses this signed pairing criterion. The second combines parallel affine planes and adds the full column Gram matrices. It encodes each outer product by multiplying $\sum_j x_j64^j$ and $\sum_k x_k64^{16k}$. Comparing a sum with the encoding of $16I$ is exact. The discrepancy in each position is of absolute value at most 16, so successive reduction modulo 64 forces each digit to vanish.

Both programs deduplicate sorted tuples of rows and check orthogonality. The two-block search uses $E\le56$ and the paired search uses $E\le52$. This covers each class at least through its first occupied level. In the first four classes the counts by **exact** maximum, in increasing order for $40,48,52,56$, are

$$
(136,6,0,261),\quad(168,26,0,648),\quad(0,9,2,456),\quad(0,0,0,4).
$$

In class 4 two matrices first occur at 52. No other maximum occurs through the stated cutoffs. The peak minimisers in [the continuous peak calculation](peak.md) belong to the same two classes as the fourth moment minimisers.

For the separate partial-family bound the graph has the 264 words with $E<40$ as vertices and orthogonality as adjacency. Branching on successive vertices and restricting to their remaining neighbours gives clique number 10. The independent search uses proper greedy colourings as upper bounds.

## A common endpoint for every optimal basis

A pair $x,y$ is Golay complementary if $c_k(x)+c_k(y)=0$ for all positive shifts. Equivalently $|P_x|^2+|P_y|^2=2n$ on the circle. Write $X_j$ for bit $j$ of the coefficient index, starting at the least significant bit. The [Davis–Jedwab construction](https://doi.org/10.1109/18.796380) uses sign exponents of the form

$$
X_aX_b+X_bX_c+X_cX_d+\ell(X)\pmod2
$$

where $a,b,c,d$ order the four coordinates and $\ell$ is linear. Multiplication by $(-1)^{X_a}$ or $(-1)^{X_d}$ gives a complementary partner. For example, in a fixed shift sum, terms whose two indices differ at the chosen endpoint cancel between the partners. For the remaining terms, start at that endpoint and find the first bit along the path where the indices differ. Flip the preceding bit in both indices. This preserves the shift and gives a fixed-point-free involution. The difference of the exponents changes by one, cancelling the terms.

**Theorem 2 (equality structure).** The rows appearing in the global minimisers are exactly the 160 normalised length-16 Golay words with $E=40$. Each of the two minimising classes realises the entire set. In every individual minimiser the sixteen paths have a common endpoint. The simultaneous complementary column signings, up to overall sign, are exactly the coordinate signs on those common endpoints.

To check this, group words by their entire autocorrelation vectors and look up the negative of each vector. Exactly 192 words have a partner. These are precisely the $12\cdot16$ path words, counting paths up to reversal. One check generates the words from the quadratic terms, the other recovers the terms by Boolean Möbius inversion. For each of the 304 bases $A$ the programs compare

$$
\bigcap_{x\in A}\{x+y:c(y)=-c(x)\}
\quad\text{and}\quad
\bigcap_{x\in A}\{\text{coordinate masks of the endpoints of }x\}.
$$

Here $+$ denotes XOR and $c$ is the vector of positive-shift correlations. The sets agree. In class 0 the sizes are one for 96 bases and two for 40. In class 1 the corresponding counts are 128 and 40. Thus every basis admits a single diagonal signing $D$ that works for all rows at once.

## Two inequivalent families at every doubled order

Start with any global minimiser $A$ and such a $D$. For explicit seeds use the first two `orbit_witness` lists in the output with the common mask $13107$ for either. Replace

$$
A\longmapsto
\begin{pmatrix}A&AD\\ A&-AD\end{pmatrix},
\qquad
D\longmapsto\operatorname{diag}(I,-I).
$$

Orthogonality follows by block multiplication. Each complementary pair $P,Q$ gives the new pair $P\pm z^nQ$, still complementary at length $2n$. In its squared modulus the constant is $2n$, while $z^nQ\overline P$ has strictly positive frequencies. Hence the new energy is

$$
\int |Q|^2|P|^2=2n^2-\|P\|_4^4=n^2-2E .
$$

Both checkers evaluate the first doubling directly, giving $E=176$. For $n=16\cdot 2^t$ every row has the same demerit factor

$$
\delta_t=\frac{2E_t}{n^2}
=\frac13-\frac1{48}\left(-\frac12\right)^t ,
\qquad \delta_{t+1}=(1-\delta_t)/2 .
$$

The limit $F\to3$ is familiar from the [Rudin–Shapiro recurrence](https://www.sfu.ca/~jed/Papers/Jedwab.%20Merit%20Factor%20Survey.%202005.pdf). Here the same formula holds throughout an orthogonal basis. Its class remains distinguishable at every step. A product of rows coming from different parent rows has form $(v,v)$ or $(v,-v)$ for a parent product $v$. Rows from the same parent supply the extra $(\mathbf1,-\mathbf1)$. Thus $q'=2q+1$, starting at 15 or 27.

For $Y=|P|/\sqrt n$ every lifted row satisfies

$$
\|Y\|_2=1,\qquad \|Y\|_4^4=1+\delta_t,\qquad
\sqrt{1+\delta_t}\le\|Y\|_\infty\le\sqrt2,
\qquad
\frac1{\sqrt{1+\delta_t}}\le\|Y\|_1
\le1-\frac{\delta_t}{2(1+\sqrt2)^2}.
$$

The lower bounds follow by interpolation and the peak bound by complementarity. The last inequality uses $\int(Y^2-1)^2=\delta_t$ and $\int(Y-1)^2=2(1-\|Y\|_1)$. At each order $32\cdot4^r$, the upper peak bound is attained by at least one row in each output pair. At $z=1$ the two integer values have squares summing to $2n=4^{r+3}$. Repeated division by four forces one value to vanish. These families retain a positive fourth moment excess, so the finite conclusion does not give ultraflatness or an unrestricted asymptotic extremum.

## Reproduction

Run `python -I -B orbit.py` and `python -I -B orbit_oracle.py` independently. Both return the same JSON, including representative witnesses, the energy histograms and a digest of the 1,718 sorted bases. The digest stream sorts first by $q$, then by the increasing row tuples, encoding $q$ as one byte and each word as two bytes, most significant byte first. All searches use integer arithmetic.
