# How far can shortening take us?

Regard a word as its binary coordinate vector. Its Hamming distance from another word is their squared Euclidean distance. Number the coordinates from 0 to 15, least significant bit first. Let $C$ consist of words of even weight for which the bitwise XOR of the occupied indices is zero. This is the extended $[16,11,4]$ Hamming code. Its five independent check rows are the constant and four coordinate functions on the four-bit indices.

**Theorem.** The largest rainbow-four-free subsets of $C$ have 1,024 words. They are precisely the sets choosing one word in every complementary pair. If a rainbow-four-free set has $1024-e$ words, it contains at most $2e$ complete pairs.

The nonzero weights are $4,6,8,10,12,16$. A set with no complementary pair loses the last distance. Fixing bit zero to zero and then deleting it gives one such transversal in dimension 15. This is shortening. Deleting the bit without fixing it leaves a rainbow quadruple, as does changing just the zero word of the shortened set to 1.

| Set | Four words in order | Six distances in lexicographic pair order |
|---|---|---|
| Full | 0, 65535, 15, 4472 | 16, 4, 6, 12, 10, 8 |
| Punctured | 0, 7, 408, 739 | 3, 4, 6, 7, 5, 8 |
| Shortened with one bit changed | 1, 30, 45, 2674 | 5, 3, 7, 4, 6, 8 |

## A block of 32 words

Here is a finite proof of the maximum alone. Take the binary span of

$$
65535,\quad 7661,\quad 16335,\quad 11707,\quad 11892 .
$$

These words belong to $C$, are independent and generate a block of 16 complementary pairs. Colour the edge between pairs by the smaller of the two possible distances, hence 4, 6 or 8. Call a pair occupied if at least one of its words is present and doubled if both are present.

A rainbow must use distance 16, hence a doubled pair $p$. It must then use two other pairs $a,b$, since two doubled pairs would repeat a distance. The distances to the two words at $p$ must be $4,12$ and $6,10$ in some order. Thus $pa,pb,ab$ have colours $4,6,8$ after possibly interchanging $a,b$. Conversely these colours suffice regardless of which words at $a,b$ were taken.

For each of the $2^{16}$ possible occupied sets, mark a pair ineligible to be doubled when it plays the role of $p$. At occupied sizes 0 through 16 the largest numbers of eligible occupied pairs are

$$
0,1,2,3,4,5,6,7,8,5,4,4,4,1,0,0,0 .
$$

Adding the occupied size never gives more than 16. The 64 cosets partition $C$ and translation by XOR preserves distances. This gives the bound. [The direct replay](ham_oracle.py) generates all quadratic truth tables on four variables. These lie in $C$ because multiplying by any check row gives degree at most three, whose monomials have even weight. Independence gives the whole code. The replay checks all word pairs and recovers the exclusions from all 35,960 quadruples of the specified block. There are 512 rainbow quadruples there.

## Why equality forces a transversal

Work on the additive quotient $W=C/\langle 65535\rangle$ of size 1,024. Let $z$ be the occupied fraction, $m=1-z$ the missing fraction and $p$ the doubled fraction. The two neighbourhoods $A,B$ of zero of colours 4 and 6 have sizes 140 and 448. Join $a\in A$ to $b\in B$ at colour 8, with incidence matrix $M$. The following exact data are checked by [a Walsh transform and bit intersections](exact.py) and [a separate character sum and set intersections](spectral_oracle.py).

* The row and column sums of $M$ are 192 and 60. Every absolute row sum of $MM^\top/(192\cdot60)-J/140$ is $9/70$, with $J$ all ones.
* The joint eigenvalues of the two unnormalised neighbourhood sums on $W$, with multiplicities, are

| $A$ | $B$ | multiplicity |
|---:|---:|---:|
|140|448|1|
|28|0|120|
|−4|0|840|
|12|−64|35|
|−20|64|28|

Indeed the characters diagonalise both sums by translation. The eigenvalues for a character are its sums on $A,B$. One can enumerate them by even masks modulo the span of the five check rows, since those are exactly the masks trivial on the respective quotient direction and on $C$.

Let $u,v$ denote the fractions of occupied neighbours of the two colours at a uniform vertex of $W$. Apply the normalised sums to the centred occupancy indicator. By the table and orthogonality,

$$
\mathbb E[(u-z)^2+(v-z)^2]\le (2/49)z(1-z).
$$

At a doubled vertex the occupied neighbours span no edge of $M$ by the three-colour criterion. For a uniform random edge of $M$ the two occupancy indicators therefore have covariance $-uv$. On mean-zero functions the conditional averaging operator from columns to rows has squared norm at most $9/70$ in uniform probability norms. Indeed its product with its adjoint is $MM^\top/(192\cdot60)$, and after removing constants the maximum absolute row sum bounds its spectral radius. Applying Cauchy–Schwarz to the centred indicators and squaring gives

$$
uv\le (4/25)(1-u)(1-v),\qquad uv\le (4/21)(1-u-v),
$$

including $uv=0$, since $9/70<4/25$.

For $2/5\le z\le1/2$ this forces $(u-z)^2+(v-z)^2\ge2(z-2/7)^2$ at each doubled vertex. For $w=u+v\le4/7$ use convexity. Above $4/7$ substitute the second bound on $uv$ into $w^2-2uv-2zw+2z^2$. The resulting quadratic is increasing there and gives the same bound at $4/7$. For $z\ge1/2$ the cost is at least its value at $z=1/2$, since $w\le1$, hence at least $9/98$.

In the middle range this yields $p\le mz/[49(z-2/7)^2]\le5m/8$ by monotonicity. In the upper range $p\le4mz/9$. Below $2/5$ simply use $p\le z\le2m/3$. Thus $p\le2m/3$ always. The deficit is $e=1024(m-p)$, so $1024p\le2e$. In particular equality in the size bound forces $m=p=0$.

## A Delsarte certificate in dimension 15

Every binary code of length 15 with allowed distances $4,6,8,10,12$ has size at most 1,024. For

$$
K_j(x)=\sum_i(-1)^i\binom xi\binom{15-x}{j-i}
$$

take $F=6K_0+6K_1+3K_2+3K_3+K_4+K_5$. Direct substitution gives $F(0)=6144$ and zero at all five allowed distances. Each $K_j$ evaluated on the distance matrix is a Gram matrix of the signs of all weight-$j$ binary characters. Summing entries on $N$ words gives $6144N\ge6N^2$. This certificate also applies to nonlinear codes. Its hypothesis is stronger than excluding a rainbow quadruple.

## Where the construction stops

* In length $2^a$ with $a\ge5$, choose an affine four-flat of indices avoiding zero. Extend every length-16 codeword on this flat by zero. Even weight cancels the translation in the XOR check, so the first rainbow in the table survives shortening. Merely requiring even weight also retains this example in any length at least 16.
* For Reed–Muller order at least two on at least six variables, take zero and the three quadratic evaluations with coefficient masks 1272650, 210670, 1272321. Bits first encode the six variables in increasing order, then their 15 distinct products in lexicographic order. The six distances are $28,24,40,32,48,36$. All vanish at the zero input. Ignoring extra variables multiplies all distances by the same power of two, and shortening at zero preserves them. Order one gives just $2^{a+1}$ words, the affine functions with nonzero weights $2^{a-1},2^a$.
* On the doubled $D_4$ roots, the long roots of $F_4$ in this scaling, take all $\pm2e_i\pm2e_j$. In dimension eight include also all sign vectors with even negative parity to obtain the doubled $E_8$ roots. Adding zero gives 25 and 241 points respectively, with squared distances $8,16,24,32$.
* For the Barnes–Wall and Leech minimal shells take $x,-x,y,z$ with $x=a(e_0+e_1)$ and $y=a(e_0+e_2)$. In dimension 16 use $a=2$ and $z$ the indicator of the odd indices, an affine hyperplane. In dimension 24 use $a=4$ and $z$ twice the indicator of the octad $\{1,12,13,14,16,17,18,22\}$. This is row 1, counting from zero, of the systematic Golay generator with bordered quadratic-residue block on 11 positions. The borders are ones except at the corner, and the inner block has ones at column minus row in $\{0,1,3,4,5,9\}$ modulo 11. The distances squared are $32,8,12,24,20,16$ and four times these, respectively.

The coordinate conventions come from the [Construction A index](https://github.com/Moissanite-Labs/siliquant/pull/80), [root and Barnes–Wall calculations](https://github.com/Moissanite-Labs/siliquant/pull/139), [two root lengths in dimension four](https://github.com/Moissanite-Labs/hone/pull/7) and [Golay construction](https://github.com/Foundation-0/incentre-lattices/pull/106). The [Delsarte calculation over seven symbols](https://github.com/Foundation-0/gfq-codes/pull/21) is a related use of sign and zero checks. All code here runs independently of those repositories.
