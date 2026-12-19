# The two deletions have to agree

## 1. The finite theorem

For a set of words over $\{0,1,2\}$ require every three distinct words to have a coordinate displaying all three symbols. Then

$$
(T(1),\ldots,T(8))=(3,4,6,9,10,13,16,20).
$$

The values are known. See [Kurz, *Trifferent codes with small lengths*, Section 2](https://arxiv.org/pdf/2310.13563) for a different enumeration, including the upper bound at nine. The [verifier](verify_trifference_t8.py) checks each lower bound by direct triple tests. Here is why its search exhausts the upper bounds.

### What survives a deletion?

Keep at most two letters in each of $d$ columns, then puncture those columns. A surviving triple has to separate elsewhere. If at least three rows survive, no two can coincide after puncturing. Thus the surviving size is at most $T(n-d)$ for $d<n$, and at most two for $d=n$. At one column, summing the three possible deletions gives $2T(n)\le3T(n-1)$, enough through length four. At eight the respective caps for $d=1,\ldots,8$ are $16,13,10,9,6,4,3,2$. The full-depth constraints are equivalent to trifference. The checker evaluates the entire family on each witness by intersecting row masks.

In the reverse direction take a punctured code $B$ of size $q$ and split its rows into two sets, both of size at least $k$, to restore a smallest class of size $k$. Swapping the two symbols puts the first row on the first side. For a pair $x,y$ let $G(x,y)$ contain the suffixes that make a rainbow with that pair. In a column where the letters differ, the only possible completing letter is the missing one. This gives `Cube::good` by taking a union. Encoding the three symbols as the three nonzero two-bit vectors makes the missing letter their exclusive-or.

* Intersect $G(x,y)$ for all pairs on the same side. Pairs on opposite sides already separate with each new row.
* When choosing a new suffix $x$, intersect the remaining pool with $G(x,b)$ for every $b\in B$ and $G(x,y)$ for every earlier new suffix $y$. This tests the triples with two and three new rows.
* Take suffixes in increasing order. A pool smaller than the number still required ends the branch. At each binary split, assigning a row can only shrink the pool.

These are `splits` and `add`. One may view the second step as branching on an independent set in the graph of conflicts witnessed by an old row, with additional internal triple constraints. A conflict clique $J$ gives the linear cut $\sum_{x\in J}z_x\le1$. The replay branches integrally even when clique covers alone might suffice.

### The short lists and the unbalanced case

At length three, translate one row to zero and enumerate increasing subsets of sizes four through six. At each later size $m$, $q$ ranges from $\lceil 2m/3\rceil$ to the preceding bound with $q<m$. Choose a column with lexicographically greatest sorted multiplicities. It has a positive smallest class because some column separates a triple. This covers codes with unused letters elsewhere too. For size 15 at length seven choose the **least** profile instead. All classes there are positive since $T(6)\le13$. If the smallest class has size five, every column is $5,5,5$, so forbid any further use of a symbol already at five. For the excluded sizes there is no need to compare profiles.

`normal` branches on tied column keys and tied symbol orders. Every candidate image is obtained by permuting columns, relabelling within columns and sorting rows. Equality of the resulting lists therefore certifies equivalence. Even retaining duplicate representatives would preserve completeness.

| Length | Sizes | Counts in that order |
|---:|---|---|
| 3 | 4 through 6 | 10 combined |
| 4 | 5 through 9 | 38, 25, 3, 2, 1 |
| 5 | 7 through 11 | 944, 269, 55, 5, 0 |
| 6 | 10 through 14 | 63,781, 4,832, 93, 3, 0 |
| 7 | 15 through 17 | 2,164, 3, 0 |

The range at each step contains every required predecessor. A zero excludes larger sets by heredity.

A class of fewer than five in a putative 21-set would leave more than sixteen words. A smallest class of five or six leaves one of the size-16 or size-15 bases. Of the binary splits, 487,024 still have at least $k$ candidate suffixes. None admits $k$ compatible choices. This is the extra argument needed for balance in [the preceding study](https://github.com/Foundation-0/math0/pull/145). The one-column inequality alone would allow smaller classes.

### The common part of two fourteen-word codes

Every remaining column is $7,7,7$. In a pair of columns write $N_{ab}$ for the count at $(a,b)$. Avoiding $a$ and $b$ leaves $21-7-7+N_{ab}=7+N_{ab}$, so each cell is at most six. With margins seven, four entries determine the matrix. Looping over their integer values gives 606 tables with entries between zero and six. Independent permutations of the two alphabets and transposition give 25 orbits. These are the exact two-column restrictions from the margins and slice bounds alone.

Choose a globally largest cell and call it $(2,2)$, of size $r$. Necessarily $3\le r\le6$. Write a row as two initial letters and a suffix of length six. The four parts are

| Part | First two letters | Size |
|---|---|---:|
| $B$ | both binary | $q=7+r$ |
| $X$ | $(2,p_i)$ | $k=7-r$ |
| $Y$ | $(s_j,2)$ | $k$ |
| $Z$ | $(2,2)$ | $r$ |

Avoiding 2 in the second coordinate gives the fourteen rows $B,X$ after puncturing it. Avoiding 2 in the first gives $B,Y$. The very same isometry of the suffix coordinates normalises their common $B$. Consequently it suffices to join two lifts of **one representative**. Normalising the lifts independently could destroy this alignment.

In each lift the restored class has size $k$. Each binary side of $B$ has size at least $7-r=k$ since a cell has at most $r$ rows. The first row can be fixed on the same named side in both splits by two independent symbol swaps. Coincident splits would put $q$ rows in two cells, impossible since $q>2r$. Exchange the columns to consider each unordered pair of distinct lifts once.

Every suffix class in a lift contains at least $7-r$ and at most $\min(7,2r)$ rows. Indeed it loses at most $r$ on deletion and occupies two cells in the surviving column. For $r=3$ the program also checks the cell cap on pairs of suffix columns in $B$ and on each binary side against each suffix column. The following are the remaining tests in `Join`.

1. Let $a,d$ be the subsets of $B$ with first, respectively second, letter 1. Check all four binary cells against $r$. Choose all $p,s$ of respective weights $7-|d|,7-|a|$.
2. For $x_i\in X,y_j\in Y$ consider each $b$ with $b\notin G(x_i,y_j)$. A failure occurs precisely when $b$ starts with $(s_j,p_i)$. Fixing $p$ therefore forces some bits of $s$ to zero or one. Conflicting demands discard that assignment. Two rows of $X$ with equal $p$ must separate in their suffixes with every row of $Y$, and symmetrically for $Y$.
3. A proposed $z\in Z$ needs a suffix rainbow with two rows in the same binary cell, two rows of $X$ with equal $p$, two of $Y$ with equal $s$, any $X,Y$ pair, an $X,B$ pair with equal second letters, and a $Y,B$ pair with equal first letters. All other pairs separate with $z$ in the first two columns. Intersect the corresponding masks.
4. For two rows of $Z$ no old row can help via the first two columns. `add` checks those pairs against $B$ and all triples inside $Z$. The completion callback checks every pair against $X,Y$. Any completion terminates verification with an error.

The counts below are search nodes. The last column counts assignments entering the last step with at least $r$ candidates. There are **zero completions**.

| $r$ | Retained lifts | Unordered pairs | After binary cell cap | After forcing $s$ | Last step |
|---:|---:|---:|---:|---:|---:|
| 3 | 322,872 | 4,624,921 | 1,601,059 | 584,002 | 265 |
| 4 | 861,210 | 217,434,215 | 145,923,763 | 10,137,709 | 2,458 |
| 5 | 93,857 | 192,035,357 | 170,205,842 | 13,954,345 | 138,156 |
| 6 | 8,991 | 13,529,782 | 12,876,345 | 2,140,721 | 154,624 |

In `refutation.profiles` each sorted nine-digit key records the orbit size and the number of last-step calls. A zero means earlier rejection. The representative is computed from $|a|,|d|,|a\cap d|$ and $r$ by completing the margins. The program regenerates the whole search, so none of these counts is an assumed bound. No classification of all optimal length-eight codes is needed.

## 2. What distance data retain

For a word $x$, independently forbid one of the two other symbols at every position. At most one other word survives. Thus $R_b(x)=\sum_{y\ne x} b^{-d(x,y)}$ satisfies $R_2(x)\le1$. For the mean distance counts $A_i$ per row, $A_0=1$, consider nonnegativity, the averaged box row and the ternary Delsarte inequalities

$$
\sum_i A_i K_j(i)\ge0,\qquad K_j(i)=[z^j](1+2z)^{n-i}(1-z)^i .
$$

The inequalities follow by summing squared character sums of weight $j$ over the ternary product group and dividing by the code size. The certificate gives primal and dual vectors maximising $\sum A_i$. For $i>0$ the constraint matrix has rows $-K_j(i)$ then $2^{n-i}$ and right sides $K_j(0)$ then $2^n$. Exact duality gives $8343/215$ at eight and $3663/65$ at nine.

Even retaining balance and the individual box rows misses the obstruction. The seven seeds in `pair_information` and their translates by the constant words give 21 balanced rows at minimum distance four with 105 failing triples. At the smallest length showing ambiguity, $000,011,022$ and $000,011,101$ both have distances $2,2,2$. Only the first triple separates. The program exhausts shorter triples after translation. The missing information is which third row witnesses the conflict.

## 3. Resolving a repeated support

For the weighted fourth moment in [the projection argument](https://github.com/Foundation-0/math0/blob/d136c9a8c1d8bedb1695bf29c00e7558a5bbedac/studies/six-exact-thresholds/SECOND_PROOFS.md), a direct estimate without partitioning gives

$$
\boxed{F\le 377/162+3(5/6)^n}.
$$

This improves $190/81$ with the same error. The analytic proof follows. The verifier checks its finite prefix lists and rational inequalities.

An earlier draft of this section claimed $373/162$. Its repeated-support case weighted the prefix $202$ by $1/27$, but that prefix is at distance two from zero and carries weight $1/9$. The corrected case is below, and the verifier now computes the prefix weights instead of assuming them.

### The projection coefficient

Represent the alphabet by the nonzero vectors in $\mathbb F_2^2$. For product characters $\chi_v$ indexed by the two-bit blocks of $v$ and $\sum p_x=1$, $p_x=|a_x|^2$, write

$$
F=3^{-n}\sum_v 2^{-|\operatorname{supp}v|}\left|\sum_x a_x\chi_v(x)\right|^4.
$$

Retain each coordinate independently with probability $1/2$ to form $I$, and put $k=n-|I|$. Orthogonality on the retained coordinates makes this

$$
3^{-n}\mathbb E\,4^{|I|}\sum_v |R_v+[v=0]B_0|^2,
\qquad R_v=\sum_{x\ne y,\ x_I+y_I=v}a_xa_y,\quad B_0=\sum_xa_x^2 .
$$

Here $R_v$ uses ordered pairs, distinct from the distance rows $R_b(x)$. The diagonal and cross terms cost at most $3(5/6)^n$. Indeed the factor $4^{|I|}$ tilts omission to $1/5$, $|B_0|\le1$ and $\mathbb E|R_0|\le\sum_x p_x R_5(x)\le1$ by the arithmetic-geometric mean inequality.

At fixed $v$ join contributing pairs as edges. An edge and any third incident vertex cannot separate on retained positions. The endpoints agree where $v$ vanishes and all incident rows use the same two letters elsewhere. On the omitted positions forbid a letter avoiding both endpoints at each position. The indicator of survival among incident vertices picks out exactly that edge by trifference. The matrix of inequality on three symbols has binary rank two. Its $k$-fold tensor product therefore has rank $2^k$. Forest edge indicators are independent by leaf deletion, so nontrivial components $H$ satisfy $\sum_H(|H|-1)\le2^k$.

Apply Cauchy to the component sums with weights $|H|-1$ and then to the ordered pairs in each component. This bounds $2^{-k}|R_v|^2$ by a sum of $c_{xy}p_xp_y$ over its ordered pairs. For distinct fibres of sizes $a,b$ the component is complete bipartite and $c_{xy}=2ab/(a+b-1)$. For one fibre of size $a$ it is a clique and $c_{xy}=a$. Now $3^{-n}4^{|I|}2^k$ tilts omission to $1/3$.

Write $u=a-1,v'=b-1$. The gap below $2+(u+v')/2$ is one for a shared fibre and otherwise

$$
\frac{(u-v')^2+u+v'}{2(u+v'+1)} .
$$

For positive sum this is at least $1/3$ by integrality, and at least $1/2$ if exactly one grows. Write $P_x$ for the probability that the fibre of $x$ grows beyond one and put $h_x=R_3(x)-P_x/3$. The expected excess above two is at most $(h_x+h_y)/2$, with an additional saving of $1/3$ times the probability of exactly one growth and $2/3$ times the probability of a shared fibre.

### The shell calculation

For size $m\ge3$, $R_3(x)\le1/2+1/(6\cdot3^{m-3})$. At size three use $2/3$. At size at least four a distance-one neighbour forces all other words to use the third letter there, so there is at most one such neighbour. Deleting it and puncturing gives the recurrence $(1+R'_3(x))/3$. Without one use $R_2\le1$ to get $4/9$.

Assume $m\ge13$ and first take $x$ with no distance-one neighbour. Normalise it to zero. Set $H=53/162$ and $\delta_m=1/(6\cdot3^{m-5})$. We prove $h_x\le H+\delta_m$. Let $j$ count neighbours at distance two. The box row gives $j\le3$ and

$$R_3(x)\le j/9+(1-j/4)8/27.$$

For $j=0,1$ this suffices, using $P_x\ge1/9$ when $j=1$. Any two supports intersect because a triple with zero must separate on their intersection. With two distinct supports $P_x\ge5/27$. With two neighbours at distance two there can be at most three at distance three since equality in the box budget with four would leave no room for another word. Therefore $R_3(x)\le2/9+3/27+(1/8)(16/81)=29/81$ and $h_x\le24/81$ in this distinct-support case.

With three neighbours, three equal supports are impossible because their three words use only two nonzero letters there. Three distinct supports either form a star or a triangle. A star would require three different nonzero letters at the centre, so the triangle is forced in the distinct case. For a repeated support with two neighbours, the two words differ in one or two positions. In the latter case they normalise to $11,22$ and no further word can separate with all pairs from $00,11,22$. In the former they normalise to $11,12$. A third neighbour at distance two must meet them on the common-letter position and use the opposite letter. This yields the complete prefix list below. All displayed rows have zero tails.

| Rows | Allowed prefixes of every further row |
|---|---|
| $00,11,22$ | none |
| $00,11,12$ | $20$ |
| $000,110,120,201$ | $202$ |
| $000,110,201,022$ | $121,212$ |

In a fixed prefix with at least two further rows, their tails together with zero form a trifferent code. Indeed a pair from that prefix cannot separate with $x$ in the prefix, nor can a triple from it. Thus their tail row at zero costs at most $2/3$. A singleton costs at most one.

For three neighbours with a repeated support the only prefix is $202$. It has two nonzero letters, so every further row costs $1/9$ times its tail cost. There are $m-4$ further rows and their tails together with zero form a trifferent code of size $m-3$. The estimate above for that size gives

$$R_3\le 1/3+(1/9)\left(1/2+1/(6\cdot3^{m-6})\right)=7/18+\delta_m/3 .$$

The three neighbours give $P_x\ge5/27$, since the supports $\{1,2\},\{1,2\},\{1,3\}$ are all omitted with probability $(1/3)(1-(2/3)^2)$. Further rows add nothing, because their prefix has support $\{1,3\}$. So $h_x\le7/18-5/81+\delta_m/3=53/162+\delta_m/3=H+\delta_m/3$. This case fixes $H$.

A trifferent code of length ten with 17 words shows that $h_x\le49/162+\delta_m$ is false in this case. Its rows are $0000000000$, $1100000000$, $1200000000$, $2010000000$, $2020000001$ and $202d2$ for the twelve nonzero words $d$ of the length-six witness. It has $R_3=814/2187$, $P_x=5/27$ and $h_x=679/2187>49/162+\delta_{17}$. The verifier recomputes this example exactly.

The tail cost in it is $85/243$, well below the $1/2$ used above, so a sharper tail estimate could lower $H$ again. That would need its own proof.

For the triangle, omission of the union of any two of the three supports requires all three coordinates, so $P_x\ge7/27$. Both prefixes have weight three. If neither prefix is a singleton, their total tail cost is at most $4/3$. Otherwise the other prefix has $m-5$ rows and its tail cost is at most $1/2+1/(6\cdot3^{m-7})$. Hence

$$
h_x\le1/3+(1+1/2)/27-7/81+\delta_m/3=49/162+\delta_m/3\le H+\delta_m .
$$

It remains to handle exactly two neighbours on one support. The other rows start with $20$ and their tails together with zero have no distance-one neighbour at zero. Denote the corresponding tail row and growth probability by $R',P'$. Growth occurs if both prefix coordinates disappear, or if just the first disappears and the tail grows. Thus

$$h_x=5/27+R'/3-2P'/27.$$

The following pairs are upper bounds on $R'$ and lower bounds on $P'$ in the five possible cases for the tail. Its size is $m-2$. For three neighbours the box budget permits at most one at distance three. This gives $1/3+1/27+(1/8)(16/81)=32/81$ in the triangle case.

| Tail neighbours | Row | Growth |
|---|---:|---:|
| 0 | $8/27$ | $0$ |
| 1 | $1/3$ | $1/9$ |
| 2 | $10/27$ | $1/9$ |
| 3 with repetition | $7/18+3\delta_m$ | $5/27$ |
| 3 in a triangle | $32/81$ | $7/27$ |

The tail has size $m-2$, so the repeated row uses the corrected estimate with its $m-6$ further rows: $1/3+(1/9)(1/2+1/(6\cdot3^{m-8}))=7/18+3\delta_m$. Substitution gives $70/243$, $73/243$ and $217/729$ for the rows with one neighbour, two neighbours and a triangle, below $H$. With zero neighbours it gives $23/81$. The repeated row gives $439/1458+\delta_m$, the largest, and it is below $H+\delta_m$.

### Charging distance-one pairs

A partnered endpoint has $P_x=1/3$ exactly and $h_x\le7/18+\delta_m$. Two disjoint partner pairs have different separating coordinates, so exactly one grows with probability $4/9$. Partners themselves share a fibre with probability $1/3$. Either saving brings the bound below $H+\delta_m$.

If only $x$ has a partner, condition on omitting its separating coordinate. The unpartnered $y$ uses the third letter there. Its two collisions with the partners become the same event, replacing their union-bound cost $2\cdot3^{-d}$ by $3^{1-d}$ for a common $d\ge2$. All other collision probabilities stay fixed. Thus conditional growth at $y$ is at most $4/9+1/9$. Only $x$ grows with probability at least $4/27$. The resulting excess is at most $(7/18+H)/2-4/81+\delta_m\le H+\delta_m$.

Finally $\sum_{x\ne y}p_xp_y\le1-1/m$ absorbs $\delta_m$ since $(m-1)\delta_m\le1$ at thirteen and decreases thereafter. For $m\le7$ use $(8/3)(1-1/m)$, including the trivial small rows. At $8\le m\le12$ use $(5/2+1/(6\cdot3^{m-3}))(1-1/m)$. Both are at most $2+H$. Restoring the diagonal and cross terms proves the claim.
