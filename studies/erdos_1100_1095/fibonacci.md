# Five extra coordinates for coprime divisor pairs

**EXACT for this family.** For every $k=m+5$ with $m\ge2$, a squarefree integer with $k$ prime factors has exactly

$$
D_m=18F_m+16F_{m-1}+m-4-3(-1)^m
$$

coprime consecutive divisor pairs. Here $F_0=0$ and $F_1=1$. Thus the squarefree maximum $G(k)$ in [Erdős #1100](https://www.erdosproblems.com/1100) satisfies

$$
\liminf_{k\to\infty}\frac{G(k)}{F_k}
\ge \frac{18\varphi+16}{8\varphi+5},
\qquad \varphi=\frac{1+\sqrt5}{2}.
$$

[Yi Yu](https://doi.org/10.5281/zenodo.24730631) obtained $2F_k+k-3$ by adding two coordinates to a binary order. The gain here is $2F_m+6F_{m-1}-6-3(-1)^m$, positive for $k\ge8$. The exponential base of both constructions is $\varphi$. [farilyaz's residue constructions](https://github.com/1337isnot1337/solved-conjectures/pull/1324) also have this base and yield larger counts at some finite sizes. **OPEN_ASYMPTOTIC** applies to the unrestricted squarefree maximum.

## A repeated comparison

In Yu's argument a binary shift by roughly one third of the range produces a Fibonacci number of disjoint pairs. How many times can the same shift occur between consecutive entries? Two extra coordinates can carry the same primary coefficient if a smaller secondary term distinguishes them. We use that freedom twice. It gives twelve copies of the most productive shift in the interiors of the columns, up to a bounded endpoint correction.

Set $s=(-1)^m$, $r=(2^m-s)/3$ and $M=2^m-1=3r+s-1$. Take the $m$ integers $64\cdot 2^i$ for $0\le i<m$ and five more integers $64r a_i+s b_i$ with

$$
a=(2,2,1,4,4),\qquad b=(18,5,10,16,12).
$$

For a subset $J$ of the five indices let $A_J,B_J$ be the corresponding sums of $a,b$. The remaining $m$ choices give a binary mask $0\le u\le M$. Its entry in layer $J$ is

$$
64x+sB_J,\qquad x=u+rA_J.
$$

Call $x$ the column. The $A_J$ fill $0,\ldots,13$. The $B_J$ lie between 0 and 61, with just two repeated values, 28 and 33, each on layers whose $A_J$ differ by five. Such layers cannot coexist in a column because $5r>M$. Hence all entries are distinct. Read the entire list in reverse when $s=-1$. The columns now advance by $s$ and each is read in increasing order of $B_J$. Every column from 0 to $13r+M$ occurs.

The integer order suffices. For each coordinate $w$ choose a prime strictly between $2^{(k+1)w}$ and $2^{(k+1)w+1}$ by Bertrand's postulate. These intervals are disjoint. The total base-two logarithmic perturbation in any signed comparison has absolute value less than $k$, so the order survives. Two divisors are coprime precisely when their masks are disjoint in both parts.

## Binary counts

Let $R_m(d)$ count $0\le z,z+d\le M$ with disjoint binary supports. As in Yu's proof, conditioning on the two low bits gives

$$
R_m(2t)=R_{m-1}(t),\qquad
R_m(2t+1)=R_{m-1}(t)+R_{m-1}(t+1).
$$

For $r_j=(2^j-(-1)^j)/3$, the pair of counts at $r_j,r_j+(-1)^j$ starts at $(1,1)$ for $j=1$. Since $r_j=2r_{j-1}-(-1)^j$, each step takes $(x,y)$ to $(x+y,x)$. In each row the second shift is the first plus $s$.

| Shift | Count | Shift | Count |
|---|---|---|---|
| $r$ | $F_{m+1}$ | $r+s$ | $F_m$ |
| $2r$ | $F_{m-1}$ | $2r+s$ | $F_m$ |

Indeed $2r+s=2^{m-1}+r_{m-1}$. The leading bit must occur in the larger mask and removing it gives $R_{m-1}(r_{m-1})$. Likewise $R_m(2r)=R_{m-1}(r)$ and $r=2^{m-2}+r_{m-2}$ for $m\ge3$. The case $m=2$ is immediate.

## Interior columns

Suppose $m\ge5$. Write $x=jr+z$ with $0\le z<r$. For $1\le z\le r-2$ the list of layers depends only on $j$. It consists of the $J$ with $h=j-A_J\in\{0,1,2\}$ and the mask is $hr+z$. Here $0\le j\le15$.

Read each such list cyclically, interpreting the last-to-first step as a move from $z$ to $z+s$ when both columns are interior. Drop pairs whose layers intersect. Equal offsets within a column give identical positive masks. Distinct positive offsets give mask sum greater than $M$, precluding disjointness even across columns. In the remaining pairs of unequal offsets one is zero. On every surviving last-to-first step of this type, zero comes first.

Write $I_h$ for the number of within-column pairs of offsets $0,h$ in either order and $C_h$ for the number of last-to-first steps of offsets $0,h$, after the exclusions above. These are multiplicities per list, before testing binary masks.

| $j$ | $I_1$ | $I_2$ | $C_1$ | $C_2$ |
|---|---:|---:|---:|---:|
| 1 | 1 | 0 | 1 | 0 |
| 2 | 2 | 1 | 0 | 1 |
| 3 | 1 | 0 | 1 | 0 |
| 4 | 2 | 2 | 0 | 0 |
| 5 | 3 | 0 | 1 | 0 |
| 6 | 2 | 1 | 0 | 1 |
| 7 | 1 | 0 | 1 | 0 |
| All other lists | 0 | 0 | 0 | 0 |
| **Total** | **12** | **4** | **4** | **2** |

For example at $j=2$ the layers in order are the empty set and the singletons $2,3,1$ using one-based indices. Their offsets are $2,0,1,0$. The same enumeration over the 32 layers gives the table and finds just one last-to-first step of equal offsets with disjoint layers, at $j=0$. Its masks are consecutive integers in $[1,r-2]$, disjoint exactly when the larger is a power of two. This gives $m-2$ steps because $2^{m-2}\le r-2<2^{m-1}$.

## Why the correction only sees parity

Temporarily count each $I_h$ by $R_m(hr)$ and each $C_h$ by $R_m(hr+s)$. The resulting sum is

$$
12F_{m+1}+4F_{m-1}+6F_m=18F_m+16F_{m-1}.
$$

Two corrections remain in addition to $m-2$.

1. Remove binary pairs in this sum that fail the interior restrictions. For $d=hr+\delta$ with $\delta=0$ or $s$, disjointness gives $2z+d\le M$. Thus $z\le r$ and $z+\delta\le r$. If either lies outside $[1,r-2]$, the two masks are of the form $tr+e$ with $0\le t\le3$ and $-2\le e\le1$.
2. Add actual adjacencies incident to a column with $z=0$ or $z=r-1$. All masks involved again have that form because the neighbouring residues are $1,r-2,0,r-1$. Whether a layer is present is exactly the test $0\le tr+e\le M$. The column range ends at $16r$ for even $m$ and $16r-2$ for odd $m$.

Both corrections depend only on parity. In the first, the rejected starting positions are among $0,1,r-2,r-1,r$, so the same finite tests apply within each parity. In the second, for each $j$ the boundary columns and their neighbours occur in the same order within each parity. For either test, validity in $[0,M]$ follows by comparing $tr+e$ with $0,3r+s-1$. To see disjointness is fixed as well, split a valid mask into its last three bits and its prefix of length $m-3$. For $t=1,2$, the low three bits of $tr$ represent respectively $5,2$ for even $m$ and $3,6$ for odd $m$. Adding $e$ never carries or borrows across this split. The prefixes are the first $m-3$ binary digits of $1/3,2/3$ respectively, hence alternate starting with 0 and 1. For $t=0,3$ the valid masks have prefixes of all zeros and all ones respectively, and the low bits depend only on $s,e$. With at least two prefix bits, intersection of any two prefixes is therefore decided by their first two bits.

It follows that $D_m-18F_m-16F_{m-1}-m$ is constant within each parity for $m\ge5$. To fix the two constants it suffices to sort the subset sums at $m=5,6$. [The integer replay](fibonacci.py) also checks the three smaller cases.

| $m$ | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|
| $D_m$ | 29 | 54 | 83 | 142 | 223 |
| Residual | −7 | −1 | −7 | −1 | −7 |

This gives the stated formula. Since $F_{m+5}=8F_m+5F_{m-1}$, division by $F_{m+5}$ gives the lower bound on the limit inferior.
