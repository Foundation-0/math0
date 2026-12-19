# Proofs and data conventions

Vertex IDs, array indices and move coordinates start at zero. Wythoff pairs start at one, with the origin separate. JSON numbers are integers. Every file has one compact, key-sorted object per line, with a final LF. The verifier checks the exact inventory and canonical encoding.

## Mex and the product theorem

In `graphs.jsonl`, the pair `(graph,id)` identifies a vertex. All edges point to smaller local IDs. For label $g$, entry `w[r]` must be a legal target of label $r$ for every $0\le r<g$. The checker constructs the entire successor set from the rules. It puts a bit at every reachable label and checks that bit $g$ is absent. These tests force the unique mex by induction on the ID. In particular every P vertex has only N followers and `w[0]` wins at every N vertex. The tables have 2,098 P and 5,515 N vertices.

The base graphs use the following rules.

* A heap of size 0 through 15 can move to any smaller size.
* Kayles uses every occupancy mask on nine pins. Remove one pin or two occupied adjacent pins. Gaps stay in place.
* Grundy's game uses all integer partitions of totals 0 through 14. Split one part into two unequal positive parts. Equal resulting partitions denote the same target. The verifier joins unequal parts to recover predecessors.
* Subtraction includes every nonempty subset of 1 through 6 on heaps 0 through 31. Four additional sets use heaps 0 through 127. They are $\{2,4,7\}$, $\{2,5,7\}$, $\{1,4,10\}$ and $\{2,3,10,13\}$.

A disjunctive move changes exactly one coordinate. For factor sizes $d_i$, the map
$$(v_1,\ldots,v_k)\mapsto\sum_i v_i\prod_{j>i}d_j$$
is bijective by successive division. Changing coordinate $i$ from $v$ to $u$ adds $(u-v)\prod_{j>i}d_j$ to the ID. The checker decodes every ID and checks exact equality of outgoing edge sets under this map. It evaluates mex directly on these edges, then compares each label with the XOR of factor labels.

| Product | Factors |
| --- | --- |
| `nim3` | Three heaps of sizes 0 through 7 |
| `nim4` | Four heaps of sizes 0 through 4 |
| `pair` | Five-pin Kayles and partitions of totals through 5 |
| `mixed` | Heap through 3, three-pin Kayles, partitions through 4 and subtraction by $\{1,3,4\}$ on heaps through 5 |

The XOR identity holds for arbitrary finite impartial DAGs. Induct on the sum of topological ranks. Write $x_i$ for the component labels and $s$ for their XOR. Every move changes one label, since mex excludes the current label from all followers. By induction no follower of the sum has label $s$. For $r<s$, the highest differing bit of $s$ and $r$ is set in $s$, hence in at least one $x_i$. Then $y=x_i\oplus s\oplus r<x_i$. The component witness for $y$ realizes $r$ in the sum. This proves both mex conditions. Choosing the first such component for $r=0$ gives the first reducible heap in Nim.

## Period certificates

For a finite nonempty subtraction set $S$, put $m=\max S$. Each next label after a complete window depends only on its last $m$ entries. The verifier recomputes both length-$m$ windows starting at $n_0$ and $n_0+p$, requires $p>0$ and checks equality. The same recurrence advances equal windows to equal windows, so $g(n+p)=g(n)$ for every $n\ge n_0$. Earlier windows through start $n_0+p-1$ are pairwise distinct. For $S=\{2,3,10,13\}$ the first repeat gives $(n_0,p)=(44,32)$. Existence in general follows from the finite alphabet $0,\ldots,|S|$ and finite window length.

## Wythoff pairs

The producer takes the least unused positive integer $a_n$ and pairs it with $b_n=a_n+n$. For $n>0$ the checker sets $t=2a_n-n$, requires $t\ge 0$ and verifies

$$t^2<5n^2<(t+2)^2.$$

Taking positive roots proves $a_n=\lfloor n\phi\rfloor$ for $\phi=(1+\sqrt{5})/2$. Both stored gaps must equal the corresponding positive differences. The origin is handled separately. No square root approximation enters the proof. For each $k=2,\ldots,256$ the checker reconstructs $F_k$, checks Cassini's identity and applies the same bounds to $F_{k+1}-1$ for even $k$ and $F_{k+1}$ for odd $k$.

The verifier rejects any duplicate coordinate and checks coverage of every integer from 1 through $a_{8192}$. For the general complementarity argument, $b_n=\lfloor n\phi^2\rfloor$. At any positive cutoff $q$, the combined count with multiplicity is
$$\lfloor(q+1)/\phi\rfloor+\lfloor(q+1)/\phi^2\rfloor=q,$$
since the reciprocals sum to one and both arguments are nonintegral. Successive differences give multiplicity one.

No two distinct cold pairs share a coordinate or a difference, so a single-heap or diagonal reduction cannot join them. To reach a cold pair from a sorted position $(x,y)$, set $d=y-x$ and $a_0=b_0=0$. If $x>a_d$, reduce both heaps to $(a_d,b_d)$. If $x<a_d$ and $x>0$, its unique partner is either smaller than $x$ or equal to $x+j$ for $j<d$. Reduce $y$ to that partner. When $x=0<y$, reduce $y$ to zero. Equality $x=a_d$ characterizes the cold pairs.

In `board.jsonl`, row $x$ stores at index $y$ a winning destination or null for a cold position. The checker solves the board using the legal reductions alone, validates every winning move and equates the resulting 99 cold positions to the oriented pairs and origin.

## First rounding errors

Write $p=24$ or $53$, $D=2^{p-1}$ and $C/D$ for the rounded coefficient. Both formats round upward. The checker proves this and the nearest rounding choice by
$$(2C-1-D)^2<5D^2<(2C-D)^2,\qquad D<C<2D.$$
The coefficient numerators are 13,573,053 and 7,286,977,268,806,824 respectively. The stored product numerator `rounded` has denominator $D$. At the claimed failure, the verifier checks the representable lattice, the half-unit error bound and even parity for ties. It compares the floor to the strict quadratic bracket.

The generator searches Fibonacci indices for candidates. To exclude every earlier integer, each `intervals` entry stores $[l,h,e,T]$ for a half-open interval $[l,h)$ where $2^e\le nC/D<2^{e+1}$. The intervals must tile the entire range from 1 up to the candidate, with no gaps. All inputs are representable exactly and the product spacing is $2^e/D$. Since $e<p-1$, every integer boundary has an even lattice index. Rounding to nearest with ties to even therefore gives the following floor, including at a power-of-two boundary.

$$R(n)=\left\lfloor\frac{2nC+2^e}{2D}\right\rfloor.$$

The checker finds a positive Fibonacci ratio $u/v$ with $u^2<uv+v^2$, so $u/v<\phi$. Pointwise,
$$\lfloor nu/v\rfloor\le\lfloor n\phi\rfloor\le R(n).$$
For each interval it requires the lower and upper sums to equal the same stored integer $T$. A strict inequality anywhere would force unequal sums.

The producer obtains $T$ by subtracting the upper Beatty sequence from a triangular sum. The verifier instead sums $\lfloor(ai+b)/m\rfloor$ for $0\le i<N$ by Euclidean division. Removing the whole multiples of $m$ in $a,b$ gives a triangular term and a constant term. With $0\le a,b<m$, write $aN+b=mH+s$. Counting the remaining lattice points by height gives $\sum_{j=0}^{H-1}\lfloor(mj+s)/a\rfloor$. If $H=0$ the sum vanishes. Otherwise the new denominator $a$ is positive and strictly smaller.

## Misère Nim and partisan play

The misère terminal is winning for the player to move. With only unit heaps, odd parity loses. With one heap larger than one, reduce it to zero or one to leave odd parity. With at least two large heaps, a move cannot reach the all-unit regime, and the ordinary zero-XOR criterion applies by induction. The checker enumerates all reductions on ordered triples through size 8 and quadruples through size 5 under both conventions. For each edge, membership in the two winning-move lists differs exactly when the child has no heap larger than one. Moves are pairs of heap index and new size.

Stalk words run from ground to tip. Blue belongs to Left and red to Right. Cutting edge $j$ keeps the prefix of length $j$. The producer gives the initial monochrome run one signed unit per edge, then adds $+2^{-j}$ for blue and $-2^{-j}$ for red, counting $j$ from one at the first color change. Values are reduced pairs $[k,m]$ representing $k/2^m$.

The checker computes options recursively on single stalks and actual ordered sums. Conway simplicity picks the coarsest dyadic grid meeting the open interval between the largest Left and smallest Right values, preferring the integer closest to zero when several are possible. Missing bounds are unbounded. Independent win recursion for each starting player checks the sign rule. A sum move stores the component and cut index.

All words through length nine are paired with their color inverses. Every first cut has a legal mirror reply leaving inverse prefixes, and every such sum is a second-player win. On all ordered pairs of words through length five, direct simplicity agrees with arithmetic addition. For each of the 63 possible shifts the checker compares each pair in increasing order of value before and after translation.

## Native integer kernels

A Nim heap can decrease under XOR with $s\ne0$ exactly when it has the highest set bit of $s$. The scalar search stops at the first match. The vector searches walk heap columns backwards, overwriting each matching lane, so the smallest matching index survives. A separate pass reduces the modified heaps and requires zero. AVX2 flips the sign bit on both comparison operands to implement unsigned order. AVX-512F uses an unsigned mask comparison.

Let $x$ be a mask with bit $j$ set for each reachable value $j<64$. If $x$ is full, the answer for this 64-element universe is 64. Otherwise the mex is the number of trailing zeros of the complement. The scalar kernel handles saturation before counting. AVX2 counts the bits of `x & ~(x + 1)` by nibble lookup. AVX-512F isolates `~x & (x + 1)`, folds its single bit into a 32-bit half and recovers the index by a de Bruijn lookup, adding 32 for an upper-half bit. Zero after isolation denotes saturation. All additions here wrap modulo $2^{64}$.
