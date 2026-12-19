# Four comparisons rule out 63 coprime adjacencies

**EXACT.** For squarefree integers with eight prime factors the maximum in [Erdős #1100](https://www.erdosproblems.com/1100) is 62. One example is

$$
87\,199\,022\,572\,422\,827
=11\cdot19\cdot47\cdot61\cdot131\cdot353\cdot1613\cdot1951.
$$

In a relaxation of the subset order problem there are 128 candidates with score at least 63. All score exactly 63. All require the same four strict inequalities. If $w(A)$ is the sum on the bits of the integer mask $A$, their contradiction is

$$
0 < [w(18)-w(33)]+[w(136)-w(19)]+[w(81)-w(134)]+[w(39)-w(88)]=0.
$$

Each atom occurs with the same multiplicity on both sides. These four unit multipliers are one Farkas certificate for the entire list.

## The count to be proved

For distinct primes in increasing order put $w_i=\log p_i$, starting at bit zero. Sort all masks by $w(A)$. Unique factorisation makes this order strict and its disjoint consecutive pairs are precisely the coprime consecutive divisor pairs. Permuting atoms preserves the score, so it suffices to consider strictly increasing positive coordinates.

Complementation reverses the order. The central edge is disjoint and above it two entries both have sum greater than half the total. Thus the score is one plus the number of disjoint steps among the first half of the masks. A comparison between $A$ and $B$ has normal $\mathbf1_B-\mathbf1_A$. Cancelling their common bits, or adjoining any common subset of unused bits, leaves the normal unchanged.

[farilyaz's draft](https://github.com/1337isnot1337/solved-conjectures/pull/1324) gives the first seven values, the examples through seven replayed here and an eight-prime example with 61. That census cuts the arrangement into realisable chambers. We allow extra orders at each step and defer the linear feasibility question. This distinction accounts for the different counts below. For instance the draft counts 214,580,603 chambers at seven. The related [eight-atom example with 35 facets](https://github.com/1337isnot1337/solved-conjectures/blob/394c5374087e9a33b3a3d2524955c0327978faab/results/searles-counterexample/PROOF.md) also uses comparison normals. Here an edge counts even when it cannot be flipped.

| Atoms | Completed orders in the relaxation | Maximum | Integer attaining it |
|---:|---:|---:|---:|
| 1 | 1 | 1 | 2 |
| 2 | 1 | 2 | 6 |
| 3 | 2 | 4 | 30 |
| 4 | 14 | 7 | 210 |
| 5 | 546 | 13 | 14630 |
| 6 | 173588 | 22 | 4405245 |
| 7 | 618686010 | 38 | 58976615394895 |

## Why the search includes every strict order

[The search](chambers.cpp) starts with the empty mask followed by the first singleton. Let $a_0,\ldots,a_{N-1}$ be an old order and add a new largest coordinate $t$. Write $X_i=a_i$ and $Y_j=a_j\cup\{t\}$, using $t$ also as the name of its atom. These two lists have to be merged in order. At prefix length $s=i+j$ there are only two possible next entries, $X_i,Y_j$. Stop at length $N$ and complete by reverse complementation. On any realisable path the completion is forced.

Let $b_i$ count the shifted entries before $X_i$ in the full merge. Then $0\le b_i\le i$ since $X_i<Y_i$. Up through the position of the old largest singleton, $b_i=0$. Maintain inclusive bounds on $b_i$, initially just these. If $j$ already exceeds the upper bound, the prefix is impossible. Taking $X_i$ requires $b_i=j$. Taking $Y_j$ requires $b_i>j$.

* If $a_i,a_j$ intersect, cancel their common bits. Both reduced entries have already appeared, since each proper subset precedes its superset in its own list. Their positions decide the next step.
* Otherwise try both permitted steps. For every nonempty subset $z$ of unused old atoms let $p,q$ be the old ranks of $a_i\cup z,a_j\cup z$. Choosing $X_i$ implies $b_p\le q$. Choosing $Y_j$ implies $b_p\ge q+1$. Intersect these bounds and abandon an empty intersection. The code omits updates with $p+q\ge N$ and undoes each update on return.

Every update uses a necessary condition. Omitting some can only enlarge the search. Even on extra paths the emitted prefix is closed under taking subsets. The component lists respect inclusion inductively and $b_i\le i$ keeps each mask before its translate. The reflected half respects inclusion by complementation. Indeed the old indices used in the two lists are initial intervals of lengths $i,j$ with $i+j=N$, so their reflections fill exactly the missing suffixes. This also justifies the position lookups. Induction on the number of atoms proves coverage.

## A potential on prefixes at eight

At $N=128$ only a score of 63 or more needs attention. Forget the comparison history temporarily. Retain $s,j$ and whether the last entry was old or shifted. This gives a longest path problem on an acyclic graph. The following upper bound on $j$ cuts the graph further.

Write $h$ for the old largest atom and start with $c_0=0$. At step $s$ set $j=c_{s-1}$. Keep $c_s=j$ unless all three conditions hold, in which case set $c_s=j+1$.

1. $j<63$.
2. $2(j+1)\le s$.
3. Either $h\in a_j$ or the old rank of $a_j\cup\{h\}$ is less than $s-j-1$.

Indeed, to exceed the previous cap the step must take $Y_j$. It comes after $X_j$, and after the old mask with $h$ adjoined when that is possible, since $h<t$. Also 64 shifted entries by step 128 would put $Y_{63}$ before $X_{64}$. But adjoining any missing atom to $a_{63}$ shows that the next old gap is at most $h<t$. This proves the cap by induction.

Let $P_X,P_Y$ be the maximum remaining scores in the relaxed graph including the central edge. Write $D(u,v)=\mathbf1\{u\cap v=\varnothing\}$, $i=s-j$, $x=P_X(s+1,j)$ and $y=P_Y(s+1,j+1)$. Both terminal values at $s=128$ are one. The recurrence is

$$
\begin{aligned}
P_X(s,j)&=\max\{x+D(a_{i-1},a_i),\ y+D(a_{i-1},a_j)\},\\
P_Y(s,j)&=\max\{x+D(a_{j-1},a_i),\ y\}.
\end{aligned}
$$

The second line is needed only for $j>0$. If $j+1>c_{s+1}$ use zero for $y$. This forbidden choice then gives at most one, dominated by the old choice. Two shifted entries always intersect. These maxima are feasible dual potentials since every edge reward is at most the potential drop. Summing along any continuation proves the pruning rule. Drop a branch when its score so far plus the potential falls below 63, or a comparison fails.

The optional vector implementation evaluates the same recurrence with one unsigned byte per $j$. Values are bounded by $129-s\le128$ for $s\ge1$. The shifted lane is masked before use and the last lane never requests a successor past 63. The vector build compares the scalar and vector tables only on the first seven-atom order each thread completes, so that audit is a spot check. A full run with `verify.py --full --scalar` uses the scalar recurrence at every seven-atom order, and checks the resulting complete census and leaf list against the same certificate. That scalar run is the replay to cite for the exhaustion. The vector build is a faster check of the same search.

## Exhaustion and verification

Of the 618,686,010 inputs, 29,266,047 pass the initial potential bound. The eight-atom recursion visits 17,468,655,344 prefixes including the 128 leaves. Each leaf is encoded by the first 128 masks as hexadecimal bytes in [the certificate](certificate.json). At zero-based offsets $15,33,61,83$ the consecutive entries give the four differences above. [The verifier](verify.py) checks every permutation, score and normal sum. A [second check](independent.py) multiplies prime labels on both sides of the comparisons. The whole search is needed to certify that the list exhausts the relaxation. The full scalar and AVX-512 enumerations agree byte for byte, including the seven-atom census, the prefix count and all 128 refuted orders. The transcript SHA-256 is `e20341371b31ac4d33430f172422647cd3fd2952b3126f8c4fb6ed4158396f40`.

The eight-prime example supplies the opposite inequality by sorting all 256 divisors. [Independent simplex cuts](independent_orders.py) also give 1, 1, 2, 14 and 516 realisable chambers through five atoms. These checks use integer arithmetic throughout.
