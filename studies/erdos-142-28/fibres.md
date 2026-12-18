# How many parity fibres can carry a separating character?

Let $V=\mathbb F_2^5$. Write a subset of $(\mathbb Z/4\mathbb Z)^5$ as $p+2F_p$ over indices $p\in V$, where $F_p\subseteq V$ and each bit is lifted to zero or one. Put

$$
B_p=\{d\in V\setminus\{0\} : F_p\cap(F_p+d)=\varnothing\}.
$$

Call an index separated if some nonzero linear form $v_p$ is one throughout $B_p$. An empty $B_p$ qualifies. This convention is important when $|F_p|>16$.

**Theorem.** In a set with no four distinct terms in arithmetic progression, at most 24 indices are separated. With 24 separated indices the maximum size is **424**, attained with 24 hyperplane fibres. Without the separation hypothesis,

$$
424\le r_4((\mathbb Z/4\mathbb Z)^5)\le450.
$$

In particular the same upper density $450/1024$ holds in every dimension at least five by partition into cosets. For comparison, [Karam's asymptotic result](https://arxiv.org/abs/2612.27199) gives exponential decay with dimension. The finite estimate here does not address the asymptotic formula on integer intervals.

## The reduction

We use [Elsholtz and Pach, Lemma 5.2 and Theorem 3.5](https://arxiv.org/abs/1903.08266) for context. They already gave the fibre criterion and the dimension-four value 128. [Donahue's argument](https://github.com/0thernes/erdos142-z4-4-exact128-hadamard/blob/4a2fc1396add84a07c68af23e4446991467c6341/paper/main.tex) uses compatible hyperplane normals and a rank bound. [The earlier dimension-five calculation](https://github.com/0thernes/erdos142-z4-4-exact128-hadamard/pull/1) gave 476 and the anchored test used below.

For $p\ne q$, at least one of $B_p,B_q$ must contain $p+q$. Indeed, given the first two sites in those fibres, doubling their difference shifts the high bits of each by $p+q$. The shifted sites are the third and fourth terms. Conversely two pairs with this shift give such a progression. A difference of order two would repeat both sites, which is why we require $2d\ne0$.

On separated indices this gives the necessary compatibility condition

$$
v_p(p+q)=1\quad\text{or}\quad v_q(p+q)=1.
$$

Replacing a separated fibre by $\ker v_p$ preserves all its missing differences. The replacement can enlarge a small fibre or shrink a fibre larger than half.

### Two local facts

1. In dimension four, at most 11 nonzero indices $q$ can carry compatible forms with $v_q(q)=1$. For twelve indices the omitted nonzero triple is equivalent to $\{1,2,3\}$ or $\{1,2,4\}$ in binary labelling, according to its rank. Both searches fail and eleven are attainable. Consequently each $p+\ker v_p$ with $p$ separated contains at most 12 separated indices including $p$. Translate by $p$ and restrict the other forms to $\ker v_p$ to see this.

2. For any unseparated fibre of size $a$, write $b=|B_p|$. Then $a\le10$. If $a\ge9$, then $b\le10$. Otherwise $b\le32-a$, with $b\le24$ also at $a=7$. For the last assertion equality $|F_p+F_p|=|F_p|$ for nonempty $F_p$ would make a translate containing zero a subgroup.

To prove the second fact, inconsistency of $v(d)=1$ on the missing directions gives an odd zero-sum subset by binary elimination. A shortest one is minimally dependent, hence has size three or five. A triangle forces at most one site per coset of its two-dimensional span, giving $a\le8$. In the other case choose a basis of the four-dimensional span so the forbidden steps are $1,2,4,8,15$. The two cosets give two independent sets in the Clebsch graph. Enumerating subsets gives 120, 16 and 0 independent sets of sizes 4, 5 and 6. Each independent five-set has self-sumset size at least 11, and the sum of any such five-set and any independent four-set has size at least 11. These two sumsets lie in distinct cosets after restoring the lifts. Thus for $a\ge9$ at least 22 directions including zero occur. Both [subset enumeration](checks.py) and [graph extension](aux_oracle.py) check these small facts.

## The finite classification

For 25 or 24 separated indices classify the seven or eight omissions up to affine equivalence. A translation and a basis change send a maximal affine frame to $0,e_1,\ldots,e_r$ with $3\le r\le5$. The remaining points lie in this span. [The primary program](fibres.py) varies every extra subset and takes the orbit under all choices of ordered frame. [The oracle](normal_oracle.py) instead compares the binary relation spaces after appending a coordinate one. Matching these kernels up to a column permutation gives a linear isomorphism of the column spans preserving the last coordinate, hence an affine equivalence extending to the ambient space.

For each selected $p$ start with all nonzero forms whose affine kernel through $p$ contains at most twelve selected indices. Branch on an index with fewest options. When fixing $v_p$, every other index $q$ with $v_p(p+q)=0$ must retain only forms taking value one on $p+q$. The oracle instead solves an exact cover problem with one mandatory column per index and an optional column per pair, occupied by a row when it fails to separate the pair. No pair can be occupied twice.

| Omissions | Affine types | Types admitting assignments | Assignments per feasible representative |
|---|---:|---:|---|
| 7 | 5 | 0 | none |
| 8 | 8 | 2 | 4096 on $\{0,\ldots,7\}$ and 512 on $\{0,\ldots,6,8\}$ |

Larger families restrict to 25 indices. For a 24-index assignment, no selected fibre can exceed 16. Otherwise every form works there, whereas averaging its kernel over all nonzero forms gives $1+23\cdot15/31>12$ selected indices.

For an omitted index $q$ form the compulsory missing set

$$
C_q=\{p+q : p\text{ selected},\ v_p(p+q)=0\}.
$$

Each $C_q$ contains a triangle in every assignment above, so every remaining fibre has size at most eight. To test if $d$ must occur in a fibre of size at least five, translate five sites to include zero and test whether four more can be chosen avoiding all differences in $C_q\cup\{d\}$. Join two omitted indices if their mutual direction must occur at both. The check finds an edge in every triple. Independently the oracle intersects difference sets of admissible five-sets and finds a clique on seven indices. Thus at most two remaining fibres exceed four, and

$$
24\cdot16+2\cdot8+6\cdot4=424.
$$

The function `build` in [fibres.py](fibres.py) gives the matching set explicitly. The oracle checks a second construction. All counts here concern assignments on representatives, without multiplying by orbit sizes.

## Charging missing directions

At most one fibre exceeds 16 since two such fibres would realise every difference. Denote its presence by $g\in\{0,1\}$ and count the other separated indices by $h$. If $g=1$ translate that exceptional index to zero. Then all $h$ forms are anchored, $v_p(p)=1$, and $h\le21$. Indeed, retain 22 if possible. Every linear hyperplane contains at most 11 of these by restriction. Thus among the nine omitted nonzero vectors each linear form has weight $w\le5$. Over all 32 forms,

$$
\sum w=144,\qquad \sum w^2=9\cdot16+9\cdot8\cdot8=720,
$$

by pairwise independence on distinct nonzero vectors. Hence $\sum w(5-w)=0$, impossible as five does not divide 144.

When $g=1,h=21$, the forms are distinct and the dual configuration is anchored too. Indeed its forms are evaluation at the original indices, and compatibility in anchored coordinates says $v_p(q)v_q(p)=0$. For any remaining index $q$, at most 11 selected forms vanish at $q$ by the same restriction. Thus at least ten forms take value one at $q$, forcing distinct missing directions $p+q$ there. The exceptional fibre also forces $q$ itself. By the local facts all ten remaining fibres have size at most eight, giving $32+21\cdot16+10\cdot8=448$.

We can now assume $h+3g\le23$ by the 424 estimate. Credit a separated ordinary index with all 16 directions on which its form equals one. Credit the exceptional index with zero and each unseparated one with $b$ actual missing directions. The total credit $C$ covers all $\binom{32}2=496$ pairs. For an unseparated index $7a+b\le80$ by the local facts. The corresponding bounds for the two other types are 128 and 224. Thus for total size $S$,

$$
7S+C\le2560+48(h+3g).
$$

If $h+3g\le22$ this already gives $S\le445$. At equality $h+3g=23$, count duplicate credits. On the $h$ ordinary separated indices put $M_{pq}=1+v_p(p+q)$ over $\mathbb F_2$. It has rank at most $6-g$ by affine evaluation, using the anchored form when $g=1$. If $W$ is the adjacency matrix of doubly credited pairs on these indices then

$$
W=J+I+M+M^\top,
$$

where $J$ is all ones. Every edge contributes rank at most two, so the number of duplicates is at least $\lceil(h-1-2(6-g))/2\rceil=5$ for either choice of $g$. The gross budget is $2560+48\cdot23=3664$, giving $S\le451$.

To finish, with all ordinary separated fibres at 16, the exceptional one at 32 when present, and all unseparated fibres at ten, the total is $458+4g$ and the credit ceiling is $458-28g$. Each two-site loss from ten to eight buys at most 14 additional credits. A one-site loss buys none, and at three sites the same ceiling of 14 holds. Larger losses buy at most 21. To reach size at least 451 one may lose at most $7+4g$ sites. This buys at most $42+28g$ credits because a loss of $l$ buys at most $14\lfloor l/2\rfloor$. That gives only 500, contradicting the required 501. The integer relaxation itself attains 450 with 23 ordinary separated, five size-ten and four size-eight fibres. This last profile certifies sharpness only for the relaxation.
