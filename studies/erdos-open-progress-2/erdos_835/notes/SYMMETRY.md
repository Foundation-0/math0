# Ground-set symmetry of a 17-colouring at $k=16$

**Proposition.** Suppose a colouring exists at $k=16$, and let $G$ be the group of point permutations $g$ for which there is a single palette permutation $\sigma_g$ with $c(gB)=\sigma_g(c(B))$ for **all** blocks $B$. Then $G$ acts faithfully on the 17 colours and $|G|\in\{1,3,5,7,15,17,21\}$; a group of order 21 cannot be cyclic. If the colours form a single $G$-orbit, $G$ is cyclic of order 17.

These are necessary conditions, not a list of realised groups. The proposition concerns symmetries of a whole partition. Complementation is not a point permutation, and the automorphism group of one constituent Steiner system is a different object; [post 9122](https://www.erdosproblems.com/forum/thread/835#post-9122) studies the latter. Every colour occurs, so $g\mapsto\sigma_g$ is an action. Write $G_0$ for its kernel. The count $d_i(U)$ of colour-$i$ blocks through $U$ is independent of $i$ for $|U|<k$ ([REDUCTIONS.md](REDUCTIONS.md)).

## 1. The colour-fixing kernel, for general $k$

**Lemma.** If $g\in G_0$ has prime order $q$, then $g$ moves every point, $q\mid k$, and $k/q\equiv-1\pmod q$.

*Proof.* Let $g$ have $a>0$ cycles of length $q$ and $f=2k-qa$ fixed points. The numbers of moved points that a $k$-set can contain fill the interval $[\max(0,k-f),\min(k,qa)]$. If $f>0$ this interval has length $\min(k,qa,f)>0$, so it contains a count not divisible by $q$. If $f=0$ and $q\nmid k$, the count $k$ itself works. In either case take as many whole cycles as possible, then a nonempty proper consecutive segment of one more cycle, and fill with fixed points. This $B$ and $gB$ meet in exactly $k-1$ points, so they cannot share a colour, contradicting $g\in G_0$. Hence $f=0$ and $k=qm$.

Now $g$ has $2m$ cycles. Let $U$ be a union of $m-1$ of them. Exactly $m+1$ invariant $k$-sets contain $U$, one for each further cycle. In any one colour the non-invariant extensions of $U$ fall into $g$-orbits of length $q$, so the number of invariant extensions of each colour is congruent to the common value $d_i(U)$ modulo $q$. There are $qm+1\equiv1\pmod q$ colours, and summing shows the common residue is $m+1\bmod q$. If it is nonzero, each of the $qm+1$ colours needs one of only $m+1$ invariant extensions, which is impossible. $\square$

At $k=16$ the only prime divisor of $k$ is 2, and $16/2=8\not\equiv-1\pmod 2$. By Cauchy's theorem $G_0=1$. More generally the kernel is trivial whenever every prime divisor of $k$ divides it at least twice.

## 2. No involutions at $k=16$

This is the $k=16$ case of the involution obstruction of [Yi Yu (December 2026)](https://doi.org/10.5281/zenodo.24702045). The argument is included so that the order bound does not rest on a citation.

Suppose an involution interchanges $a$ point pairs and fixes $f=32-2a$ points. For an invariant 15-set $T$, the bijection $x\mapsto c(T\cup\{x\})$ from the 17 outside points to the palette is equivariant, so the colour action has exactly as many transpositions as $g$ has outside $T$.

- If $f\ge4$, put $j=\min(a,7)$. Invariant 15-sets containing $j$ pairs and containing $j-1$ pairs both exist, using $15-2j$ and $17-2j$ fixed points. They force two different numbers of transposed colour pairs.
- If $f=2$, call the fixed points $u,v$. A 15-set made of seven pairs and $u$ leaves exactly one fixed colour $i$, and every invariant 16-set has that colour. A set consisting of $u$ and one point from each of the 15 pairs cannot have colour $i$: applying the involution and then complementing replaces only $u$ by $v$, giving an adjacent block of the same colour (complement closure). Yet inclusion-exclusion counts a positive number of such sets of colour $i$. Start with sets containing $u$ and avoiding $v$ and exclude full pairs. For $j\le6$ prescribed full pairs the count before signs is $1/17$ of the all-colour count, by the formula for $d_i$. For $j=7$ the count of colour $i$ is zero, since the unique completion of the 15 prescribed points is $v$, while the all-colour count is 16. Larger $j$ contribute nothing. Hence 17 times the desired count is $2^{15}+16\binom{15}{7}=135{,}728>0$, a contradiction.
- If $f=0$, let $T_i$ count colour-$i$ transversals of the 16 pairs and $U_i$ count colour-$i$ unions of eight pairs. Inclusion-exclusion over full pairs shows $T_i-U_i$ is independent of $i$: the eight-pair term has positive sign and all lower terms are balanced. Its value is $(2^{16}-\binom{16}{8})/17=3098>0$. So every colour occurs on a transversal, which the involution sends to its complement. The involution therefore fixes every colour, contrary to Section 1.

Consequently $|G|$ is odd.

## 3. Odd prime cycle types

For an element of prime order $q$ let $a$ be the number of $q$-cycles on points and $b$ the number on colours. Whenever $j$ point cycles fit in an invariant 15-set, that is $0\le 15-qj\le 32-qa$, the equivariant bijection outside the set forces $b=a-j$. With $1\le a\le\lfloor32/q\rfloor$ and $0\le b\le\lfloor17/q\rfloor$, the complete table of survivors is below. [`symmetry_sieve.py`](../checks/symmetry_sieve.py) and the Lean theorem `sieve_table` reproduce it.

| $q$ | $a$ | fixed points | $b$ | fixed colours | further test |
|---:|---:|---:|---:|---:|---|
| 3 | 10 | 2 | 5 | 2 | survives |
| 5 | 6 | 2 | 3 | 2 | survives |
| 7 | 4 | 4 | 2 | 3 | survives |
| 11 | 2 | 10 | 1 | 6 | odd slice |
| 13 | 2 | 6 | 1 | 4 | odd slice |
| 17 | 1 | 15 | 1 | 0 | survives |
| 19, 23, 29, 31 | 1 | $32-q$ | 0 | 17 | trivial kernel |

The last row is Section 1 (also [post 9219](https://www.erdosproblems.com/forum/thread/835#post-9219)). For 11 and 13, take one whole moving cycle and adjoin $r=16-q$ of the $2r$ fixed points. These 16-sets are invariant, so only the $r+1$ fixed colours are available, and they would properly colour $J(2r,r)$ with $r+1$ colours for $r=5$ or $3$. Fix $r-2$ points of that slice. The remaining two points of a block are an edge of $K_{r+2}$, and at each vertex the $r+1$ incident edges have distinct colours, so each colour is a perfect matching on an odd number $r+2$ of vertices. That is impossible.

## 4. From cycle types to the order bound

Write $s_q$ for the number of points moved by an element of order $q$: $30,30,28,17$ for $q=3,5,7,17$. In no case does $q^2$ divide $s_q$, and this excludes subgroups of order $q^2$. In the cyclic case the $q$-th power of a generator moves only the points in $q^2$-cycles, a multiple of $q^2$. In the elementary abelian case every nonidentity element fixes $32-s_q$ points and Burnside's orbit count would be $(32-s_q)+s_q/q^2$, not an integer. By the structure of finite $q$-groups, $|G|$ divides $3\cdot5\cdot7\cdot17$.

If commuting elements have distinct prime orders $q,q'$, the points moved by both lie in orbits of size $qq'$ of their product. The support sizes show that 5 and 7 cannot commute ($35>32$ while their supports overlap), nor can 17 commute with 3, 5 or 7 (the common support has between 13 and 17 points, positive but below $3\cdot17$), nor can 3 and 7 (common support between 26 and 28, no multiple of 21).

If $P$ has order 17, its normaliser centralises it because $|\mathrm{Aut}(C_{17})|=16$ and $G$ is odd. By the commuting obstruction the normaliser is $P$. The number of Sylow 17-subgroups is then $|G|/17$, which divides 105 and is $1\bmod17$, so it is 1 or 35. If it is 35 then $|G|=595$, the number of Sylow 7-subgroups is 1 or 85, and 85 is too many: the 35 subgroups of order 17 already use 560 nonidentity elements. A normal Sylow 7-subgroup would be centralised by a 5-element since $5\nmid6$, which is excluded. So $|G|=17$ whenever 17 divides $|G|$.

Without 17, an order divisible by 5 and 7 is 35 or 105. In order 35 the Sylow 7-subgroup is normal. In order 105 the Sylow counts for 7 and 5 are 1 or 15 and 1 or 21, and both cannot be large because $15\cdot6+21\cdot4>104$. Either normal subgroup forces commuting 5- and 7-elements. The remaining orders are $1,3,5,7,15,21$, and order 21 must be non-abelian by the 3–7 obstruction.

For a ground group of order at most 21 there are at least $\lceil\binom{32}{16}/21\rceil=28{,}622{,}876$ block orbits, or $14{,}311{,}438$ if complementation is also allowed. These count orbit representatives; they are not lower bounds on the cost of every algorithm and not an obstruction to existence.

## Consequences for symmetric constructions

At $k=16$ no partition into 17 unions of orbits of the same nontrivial point group can have every colour fixed. If the colours form one orbit under a ground group, only the cyclic order-17 action with one 17-cycle and 15 fixed points survives. That action is the one used in [CONSTRUCTIONS.md](CONSTRUCTIONS.md).
