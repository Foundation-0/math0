# How many colours does a damaged pentagon save?

Take a five-cycle of nonempty independent sets $A,B,C,D,E$ of sizes $a,b,c,d,e$. Put in all edges on $BC,DE,EA$, any two bipartite graphs $P,Q$ on $AB,DC$ respectively, and no other edges. Write $p=|P|,q=|Q|$ for their edge counts. The choices on the two links can be independent.

**Theorem 1.** For maximum degree $\Delta$ and $t=\lfloor\Delta/2\rfloor$,

$$
\chi_f(L(G)^2)\le \chi'_s(G)\le \Delta^2+t^2.
$$

Equality at the upper end, for either index, holds precisely when the five parts contain a complete pentagon of cyclic sizes $(\Delta-t,\Delta-t,t,t,t)$ up to rotation. Even giving each edge of $P,Q$ a private colour suffices.

**Theorem 2.** If the missing edges on each of the two links have maximum degree at most two, the integral index exceeds the fractional one by

$$
\frac12 \sum_{F\in\{\text{first deletion graph},\ \text{second deletion graph}\}}
\#\{\text{components of } F\text{ isomorphic to } C_{2n},\ n\ge5\text{ odd}\}.
$$

Count both links with multiplicity. The formulae below also give the two indices separately. Taking all five sizes equal to $5k$ and removing $k$ disjoint ten-cycles on just one link gives gap $k/2$ at degree $10k$. Increasing $d$ by one gives the same gap at degree $10k+1$. Thus even rounding up the fractional answer can miss arbitrarily many colours.

## Compressing the exterior

Two edges are compatible if they can share a colour, so they are disjoint and there is no edge across their endpoints. A colour class is a clique of compatible edges. A fractional colouring covers each edge to extent at least one by such classes at minimum total cost. Its dual assigns nonnegative prices to edges with sum at most one on each class.

All edges of $P$ conflict with every edge outside $P$ by completeness of $EA$ and $BC$. The same holds for $Q$. Among the remaining edges, the only possible compatible pairs have one edge in $BC$ and one in $EA$ or $DE$. A pair $bc,ea$ in this notation is compatible exactly when $ab$ is missing, and $bc,de$ exactly when $dc$ is missing.

The exterior compatibility graph is bipartite. A maximum matching saves one colour per pair, so by König's theorem the colour cost is the maximum size of an independent set there. Pricing that set at one certifies the fractional answer as well. Project the selected edges in $EA,BC,DE$ to $X\subseteq A$, $Y\subseteq B$, $Z\subseteq C$, $W\subseteq D$. We may fill out all of $EX,YZ,WE$ precisely under the two conditions

$$
X\times Y\subseteq P,\qquad W\times Z\subseteq Q.
$$

Empty sets are allowed. With lower-case letters for sizes, the common exterior cost is therefore

$$
R=\max\{ e(x+w)+yz\}.
$$

For either index the full answer is $R$ plus the two corresponding internal indices. Put $M=p+q+R$. For fixed $a,b,c,d$ the choices on the exterior compare affine functions of $e$. Their switches have exact equations $e\,\Delta(x+w)=-\Delta(yz)$, where here $\Delta(\cdot)$ denotes a difference between choices. No search at approximate breakpoints is needed.

## The parity bound and its equality cases

Fix a maximiser for $R$. Write $s=\Delta-e$, $\ell=\Delta-b$, $r=\Delta-c$. Degree bounds give

$$
a+d\le\Delta,\quad p\le\min(as,br),\quad q\le\min(ds,c\ell).
$$

In particular $M\le\Delta^2+yz$, so assume $yz\ge t^2$ (and hence $y,z>0$) to study the only remaining cases. We will use $u(\Delta-2u)\le\Delta^2/8<t^2$ for $\Delta\ge4$, and check the two smaller degrees where needed.

If $x=w=0$, then $M\le br+c\ell+bc=\Delta^2-\ell r$. If just $x=0$, then $w\le\ell$, $z\le s$, so, writing $h=c+e-\Delta$ and $h_+=\max(h,0)$,

$$
M\le br+c\ell+e\ell+b\min(c,s)=\Delta^2+\ell h-bh_+.
$$

With $x=0$ the first estimate $M\le\Delta^2+yz$ is strict since $a>0$ and $e>0$. So only $yz>t^2$ matters here. A positive correction requires $h>0$ and $b<\Delta/2$. Then $b\le t$ and $e\le b$, since otherwise $yz\le b(\Delta-b-1)\le t^2$. Hence the correction is at most $(\Delta-2b)b$, strictly below $t^2$ for $\Delta\ge4$. For $\Delta=2$ no such $b$ exists. For $\Delta=3$ we must have $b=e=1$, $c=3$, so $p=0$ and $M\le ds+ed+bs\le8$. The case of just $w=0$ follows by reflection.

If $x,w>0$, then $y,z\le s$ and $x\le r,w\le\ell$, in particular $\ell\ge1$. Reflect if needed to arrange $b\ge c$. Suppose first $e\le t$. We have $c\ge e$, since $(e-1)(\Delta-e)<t^2$. Now

$$
M-\Delta^2\le e^2-(\ell-e)(r-e)-
\big[bc-\min(b,s)\min(c,s)\big].
$$

For $\ell\ge e$ this is at most $e^2$. Equality with $t^2$ requires $e=t,\ell=e$ and $x=r,w=\ell,y=b,z=c$. Thus $b=\Delta-t,d\ge t,a\ge\Delta-c$ and $t\le c\le b$. Hence $c\in\{t,\Delta-t\}$ and the sets themselves give sizes $(\Delta-c,\Delta-t,c,t,t)$ as required.

For $\ell<e$ the bracket is at least $c(e-\ell)$, so the correction is at most

$$
e^2+(e-\ell)(\Delta-e-2c)\le\max(e^2,e(\Delta-2e)).
$$

It is strictly below $t^2$ for $e<t$ and also for $e=t$ when $\Delta\ge4$, since then $\Delta-3t<0$. For $\Delta=2,3$ the condition $1\le\ell<e\le t$ is impossible.

Finally if $x,w>0$ and $e>t$, then $s\le t$ and $yz\ge t^2$ forces $y=z=s=t$, $\Delta=2t+1$. Equality in $M\le\Delta^2+yz$ requires $x=a,w=d,a+d=\Delta$. Because $x\le r\le t+1$ and $w\le\ell\le t+1$, the two sizes are $t,t+1$ in some order. This gives the pentagon with $E$ one of its larger parts.

Conversely all edges of a complete pentagon conflict pairwise and its stated sizes give $\Delta^2+t^2$ edges. These prices of one on the pentagon alone certify both lower bounds.

## The internal cost of a link

Work on one link. Index the components of the bipartite graph of holes by $i$, including isolated vertices. Their shore sizes are $a_i,b_i$. A retained cell $(u,v)$ can pair with $(u',v')$ exactly when the two crossed cells are holes. This is the compatibility decomposition of [Lu and Feng, Theorem 2.3](https://arxiv.org/pdf/2612.09046#page=3). Internal cells of a component can only pair internally. For two different components the two opposite rectangles form a bipartite compatibility graph with no other neighbours.

Start with a private colour per retained cell. For each $i<j$ subtract
$\min(a_i b_j,a_j b_i)$ for either index. To see why the smaller rectangle is saturated, put a distribution on the holes of each component with uniform marginals on either shore. For paths of even order and for cycles, sample uniformly from a fixed perfect matching. On a path of odd order at least three with vertices $A_0,B_0,A_1,\ldots,B_{n-1},A_n$ use numerators $n-i,i+1$ for $A_iB_i,A_{i+1}B_i$ over $n(n+1)$. Isolated vertices give empty rectangles on at least one side. Two independent draws, one on each component, give compatible crossed cells uniform on the two rectangles. Every subset of the smaller side therefore has at least as many neighbours. Hall gives the matching, and unit prices on the larger side certify optimality.

For internal cells subtract the following further amounts per component.

| Holes | Integral saving | Fractional saving |
|---|---:|---:|
| Path, larger shore $a$ (including a singleton) | $\binom{a-1}{2}$ | $\binom{a-1}{2}$ |
| $C_4$ | 0 | 0 |
| $C_6$ | 2 | 2 |
| $C_{2n}$, $n\ge4$ | $\lfloor n(n-2)/2\rfloor$ | $n(n-2)/2$ |

On a path orient from a vertex on the larger shore, numbering from zero as above (omit the final $A_n$ for even order). The holes have $i=j$ or $i=j+1$. Every compatible pair uses one lower cell $i\ge j+2$ and one upper cell $i<j$, by the crossed-hole condition. Inject lower cells into upper ones by $(i,j)\mapsto(j,i-1)$. The upper cells form the dual certificate.

On a cycle use the same indices modulo $n$. For $n=2$ there is nothing left. For $n=3$ all three retained cells form one colour. For larger $n$ a compatible triple would force a six-cycle of holes, impossible in this component. Put price $1/2$ on each retained cell. For each offset $1\le h\le n-2$ pair the class $(i,i+h)$ bijectively with offset $n-1-h$ by sending it to $(i+h,i-1)$. Use one direction for each pair of distinct classes. Only odd $n$ leave a middle class. Its indicated pairs run through a single odd cycle since $\gcd(n,(n-1)/2)=1$. Alternating pairs leave one singleton integrally, while taking half of every pair covers it fractionally. The price bound and integrality give optimality separately in each component. This proves the gap formula.

When only $AB$ has holes and their maximum degree is at most two, the exterior savings simplify to $\sum_i\min(ea_i,cb_i)$ by the same uniform coupling, now with independent uniform labels in $E,C$. The checks use this specialisation for the exact gap examples.

## The largest possible gap in Theorem 2

At degree $\Delta\ge6$ it is exactly $\lfloor\Delta/5\rfloor/2$, and it vanishes for $2\le\Delta\le5$. Indeed each contribution uses at least five vertices of $A$ or of $D$, and $a+d\le\Delta$. At degree five the other part must still be nonempty.

For $6\le\Delta\le9$ use $(a,b,c,d,e)=(5,5,1,1,\Delta-3)$ and remove one ten-cycle on $AB$. For $\Delta\ge10$ write $\lfloor\Delta/5\rfloor=u+v$ with both summands positive. Set $a=b=r=5u$, $c=d=s=5v$ and $e=\Delta-\max(r,s)+2$. On the two links remove $u,v$ disjoint ten-cycles covering their respective shores. The maximum degree is $\max(r+s,e+\max(r,s)-2)=\Delta$ and there are exactly $u+v$ contributions.

In fact for these equal shores and any deletion graphs containing perfect matchings, the exterior has just one switch,

$$
R=\max\{rs,e(r+s)\}.
$$

The deleted matchings give $x+y\le r$ and $w+z\le s$, so $R\le e(r+s)+\max(yz-e(y+z))$ over the rectangle $[0,r]\times[0,s]$. This bilinear expression attains its maximum at a corner. Choosing all the $BC$ edges or all the edges incident to $E$ realises both competing values. Thus the tie occurs at the rational point $rs/(r+s)$. For deletion graphs consisting entirely of cycles, twice the fractional internal cost is $r(r-2)+s(s-2)$ minus the number of deleted six-cycles. This includes the opposite rectangles, whose two sides have equal sizes.
