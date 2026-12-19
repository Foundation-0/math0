# Triangles in odd abelian Cayley graphs

**Theorem.** Let $G=\operatorname{Cay}(A,S)$ be a finite simple graph on an abelian group of odd order $n$, with $S=-S$ and $0\notin S$. If $\chi(G)=7>\omega(G)$ and $G$ has a triangle, it has two disjoint induced subgraphs of chromatic number at least four. For $n\ge49$ the proof below uses no finite search and works whenever $\chi(G)\ge7$, even without the clique hypothesis.

We argue by contradiction. Under nonsplitting, any set with a disjoint automorphic image induces a 3-colorable graph. In particular this applies to disjoint translates. The graph is connected, since otherwise its components would be isomorphic with chromatic number at least seven. In all the arguments colors lie in $\mathbb Z/3$.

## A triangle generating a proper subgroup

Translate a triangle to $\{0,u,v\}$ and let $K=\langle u,v\rangle$. Suppose first that $K\ne A$. Use the quotient graph on $Q=A/K$, linking distinct cosets whenever there is an edge between them. This connected vertex-transitive graph stays connected after deletion of $0$. Indeed a leaf of any spanning tree is not a cut vertex, and transitivity gives the same property at $0$.

Choose a connected set $P$ of representatives of all pairs $\{x,-x\}$ of nonzero quotient vertices. To do so, contract these pairs to obtain a connected graph, take a rooted spanning tree and choose representatives from the root outwards. Inversion is an automorphism, so a child representative adjacent to the already chosen parent always exists. Let $U$ be the union of the cosets represented by $P$. Then $U,-U,K$ partition $A$. For $0\ne w\in K$, reflection $x\mapsto w-x$ maps $U\cup\{0\}$ onto the disjoint set $(-U)\cup\{w\}$. Fix a 3-coloring $c$ of $U\cup\{0\}$.

On each full coset in $U$, the colors of $x$ and $x+u+v$ agree because both are adjacent to the adjacent vertices $x+u,x+v$. Hence $c(x+v)=c(x-u)$. Along the $u$ direction every three consecutive colors are distinct by the triangle at $x$ and this identity. It follows that
$$
c(x+i u+j v)=c(x)+\varepsilon(i-j),\qquad \varepsilon\in\{1,-1\},
$$
where the sign is constant over the coset. Two adjacent cosets have the same sign. If $x,y$ form an edge between them, then $x+i u,y+i u$ form edges for every $i$. Opposite signs would give equal colors for some $i$ modulo three. Connectivity of $P$ makes the sign common to $U$.

Thus there is one homomorphism $\varphi:K\to\mathbb Z/3$ giving the color increments on all of $U$. The displayed formula on even one coset guarantees its well-definedness. Define $c(k)=c(0)+\varphi(k)$ for $k\in K$. This is proper on $K$ by translating it to a full coset in $U$. For an edge $k y$ from $K$ to $U$, the edge $0,(y-k)$ already has distinct colors, and both colors shift by $\varphi(k)$. Therefore $U\cup K$ is 3-colorable, as is $-U$ by inversion. This contradicts $\chi(G)\ge7$.

## A spanning triangle and a strip of the triangular lattice

Now let $K=A$ and $n\ge49$. Take a nonzero relation $p u+q v=0$ minimizing
$$
L=\max(|p|,|q|,|p+q|).
$$
The kernel of $(i,j)\mapsto iu+jv$ has index $n$ in $\mathbb Z^2$. We have $3L^2\le4n$. Indeed the open hexagon defined by $\max(|x|,|y|,|x+y|)<L/2$ has area $3L^2/4$. Two points of it cannot differ by a nonzero kernel vector by minimality. Cutting this hexagon into pieces along the translates of a fundamental parallelogram of the kernel and translating the pieces back into it bounds the area by $n$.

The relation has coefficients $(-p-q,p,q)$ on the three triangle vertices. Negate them if necessary to have two nonnegative coefficients, then choose the remaining vertex as origin and relabel the other two. This permutes the three coefficients up to overall sign and preserves the norm and minimality. Thus we may take $p,q\ge0$ and $p+q=L$. Put
$$
e=-u,\qquad f=v,\qquad
g=\gcd(p,q),\qquad a=q/g,\quad b=p/g,\quad D=a+b=L/g .
$$
The three steps $e,f,e+f$ are generators in $S$. In their coordinates the relation is $g(b,-a)$. Consider the cylinder and its height
$$
C=\mathbb Z^2/\langle g(b,-a)\rangle,\quad h(i,j)=ai+bj .
$$
We use $e,f$ also for its two coordinate unit steps. The map $C\to A$ is onto. Each integer height in $C$ has $g$ points as $\gcd(a,b)=1$. The map to $A$ is injective on each height, since any shorter nonzero multiple of $(b,-a)$ in the kernel would contradict minimality. Thus height identifies the kernel of $C\to A$ with a subgroup $H\mathbb Z$ of $\mathbb Z$ for some positive $H$. Every point of $A$ has a unique representative in any $H$ consecutive heights, by moving along this kernel. Consequently $n=gH$, $H=2m+1$ is odd, and heights in $A$ are taken modulo $H$.

**Band lemma.** On any interval of consecutive full heights $[r,r+M]$ in $C$ with $M\ge2D-1$, a 3-coloring proper on the edges of steps $e,f,e+f$ must have the form
$$
c(i,j)=c_*+\delta(i+j)\pmod3,\qquad\delta=1\ \text{or}\ -1.
$$
In particular existence of such a coloring implies $g(b-a)=0\bmod 3$, so $\ell(i,j)=i+j\bmod 3$ is well defined on $C$.

To prove this, call the points of heights $r$ through $r+M-D$ bases. At every base $x$ the two triangles on the common edge $x,x+e+f$ give
$$
c(x+e)=c(x+f)=c(x)+\delta(x),\qquad
c(x+e+f)=c(x)-\delta(x).
$$
If $x+e$ is a base too, evaluating its $f$ step shows $\delta(x+e)=\delta(x)$, and the same holds after interchanging $e,f$. The bases are connected by these coordinate steps. Indeed on any $D$ consecutive heights numbered $0,\ldots,D-1$ relative to their start, take $+e$ when the current number is below $b$ and $-f$ otherwise. This adds $a$ modulo $D$, visiting all heights once because $\gcd(a,D)=1$. In $D$ moves the displacement is $(b,-a)$, which generates the entire fiber at the starting height. This proves connectivity there. Consecutive such bands overlap for $D>1$, and for $D=1$ the unit-height step links successive fibers. There are at least $D$ heights of bases.

Thus $\delta$ is constant. Traversing the $D$-move path $g$ times returns to the starting point with color increment $\delta g(b-a)$, proving the congruence. Now $c-\delta\ell$ is constant on the bases, and the formula for the $e+f$ step extends this to their translates by $e+f$. These two sets cover the band, proving the lemma.

## Recovering every edge across the end levels

We need the following space for the argument.
$$
g=1\ \Longrightarrow\ m-4\ge2D-1,\qquad
g>1\ \Longrightarrow\ m-2\ge2D-1.
$$
In the first case $n\ge4L+7$ follows from $n\ge49$ and $L\le\sqrt{4n/3}$. In the second we need $n\ge4L+3g$. If $D\ge2$, the right side is at most $11L/2\le n$. If $D=1$, then $g=L$ is odd, so $L\le7$ suffices immediately and $L\ge9$ gives $n/g\ge3L/4\ge27/4$, hence $n/g\ge7$.

Write $[i,j]$ for all points of these heights, using representatives between $0$ and $2m$. Any $m$ consecutive heights are 3-colorable by the disjoint-translate observation. Apply the lemma to $[0,m-1]$ and $[1,m]$. The formula on either interval shows that $\ell$ is proper there for **all** edges of $G$ inside the interval, since the actual 3-coloring differs from $\ell$ only by a permutation of colors. Here and below $\ell$ uses the indicated representatives in $C$, with no need for it to descend to $A$. It remains to prove $\ell(x)\ne\ell(y)$ for each edge with $h(x)=0$ and $h(y)=m$.

**Multiple points per height.** Suppose $g>1$. Use
$$
B=\{x,y\}\cup[1,m-1].
$$
Translation by any element $t$ of height $m$ sends the possible heights $[0,m]$ to $[m,2m]$. The only possible collision is $x+t=y$. There are $g$ choices of $t$, so avoiding $y-x$ gives a disjoint translate. In a 3-coloring of $B$, the band lemma applies to $[1,m-1]$. Write $d$ for the step of greater height among $e,f$ (either in a tie). The two neighbors $x+d,x+e+f$ are distinct, adjacent, and in this interior band. Their prescribed colors force that of $x$ to be $c_*+\delta\ell(x)$, since their label increments are $1,2$. The same argument with $y-d,y-e-f$ forces $c_*+\delta\ell(y)$. Thus the edge $xy$ has distinct labels. The choice of translate and coloring can vary with the edge, since the resulting inequality concerns the single fixed label function $\ell$.

**One point per height.** Suppose $g=1$. Heights now identify $A$ with $\mathbb Z/(2m+1)$. Neither $a$ nor $b$ is zero, as a step of height zero would be the identity. Use
$$
B=[0,m]\setminus\{1,m-1\}.
$$
This set is disjoint from its translate by $m-1$. Only heights $m-1,m$ could overlap, with $m-1$ omitted and $1$ omitted from their preimages. In a 3-coloring of $B$ the band lemma applies to $[2,m-2]$. If $\max(a,b)\ge2$, the same two forcing neighbors at either end as above lie in that band. This proves the required inequality.

The exceptional case $a=b=1$ gives steps $1,2$ in the cyclic group. We first show that in any cyclic coordinates in which steps $1,2$ occur, step $m$ must occur as well. Consecutive triples in $[0,m-1]$ force its coloring to follow the residue modulo three up to a permutation. If $m$ is absent, the same residue coloring works on $[0,m]$, since every edge in it has an integer length already realized inside $[0,m-1]$. This gives a 6-coloring together with the remaining $m$ heights, a contradiction. Now $2m=-1\bmod n$, so $m$ is a unit, and using $m$ as unit of length again gives steps $1,2$. Inductively every $m^j$ for $j\ge0$ is a step. By finite multiplicative order this includes $m^{-2}=4\bmod n$. Thus in $B$ the neighbors of $0$ at $2,4$ are adjacent and force its color by the same residue rule, and $m-2,m-4$ force that of $m$. This finishes the exceptional case.

We have proved that $[0,m]$ is 3-colorable by $\ell$ in all cases. Since the remaining $m$ heights are 3-colorable too, this contradicts $\chi(G)\ge7$.

## Small orders and scope

For odd $n\le47$, cyclic groups through order 43 are covered by the [circulant certificates](../circulant/README.md). Cyclic groups of orders 45 and 47 and all abelian groups of orders 25 and 27 are covered by the [catalogue check](../catalogue/README.md). The only odd orders at most 47 permitting noncyclic abelian groups are $9,25,27,45$, since squarefree order forces a finite abelian group to be cyclic. At order 9 the noncyclic group has exponent three, and any missing nonzero step partitions the group into three independent cosets of the subgroup generated by that step. The complete graph is inadmissible. This proves the stated theorem. The finite inputs concern small orders only.

In particular, every abelian Cayley counterexample to $(4,4)$ of odd order would have to be triangle-free. The band argument uses triangles to force the affine coloring and supplies no such rigidity for triangle-free graphs.
