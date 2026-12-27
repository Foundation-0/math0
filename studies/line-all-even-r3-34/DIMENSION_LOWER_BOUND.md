# A dimension-dependent obstruction from parallel pairs

This supplement uses no general-position assumption. Write $n=|S|$ for a spanning line-all-even set in $\mathbb R^d$, $d\ge2$. We show
$$
 n\ge2d+2,\qquad n\ge \tfrac{56}{25}(d+1)-11\quad(d\ge1000).
$$
For dimension three use the stronger existing ten-point exclusion discussed in [the audit](triage_log.md). These estimates address growth with dimension. The proof below is a mathematical supplement, outside the Lean claim.

## 1. Counting directions of an affine basis

A generic direction gives $n$ lines, so $n$ is even. Every unordered pair must have a **different** unordered pair with parallel difference. Otherwise there would be precisely one doubleton and all other points singleton in that direction, giving $n-1$ lines. This necessary condition allows the second pair to share an endpoint with the first.

Put $D=d+1$. In barycentric coordinates for an affine basis of $S$, the basis is $e_1,\ldots,e_D$ in the affine hyperplane $\sum x_i=1$ in $\mathbb R^D$. This affine identification preserves all the relevant parallelisms. Call the other $M=n-D$ points extras. Each of the $\binom D2$ directions $\mathbb R(e_i-e_j)$ needs another pair. Two basis points cannot supply it.

A single extra $p$ can realize at most two such directions with basis points. Indeed $p-e_i$ must have exactly two nonzero coordinates. If $p$ has two nonzero coordinates only their common pair of indices works. If it has three, one must cancel a coefficient 1 of $p$. At most two coefficients can be 1 since the sum of all coefficients is 1. A larger support cannot work, and support one would be a basis point. Thus
$$
 \binom D2\le2M+\binom M2.
$$
At $M=D-2$ the right side falls short by one. Consequently $M\ge D-1$ and evenness gives $n\ge2D$.

For each basis direction represented by some extra-extra pair, select exactly one such pair as an edge. Thus edge directions are distinct. Let $E$ count the edges of this simple graph. The same argument gives
$$
 E\ge\binom D2-2M. \tag{2}
$$

## 2. A bound on two homothetic subsets

For related prior work on homotheties when just two points lie outside a plane, see the [plane-concentration obstruction](https://github.com/Infinilux/xiaoti-kuangzuo/blob/7b480a51574cf3c9f59c0df7787ce2932a3e78fe/adjacent-math/line-all-even/paper/PlaneConcentrationObstruction.md). Here the needed coefficient comparison will come from sparsity in a quotient space.

Let $I$ be any index set of size $k$ such that for each $i\in I$ the point $y_i=c+\lambda e_i$ is an extra, for a common $c\in\mathbb R^D$ and a common nonzero real $\lambda$. Thus the points in these $k$ pairs are all distinct. Write $P$ for the remaining points and $r=n-2k$. We claim
$$
 k\le 3r+4,\quad\text{equivalently}\quad 7k\le 3n+4. \tag{3}
$$

Put $U=\operatorname{span}(P\cup\{c\})$ in the ambient vector space of homogeneous coordinates. Its dimension is at most $r+1$. Any linear relation among the $e_i$ for $i\in I$ modulo $U$ is a vector of coefficients whose associated coordinate vector belongs to $U$. The space of these relations has dimension at most $r+1$ since the $e_i$ are independent. For any positive integer $s$, take a basis of the subspace spanned by relations supported on at most $s$ indices, choosing the basis from those relations. The union of the basis supports has size at most $s(r+1)$ and contains the support of every such relation.

Suppose (3) fails. If $r>0$ take $s=3$, and if $r=0$ take $s=4$. In both cases $k>s(r+1)$. Choose $i\in I$ outside this union. Then $e_i\notin U$ and $y_i\notin U$. Write $x=e_i,\ y=y_i$, and put $F(p)=c+\lambda p$.

When $r>0$ take $W=S\cap U$, which contains at least two points because $r$ is even. When $r=0$ take $W=S\setminus\{x,y\}$, also of size at least two. For each $p\in W$ take a different pair parallel to $\{x,p\}$. In any equality of the corresponding differences up to a nonzero scalar, expand each pair member $y_j$ as $c+\lambda e_j$ and reduce modulo $U$. There are at most $s$ indices in the resulting relation, since $p\in U$ when $s=3$. Its coefficient on $e_i$ must vanish by the choice of $i$. The two special points $x,y$ have coefficients 1 and $\lambda$ respectively, and all other points contribute zero at $i$ in this expansion.

* A pair avoiding both $x,y$ is impossible.
* A pair $\{x,q\}$ with $q\ne y$ forces $x-q=x-p$, hence is the original pair.
* A pair $\{y,q\}$ with $q\ne x$ forces $y-q=\lambda(x-p)$, so $q=F(p)$.
* The pair $\{x,y\}$ forces $x-y=(1-\lambda)(x-p)$, which gives $F(p)=p$.

The coefficient comparisons determine the scalar in the **original** difference equality, so these conclusions hold in $\mathbb R^D$. In the third case $q\in W$, since $F(U)\subseteq U$ for the first choice of $W$ and $q$ avoids $x,y$ for the second. Thus $F$ maps $W$ into itself and is injective. Its restriction is a permutation. Comparing the distance of two distinct elements after a common period gives $|\lambda|=1$. Translation by a nonzero vector has no finite orbit, and the identity would give $x=y$. Hence $\lambda=-1$.

But now $F$ swaps each $e_j,y_j$ for $j\in I$, and it preserves $P$ as a set when $r>0$ because it permutes $W$ and swaps every complete pair in $W$. Indeed in this case $e_j\in U$ iff $y_j\in U$. Thus the whole set is centrally symmetric. For a direction from its center to any point other than the center, reflection pairs all occupied lines except the unique line through the center. The count is odd, a contradiction proving (3).

## 3. Forcing a large homothetic subset

In any induced graph on $R$ extras let $h$ be the largest size of a subset of the form $c+\lambda e_j$ as above. Every edge has at most $2h$ common neighbors. Indeed write its endpoints as $p=c+\lambda e_i,\ q=c+\lambda e_j$. A collinear common neighbor is impossible because edge directions are distinct. In a triangle the differences $p-q,p-z,q-z$ all have support two, on distinct supports. The first two supports must intersect in exactly one coordinate that cancels on subtraction. If the shared coordinate is $i$, then $z=c+\lambda e_l$ for some $l\ne i,j$. If it is $j$, then $z=c+\lambda(e_i+e_j)-\lambda e_l$. Each family is a homothetic subset of size at most $h$. This proves the common-neighbor estimate for every induced graph.

For $e$ edges in such an induced subgraph with $R>0$, summing degrees over endpoints of edges gives
$$
 4e^2/R\le\sum_v\deg(v)^2\le e(R+2h)
$$
by Cauchy-Schwarz and the common-neighbor bound. Thus $e\le R^2/4+Rh/2$, also valid for an empty graph.

Another useful fact holds for a largest homothetic subset of size $h$. Every outside vertex of the current graph has at most two edges to it. Apply the inverse homothety to the current points. Since $\sum_i c_i=1-\lambda$, all transformed points have coordinate sum 1, the subset becomes a subset of the coordinate basis, and the outside point cannot be any coordinate vector by maximality. Apply the support argument of Section 1 and use the distinct direction labels.

Assume $D\ge1001$ and $M\le31D/25$, since otherwise the second claimed bound already holds in the relevant dimension range. If the largest homothetic subset has size at most $M/2$, repeatedly remove a largest such subset while its size is at least $M/16$. There are at most 16 removals. Each costs at most $2M$ edges to the remaining vertices. Each removed subset of size $b$ contains at most $b^2/2\le bM/4$ edges. With $R$ vertices left, the preceding estimates imply
$$
 E\le32M+(M-R)M/4+R^2/4+RM/32
 \le32M+9M^2/32 .
$$
Yet (2) gives $E\ge625M^2/1922-5M/2$, strictly larger for $M\ge1001$. Hence the largest homothetic subset has size $k>M/2$.

## 4. Conclusion

Put $L=\binom M2-E$. At most two incident edges per outside vertex enter this largest subset, so
$$
 (k-2)(M-k)\le L\le(M^2-D^2)/2+2M.
$$
Let $K=3n/7$. Since $D\le M\le31D/25$, $M/2\le K\le M$. By (3), $k\le K+4/7$. The function $x(M-x)$ decreases on $[M/2,M]$, with derivative of absolute value at most $M$. Thus $k(M-k)\ge K(M-K)-M$. Combining yields
$$
 \frac{3n(4M-3D)}{49}=K(M-K)\le\frac{n(M-D)}2+5M.
$$
Rearranging gives $n(25M-31D)\ge-490M$. Since $M/n\le31/56$ and $490\cdot31/(25\cdot56)<11$, this proves $n\ge56D/25-11$.
