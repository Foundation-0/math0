# Rigidity of complete multipartite graphs

A complete multipartite graph connects every pair of vertices in different parts. Generic rigidity in dimension $d$ means its rigidity matrix has the largest rank allowed by Euclidean motions. The result here classifies these graphs for $d\le16$ and gives a separate proof for at most three parts in any dimension.

Let $N$ be the number of vertices and $d$ the ambient dimension. Use completeness when $N\le d+1$, and connectivity in dimension one. Otherwise a singleton part can be removed while lowering $d$ by one. From here on, $N$ and $d$ denote the reduced values. Order the remaining sizes $a_1\ge\cdots\ge a_k\ge2$, and set $m=N-d-1$, $T(x)=x(x+1)/2$ and $c=\sum_i\binom{a_i}{2}$.

Jung and Lew state the bipartite criterion in Theorem 1.3 and ask in §7 which complete multipartite graphs with at least three parts are rigid. Their quantitative Conjecture 7.1 concerns a lower bound on a stiffness eigenvalue. This study addresses the rigidity question with a finite classification and an all-dimension proof for three parts.

The stress calculation builds on the bipartite work of Bolker and Roth, and the singleton reduction is Whiteley's coning construction in reverse. Kalai's lower bound theorem paper and Whiteley's survey give the wider rigidity-matroid background, where sets of edges are independent when their rigidity rows are independent.

## Relation to the preceding studies

The classification in dimensions 2–16 independently reproduces the already merged [Theorem 3 of #520](https://github.com/Foundation-0/math0/blob/b1a3955/studies/multipartite-d-rigidity/MANUSCRIPT.md), not a new classification. Its exception counts and digests agree in every dimension. That study's Theorem 1 already settles the case with a part of size at least d+1; the genuinely additional scope here is the three-part proof for all reduced dimensions, including all parts of size at most d when d ≥ 17, and the subset-maximum deficiency formula for arbitrary part counts. See also [#518](https://github.com/Foundation-0/math0/pull/518). The first member of the displayed flexible family passing the other three tests is (26,6,6,6) at d = 16 (j = 3); (17,8,6,5) is a different previously known exception. No external priority is claimed.

## The four inequalities

Write $z_{ij}=(a_i+a_j-m)_+$ and $t_{ijk}=(a_i+a_j+a_k-2m)_+$, where the subscript $+$ takes the maximum with zero.

1. Maxwell requires $c\le T(m)$.
2. Each pair requires $T(z_{ij})\le a_i+a_j$.
3. Each triple requires $T(z_{ij})+T(z_{ik})+T(z_{jk})-T(t_{ijk})\le a_i+a_j+a_k$.
4. The largest part requires $\sum_{j>1}(T(z_{1j})-a_j)_+\le a_1$.

These conditions are necessary in every reduced dimension and jointly sufficient through dimension 16. For at most three parts, Maxwell and the pair and triple conditions suffice in every dimension. The case of four or more parts above dimension 16 is outside the sufficiency result.

## Why the rank is a subspace calculation

Let $X$ be a Gale matrix, whose columns span the kernel of the transpose of the point matrix augmented by a column of ones. Every equilibrium stress has the unique form $XSX^\top$ with $S$ symmetric. The same-part nonedges impose $x_u^\top S x_v=0$. Row sums fix the diagonal entries of the stress matrix.

If their rank is $r$, the stress space has dimension $T(m)-r$. Subtracting this from the edge count gives rigidity rank $dN-\binom{d+1}{2}-c+r$.

For generic uncentred rows, deleting any one row leaves full column rank. The kernel of $X^\top$ therefore contains a vector with all coordinates nonzero. Scaling rows by these coordinates makes their sum zero, so the orthogonal complement gives an augmented point matrix. Scaling preserves equation rank.

This also gives the singleton reduction, since removing a singleton supplies no equations and preserves $m$ when $d$ drops by one.

If Maxwell holds, each $a_i\le m$. A part of size $m+1$ would use the entire budget and leave no room for another part of size at least two. A sole part violates Maxwell. Let $L_i$ be the span of the rows in part $i$, and let $W_I$ be the space of tuples in $\bigoplus_{i\in I}\operatorname{Sym}^2 L_i$ whose tensors sum to zero.

The exact generic deficiency is the maximum over all subsets $I$, including the empty subset.

$$
\max_{I}\left(\dim W_I-\sum_{i\in I}a_i\right).
$$

In the basis given by a part's rows, its equations span the off-diagonal tensors. Passing to this span puts $a_i$ diagonal restrictions on component $i$ of a relation.

For a current relation dimension $w(I)$, one generic diagonal restriction on component $i$ updates it to $\max(w(I)-1,w(I\setminus\{i\}))$. A nonzero component tensor is detected by evaluation on some covector square, by polarization.

The choice can avoid the finitely many bad sets for all $I$ and stay independent of earlier covectors in its part. Iterating gives the maximum above because a part dropped after paying some of its restrictions could have been dropped at the first.

## Why triples have a formula

Two symmetric squares intersect in the symmetric square of the intersection, as seen in a basis adapted to both spaces. For three spaces $A,B,C$, put $D=C\cap(A+B)$, $\ell=\dim D$, $x=\dim(C\cap A)$, $y=\dim(C\cap B)$ and $t=\dim(A\cap B\cap C)$.

The overlap of $\operatorname{Sym}^2 C$ with $\operatorname{Sym}^2 A+\operatorname{Sym}^2 B$ is the kernel on $\operatorname{Sym}^2 D$ of the projection to products between the two complements of $A\cap B$.

The two spaces of projected covectors on $D$ have dimensions $\ell-y,\ell-x$ and common dimension $h=\ell-x-y+t$. Their products span $(\ell-y)(\ell-x)-\binom h2$ dimensions, since only interchanged pairs in the shared covector space are repeated.

Subtracting this rank from $T(\ell)$ gives $T(x)+T(y)-T(t)+ht$. Both verifiers check the polynomial identity. For generic subspaces, $t>0$ forces $A+B$ to fill ambient space and both overlaps with $C$ to be positive. Then $\ell=\dim C$ and substitution gives $h=0$.

Generic intersections have the smallest dimension allowed by the codimensions, giving the values $z_{ij}$ and $t_{ijk}$. Adding the $A,B$ overlap gives the triple formula. The subset maximum proves the criterion when there are at most three parts.

Carlini, Catalisano and Geramita computed the dimension of the space of quadrics vanishing on generic arrangements of linear spaces. By duality, that dimension also determines the dimension of the sum of their full symmetric squares. The argument here computes the three-space overlap directly and uses the diagonal restrictions to obtain the rigidity rank.

For the star, keep the leaves with $T(z_{1j})>a_j$. The relations supported on individual pairs of the centre and a leaf are independent across leaves because each has its own leaf component. Applying the subset maximum to the centre and these leaves proves the fourth inequality.

## How the finite proof closes

If $N\ge\max(7,\binom{d+2}{2})$, merge parts into two blocks with at least $d+1$ vertices on each side. A largest part of size at least $d+1$ leaves enough vertices because Maxwell implies $a_1\le m$. Otherwise accumulate parts until reaching $d+1$, using at most $2d$ vertices. The threshold is at least $3d+1$, so the other side has at least $d+1$ vertices.

Write $p,q$ for the merged sizes. Since $p+q=N$ and $p,q\ge d+1$, both are at most $m$. By convexity, $\binom p2+\binom q2\le\binom m2+\binom{d+1}2\le T(m)$. The last inequality uses $m=N-d-1\ge\binom{d+1}2$, so the merged graph satisfies Maxwell. Its overlap is $d+1$, and its pair bound $T(d+1)\le N$ follows from the threshold. Splitting the two blocks back into the original parts adds edges.

Below this threshold, the primary verifier counts Maxwell-feasible partitions by their first two sizes and checks the totals with a generating function.

A rigid vertex deletion extends to a rigid graph when the added vertex has at least $d$ neighbours. After subtracting the rigid motion on the old vertices, the new velocity is orthogonal to $d$ generically independent directions.

Merging two parts can also certify rigidity, since the graph with the merged part has fewer edges. The primary checks the remaining positive cases with explicit nonzero Gale minors over a prime field.

The independent oracle counts partitions by multiplicity and constructs the cases left after largest-part deletion from the Maxwell boundary and the inverse images of smaller obstructions. It uses a different prime, witness coordinates and elimination routine. A nonzero minor modulo a prime proves a nonzero integer minor in characteristic zero. Failed necessary inequalities establish flexible cases.

At $d=16$, the window contains 49,686,252,284 Maxwell-feasible partitions. Of these, 13,734 fail the pair test and 432 further tuples fail the triple or star test. The primary uses 438 modular Gale witnesses at this dimension after the shortcuts.

The tuple $(17,8,6,5)$ at $d=16$ passes Maxwell and every pair and triple test. Its star exceeds the budget by one, and the rank witness gives deficiency one. The same deficiency occurs for $(9j-1,6^j)$ at $d=6j-2$ for every $j\ge3$, where $6^j$ denotes $j$ parts of size six.

For this family the large span is a hyperplane $H$ in dimension $9j$. The small spans form a direct sum. Contract a tensor relation by a normal covector to $H$. The small terms contract into their respective spans, so each must contract to zero. Each then lies in the symmetric square of the five-dimensional intersection with $H$.

A subset with the centre and $r$ leaves has relation dimension $15r$, and a subset without the centre has zero. The subset maximum gives deficiency one at $r=j$.

## References

- Yunseong Jung and Alan Lew. *Stiffness matrices of graph blow-ups and the $d$-dimensional algebraic connectivity of complete bipartite graphs*. arXiv:2504.01181, 2025. [Theorem 1.3 and §7](https://arxiv.org/html/2504.01181v1)

- Ethan D. Bolker and Ben Roth. *When is a bipartite graph a rigid framework?* Pacific Journal of Mathematics 90(1), 27–44, 1980. [Article](https://msp.org/pjm/1980/90-1/pjm-v90-n1-p04-s.pdf)

- Walter Whiteley. *Cones, infinity and one-story buildings*. Structural Topology 8, 53–70, 1983. [Article](https://hdl.handle.net/2099/1003)

- Gil Kalai. *Rigidity and the lower bound theorem I*. Inventiones Mathematicae 88, 125–151, 1987. [Article](https://doi.org/10.1007/BF01405094)

- Walter Whiteley. *Some matroids from discrete applied geometry*. Contemporary Mathematics 197, 171–311, 1996. [Chapter](https://doi.org/10.1090/conm/197/02540)

- Enrico Carlini, Maria Virginia Catalisano and Anthony V. Geramita. *Subspace arrangements, configurations of linear spaces and the quadrics containing them*. Journal of Algebra 362, 70–83, 2012. [Article](https://doi.org/10.1016/j.jalgebra.2012.03.023)
