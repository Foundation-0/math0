# Extending affine permutations by several letters

A permutation array of distance $n-1$ allows at most one agreement between two distinct rows. The difficulty in adding several columns is that two rows can agree once in an old column and again in a new one.

Let $p$ be prime, $1 \le r$ and $2r \le p$. We construct

$$
M(p^2+r,p^2+r-1) \ge (p-1)(p^2-1).
$$

The proof below works over any finite field of order $p$ with $2r$ distinct directions of finite slope. The executable files and formal instances use the four prime fields of orders 7, 11, 13 and 17.

## Which entries move

Work in the plane over the field. A row has a nonzero scalar $a$ and a nonzero vector $b=(B,C)$. Put $O_a=(0,a)$. Before adding columns the row is the bijection

$$
f_{a,b}(x,y)=(ax+B,\ a(y-a)+C+a).
$$

Choose $2r$ distinct slopes $s_j,t_j$, one pair for each new letter $j$. For prime fields use $s_j=j$ and $t_j=j+r$, with $0\le j<r$.

On the input line through $O_a$ of slope $s_j$, take the point $P_j$ whose image $Q_j$ lies on the line through $O_a$ of slope $t_j$. If $P_j=(u,a+s_j u)$, then

$$
a(s_j-t_j)u=t_jB-C.
$$

The coefficient of $u$ is nonzero, so the point exists and is unique. Replace the entry at $P_j$ by the new letter $j$ and put $Q_j$ in its new column. The new letters are separate from the plane. In the files, $(x,y)$ has number $px+y$ and letter $j$ has number $p^2+j$.

Two different input lines meet only at $O_a$. If they selected the same point, its image would lie on two different output lines and would also equal $O_a$. That would force $b=0$. Removing just this translation from each block lets us make all $r$ changes at once. The selected points are distinct, so the changes preserve bijectivity.

## Why a second agreement is impossible

For distinct scalars $a,a'$, equal images under the original affine maps determine the input uniquely because $a-a'$ is invertible. At a fixed new letter, the corresponding input lines for the two scalars are parallel with distinct intercepts. The same holds for the output lines. Thus no new agreement can appear.

For the same scalar and distinct translations $b,b'$, the original maps disagree everywhere. Write $\Delta=b-b'=(U,V)$. There are two ways an agreement can arise.

* Both rows place letter $j$ at the same input. Their images there differ by $\Delta$ and lie on one line of slope $t_j$. Hence $V=t_jU$.
* Both put the same old symbol in new column $j$. Their chosen inputs then differ by $-\Delta/a$ and lie on one line of slope $s_j$. Hence $V=s_jU$.

A nonzero vector satisfies at most one of these $2r$ equations. Each equation refers to one possible agreement. This proves the distance bound and separates all $(p-1)(p^2-1)$ rows.

For example, take $p=7$, $r=3$, $a=1$ and $b=(0,1)$. All three selected points have first coordinate 5 because $-3u=-1$ in the field. Their second coordinates are 1, 6 and 4. The row puts letters 49, 50 and 51 at positions 36, 41 and 39, respectively.

## Relation to earlier constructions

[Partition and extension](https://arxiv.org/abs/1804.08252) uses disjoint sets of positions and symbols to control agreements across blocks. Here each scalar specifies a block. The choice of distinct slopes across both sets of lines also controls agreements within a block. This is what allows the same number of rows for several consecutive lengths.

The ordinary affine blocks before insertion come from translations. The final rows are explicit permutations. The proof needs no assumption that these modified blocks are cosets of a nontrivial subgroup.
