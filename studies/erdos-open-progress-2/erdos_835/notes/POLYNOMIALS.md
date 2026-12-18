# Polynomial and rational formula restrictions

Assume $p=k+1$ is prime and a colouring exists. Work over a field of characteristic $p$ or zero. Use the $2k$ Boolean point indicators as variables, evaluated only on the middle layer. Degree always means least total polynomial degree on this domain.

**Theorem.** Put $0\le d< k/2$. For every colour $i$ choose a function $F_i$ of degree at most $d$. The function $S\mapsto F_{c(S)}(S)$ has degree at least $k-d$ unless all $F_i$ agree throughout the middle layer.

In particular, any nonconstant scalar recoding of the palette has degree exactly $k$. No such recoding can be represented by $A/B$ with $B$ nowhere zero, $\deg B=d<k/2$, and $\deg A<k-d$. In fact for $A(S)=b_{c(S)}B(S)$ the conclusion $\deg A\ge k-d$ only requires $B$ to be nonzero somewhere. Thus this restriction persists for any field extension of $\mathbb F_p$ and any assignment of distinct field elements to the colours.

## Proof

Write $m_R(S)=1_{R\subseteq S}$. Degree at most $d$ is spanned by $m_R$ with $|R|=d$, because powers of a Boolean variable collapse and
$$\sum_{R\supseteq U,\ |R|=d}m_R=\binom{k-|U|}{d-|U|}m_U$$
for $|U|\le d$, with invertible multiplier.

Any polynomial of degree below $k$ has the same sum on each colour by the single-class incidence counts. Write $\Lambda$ for this common sum. The matrix $G$ indexed by the $d$-sets with entries $\Lambda(m_R m_T)$ is invertible. To see this, let $W$ be the integer inclusion matrix with rows $R$ and columns all $k$-sets. As an integer matrix $G=WW^T/p$, since $2d<k$. We compute the determinant over the rationals **before** reducing the integer entries modulo $p$.

At rank $r$ write $U$ for the unweighted up operator, sending each subset to the sum of its one-point extensions, and $D=U^T$ for the down operator between the corresponding ranks. Counting exchanges gives $DU-UD=(2k-2r)I$. Thus $U$ is injective below the middle over the rationals by taking the squared norm. Decomposing each rank into the image of $U$ and its orthogonal complement $\ker D$ gives a spanning collection $U^{d-j}v$, with $v\in\ker D$ at rank $j\le d$. For such $v$ induction gives
$$DU^m v=m(2k-2j-m+1)U^{m-1}v.$$
Since $W^T=U^{k-d}/(k-d)!$, on these vectors $G$ has eigenvalues
$$\frac1p\binom{k-j}{d-j}\binom{2k-d-j}{k-d}.$$
The first binomial is a unit modulo $p$. The second contains a single factor of $p$, since $p\le 2k-d-j<2p$ and both lower factorial arguments $k-d,k-j$ are less than $p$. All the displayed rational eigenvalues are therefore units at $p$, as is the determinant. This proves invertibility in both characteristics.

Suppose the assembled function has degree less than $k-d$. Multiply by any $m_T$ of degree $d$ and sum separately over each colour. The sums coincide. For colour $i$ the sum is $\Lambda(F_i m_T)$, since $2d<k$. Invertibility of $G$ forces all coefficient vectors to coincide, proving the theorem. With $d=0$ the common sum of $1$ is $\binom{2k}{k}/p$, a unit, and degree $k$ always suffices by the individual point masses $m_S$. For the rational assertion take $F_i=b_i B$.

## Consequences and limits

At $k=16$, no polynomial in the point indicators of degree at most 15 over $\mathbb F_{17}$ or characteristic zero can evaluate to the labels. A denominator of degree at most 7 forces a numerator degree at least 9. These conclusions apply also to polynomial formulas in additive syndromes, since each syndrome is linear. For the narrower construction using only a single additive residue in a group of order $k+1$, two of the $2k$ point weights coincide, immediately giving a monochromatic exchange. Any polynomial that merely vanishes on one entire colour class and has degree below $k/2$ vanishes on the whole slice, by the same invertible Gram matrix. The argument gives no contradiction for arbitrary degree-$k$ functions.
