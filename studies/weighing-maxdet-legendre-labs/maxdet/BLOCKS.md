# OBSTRUCTION for simple partition Grams

**Scope.** For orders \(23,29,31,33,45\), no sign matrix beating [records.csv](records.csv) can have a row Gram equivalent by signed permutations to
\[
 G=aI+v\,\operatorname{diag}(J_{m_i})+uJ,\qquad a=n-u-v,
\]
where \(J_m\) is all ones, the \(m_i\) partition \(n\), and \((u,v)=(-1,4)\) for \(n=3\bmod4\), or \((1,\pm4)\) for \(n=1\bmod4\). This covers one family only. The analogous tests leave some partitions unresolved at \(27,35,39,43\). See [blocks.csv](blocks.csv) for exact counts and [blocks.py](blocks.py) for the integer enumeration.

## Column test

On block contrasts the eigenvalue is \(a\). On block constants the matrix is diagonal with entries \(f_i=a+vm_i\), plus a rank-one update. Thus
\[
 \det G=a^{n-b}\left(\prod f_i+u\sum_i m_i\prod_{j\ne i}f_j\right)
\]
for \(b\) blocks. The recursion multiplies the first product by each new factor \(f\), updating the weighted sum by \(s\gets fs+m\,p\) with the old product \(p\). Any \(G=MM^T\) beating the incumbent must have a determinant greater than the incumbent's square. This determinant must itself be a square divisible by \(2^{2n-2}\) by subtracting the first row of \(M\) from every other row. If two equal blocks have \(f_i\le0\), the contrast of their indicators rules out positive definiteness. All remaining tested candidates have \(f_i>0\).

For a sign column \(c\) of an invertible \(M\), let \(t_i\) denote its sum on block \(i\). Since \(c^TG^{-1}c=1\), inversion of the diagonal-block part followed by the rank-one correction gives
\[
 (n-a-v\sum_i t_i^2/f_i)(1+u\sum_i m_i/f_i)
 =au(\sum_i t_i/f_i)^2.
\]
The enumeration uses every \(t_i=-m_i,-m_i+2,\ldots,m_i\). For each distinct size \(m\) with multiplicity \(r_m\), group the moments \(S_m=\sum_{m_i=m}t_i,\ T_m=\sum_{m_i=m}t_i^2\) by dynamic programming. Joint negation preserves the test and all coordinates of the profile \((1,T_m,S_mS_l)\) over all sizes and unordered pairs with repetition. Denominators are cleared using an integer least common multiple.

Summing profiles across columns must give
\[
 \left(n,\quad mr_m[a+(v+u)m],\quad
 [m=l]\,mr_m(a+vm)+u\,mr_m\,l r_l\right),
\]
by summing entries of \(G\) inside the respective blocks. An empty list or a coordinate outside the \(n\)-fold range proves impossibility. A further integer tableau searches for a separating linear functional. Every rejection by this test requires a directly checked integer vector with positive dot product on the target and nonpositive dot product on every allowed profile. No LP feasibility output is taken as evidence of a design.

## Remaining order-45 partition

For \(n=45\) the only surviving case has \(v=-4\), with 21 pairs and one triple. Write \(p,q\) for a column's total on the 42 paired rows and three remaining rows. Negate columns so that every column sum is \(1\bmod4\), preserving the Gram. The program checks the profile list and target exactly. Using the profile coordinates \(p^2,pq,q^2\) to fix the signs, the possibilities for \((p,q)\) are \((-6,-1),(18,3),(-14,3)\). The pair-square sums \(T_2\) are \(36,84,36\) respectively. The target sums \(1764\) for \(T_2\) and \(117\) for \(q^2\) force multiplicities \(36,3,6\). Hence the column sum vector \(c=M^T{\bf1}\) has entries \(-7,21,-11\) with total \(-255\).

The column Gram is \(H=44I+J+4K\) with \(K\) integral symmetric and hollow by the column normalization. Equality of \(\operatorname{tr}H^2\) and \(\operatorname{tr}G^2\) gives \(\sum_{ij}(2K_{ij}^2+K_{ij})=48\) by counting the 48 ordered within-block off-diagonal positions in \(G\). On the two groups the row Gram has quotient
\(\left(\begin{smallmatrix}82&3\\42&39\end{smallmatrix}\right)\), with remaining eigenvalues 40 or 48. Thus the largest eigenvalue of \(H\) is \((121+\sqrt{2353})/2<424/5\). The Rayleigh quotient \(89+4\sum K_{ij}/45\) forces \(\sum K_{ij}\le-48\) since it is an even sum. As \(2j^2+j\ge-j\) for integers \(j\), equality forces all entries to be 0 or \(-1\). Therefore \(K=-A\) for a simple graph with 24 edges.

At a column with \(c_j=21\), the identity \(Hc=M^TG{\bf1}\) gives \(85\cdot21-4\cdot3=1773\) since paired row sums of \(G\) are 85 and triple row sums are 81. But \((Hc)_j=44\cdot21-255-4(Ac)_j\) would require \((Ac)_j=-276\), impossible since \(24(-11)=-264\) is a lower bound.
