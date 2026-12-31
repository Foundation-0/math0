# OBSTRUCTION for regular sign matrices of order 45

**Restricted theorem.** Suppose row and column negations can make all row and column sums of a \(45\times45\) sign matrix equal to one constant \(s\). Then
\[
 |\det M|\le R=11803187987795941461612556860247769088.
\]
Equality is attainable. Negate the rows with 18 plus signs in [Koza's certificate](https://leapsinbounds.org/constants/hadamard-maxdet-45/), stored in [45.json](../results/maxdet/45.json). Every row and column then has 27 plus signs. This result leaves unrestricted \(g(45)\) open. The analytic inequalities below are exact. All numerical comparisons and finite searches use integer arithmetic in [regular45.py](regular45.py). No novelty priority is claimed.

## Variance bound

Assume \(M\) is nonsingular and regular, with \(s>0\) by global negation. Its Gram \(G=MM^T\) has diagonal 45, row sum \(s^2\), and entries congruent to 1 modulo 4 because the rows have equal weights. Write
\[
 G=44I+J+4K,\qquad K{\bf1}=k{\bf1},\qquad k=(s^2-89)/4.
\]
Here \(J\) is all ones and \(K\) is integral, symmetric and hollow. Put \(S=\operatorname{tr}K^2\), so \(S\ge45|k|\).

For \(x>-1\), \(x-\log(1+x)\ge x^2/(2+4x/3)\). The difference vanishes at zero and its derivative has the sign of \(x^3\) by reducing to a common denominator. For a finite list with \(\sum x_i=0\), Cauchy–Schwarz therefore gives
\[
 -\log\prod(1+x_i)\ \ge\ \frac{V^2}{2V+4W/3},\quad
 V=\sum x_i^2>0,\quad W=\sum x_i^3\le V^{3/2}.
\]

By AM–GM on \({\bf1}^{\perp}\), \(\det G\le s^2\mu^{44}\), where \(\mu=(2025-s^2)/44\). Only \(s=5,7,9\) survive comparison with \(R^2\). For \(s=5,7\), let \(1+x_i\) be the 44 eigenvalues there divided by \(\mu\). The variance is
\[
 V=16(S-k^2-k^2/44)/\mu^2\ge8/3.
\]
Thus the loss in log determinant is at least \(V/(2+4\sqrt V/3)\ge12/19\) by monotonicity and \(\sqrt{8/3}<5/3\). The first three terms of \(\exp(12/19)\) already exceed \(s^2\mu^{44}/R^2\). These comparisons use only products of integers.

## Row sum 9 forces cycles for a challenger

Now \(k=-2\) and \(S=90+E\). The excess \(E=\sum_{ij}(K_{ij}^2+K_{ij})\) is a nonnegative multiple of 4 by symmetry, integrality and zero diagonal. Also \(\det G=(81/36)\,44^{45}\det(I+K/11)\). All eigenvalues of \(I+K/11\) are positive since on the constant vector the eigenvalue is \(9/11\), and off it the matrix agrees with \(G/44\).

If \(E\ge4\), we show
\[
 184\,\operatorname{tr}K^3 < 33(E-2)(90+E).
\]
For \(E\ge76\), use \(\operatorname{tr}K^3\le S^{3/2}\) and \(184^2(90+E)<33^2(E-2)^2\). The difference on the right minus the left is positive and increasing from 76.

For \(4\le E\le72\), write \(K=B-A\) for its nonnegative integer positive and negative parts. Set \(T=\sum B_{ij}\), \(P=\sum B_{ij}^2\), \(b_i=\sum_j B_{ij}\), and \(v_i=\sum_j A_{ij}^2-2\). Since the row sums of \(A\) are \(2+b_i\), we have \(v_i\ge b_i\), \(\sum v_i=E-P\), \(T\le P\), \(T\le E-P\) and \(b_i\le T/2\). Cauchy–Schwarz gives
\[
 \begin{aligned}
 (\operatorname{tr} BA^2)^2
 &\le P\sum_{B_{ij}>0}(2+v_i)(2+v_j)\\
 &\le P\big(4T+2T(E-P)+(E-P)^2\big).
 \end{aligned}
\]
Indeed at most \(b_i\) entries in row \(i\) of \(B\) are positive. Expanding the cube inside the trace and discarding nonpositive terms gives \(\operatorname{tr} K^3\le P^{3/2}+3\operatorname{tr}BA^2\). The function spectral() checks the resulting inequality for every allowed triple \((E,P,T)\), rounding each square root upward by using one plus its integer floor.

Apply the variance bound to the eigenvalues of \(K/11\). Substitution of \(V=S/121\) and \(W=\operatorname{tr}K^3/1331\) gives loss greater than \(46/121\) when \(E>0\). The degree-four partial sum of \(\exp(46/121)\) exceeds \(81\cdot44^{45}/(36R^2)\). Consequently \(\det G\ge R^2\) forces \(E=0\). Then every entry of \(K\) is 0 or \(-1\), so \(-K\) is the adjacency matrix of disjoint simple cycles. The same proof applies to \(M^TM\).

## Cycle partitions

For one cycle of length \(m\), set \(d_m=\det(44I-4A(C_m))\). Then
\[
 d_m=p_m-2\cdot4^m,\qquad p_0=2,\quad p_1=44,\quad p_m=44p_{m-1}-16p_{m-2}.
\]
Indeed each cyclic-shift eigenvalue \(z\) with \(z^m=1\) contributes \(44-4(z+z^{-1})\). Factor this as \((a-4z)(a-4/z)/a\) for a root of \(a^2-44a+16=0\). Multiplication gives the formula with \(p_m=a^m+(16/a)^m\).

For a partition of 45 into cycle lengths, \(\det G=(81/36)\prod d_m\). In cycles() enumeration leaves equality at \((15,15,15)\). A strict improvement requires \((m,45-m)\) for \(15\le m\le22\), or \((45)\). Since eigenvalue 36 has multiplicity the number of cycles minus one (the constant eigenvalue is replaced by 81), both Grams have the same number of cycles.

Two cycles are impossible. Exactly one has even length on each side, so eigenvalue 52 is simple on each side. Its eigenvector is alternating on the even cycle and zero elsewhere. The two even lengths agree since \(M\) intertwines the Grams and the cycle decomposition is determined by the spectrum. To see the latter, recover the adjacency spectrum by replacing 81 with 36 and applying \(x\mapsto(44-x)/4\). In a union of cycles the trace of the \(h\)-th adjacency power counts closed walks of length \(h\). After subtracting previously determined shorter cycles, every remaining vertex contributes the same number of zero-displacement walks and each cycle of length \(h\) contributes \(2h\) extra walks. This determines the multiplicities inductively. The two alternating vectors thus have equal norms, and \(M\) must send one to an integer multiple of the other whose multiplier squares to 52, impossible.

## One cycle and CRT exhaustion

Order rows and columns independently around their cycles. As \(JM=MJ\), intertwining the two Grams gives \(AM=MA\) for the same cycle adjacency \(A\). In coordinates \(u=i+j,\ v=i-j\bmod45\) this says
\[
 f(u+1,v+1)-f(u+1,v-1)=f(u-1,v+1)-f(u-1,v-1).
\]
The coordinate map is bijective and steps of 2 generate the full cyclic group. Hence differences in the second coordinate are independent of the first, giving \(f(u,v)=g(u)+h(v)\). If both summands varied there would be at least three values by taking their minima and maxima. Thus the matrix is circulant up to reversal.

With \(X\) the 18 minus positions in a generating row, the required intersection counts \(|X\cap(X+j)|\) are 6 for \(j=\pm1\), 7 for all other nonzero shifts, and 18 at zero. Compress \(X\) to counts in residue classes modulo \(d=9,5\). Autocorrelation of the counts at lag \(j\) equals the sum of intersection counts over shifts congruent to \(j\) modulo \(d\). The zero-lag target is \(11+7(45/d)\) and the positive half-lag targets are \(7(45/d)-[j=1]\).

The routine compressed() exhausts those counts with sum 18, bounding the remaining square sum by Cauchy–Schwarz below and the entry cap times the remaining sum above. By the Chinese remainder theorem the two rotations are independent. Reflection acts on both at once, so it is used only modulo 9. Two representatives remain on each side. The function cyclic() enumerates all binary \(9\times5\) tables with those margins, lifting cell \((i,j)\) to \(10i-9j\bmod45\). It tests 177,980 lifts by integer shifts and population counts. None satisfies all 22 half-lag equations. This excludes the last case for strict improvement.
