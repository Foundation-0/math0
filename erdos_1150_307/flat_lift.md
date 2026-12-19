# Simultaneous flatness in a Hadamard matrix

Any single row of a Hadamard matrix can be turned into any sign sequence by signing the columns. What survives when the same column operations must work for several rows?

Write $P_x(z)=\sum_{j=0}^{N-1}x_jz^j$ for the polynomial of a sign row $x$. A signed permutation of the columns acts on the right by a matrix with one nonzero entry, equal to $1$ or $-1$, in each row and column. It preserves the Hadamard identity $AA^\top=NI$.

**Theorem.** Let $L=\log N$ denote the natural logarithm. For every sufficiently large Hadamard order $N$, set

$$
h=\lfloor N/L^2\rfloor,\qquad M=N-h,\qquad
k=\left\lfloor\tfrac12\log_2 N - 3\log_2 L\right\rfloor .
$$

Given any real Hadamard matrix $A$ of order $N$ and any length-$M$ sign polynomial $P$ with $\|P\|_\infty\le 2\sqrt M$, one signed column permutation produces $k$ distinct rows $x_i$ and integers $0\le t_i<h$ satisfying

$$
\max_{1\le i\le k}\ \sup_{|z|=1}
\left|P_{x_i}(z)-z^{t_i}P(z)\right|
\le C\sqrt{N/L}.
\tag{1}
$$

Here $C$ is absolute. The permutation may depend on the selected rows, the matrix and the polynomial. In fact, a proportion $1-o(1)$ of the ordered $k$-tuples of distinct rows admit a permutation satisfying (1).

## What the transfer does and does not prove

Estimate (1) is unconditional. Everything below about maxima and flatness of the rows $x_i$ is **conditional on a seed**, a sign polynomial $P$ of length $M$ with the stated flatness. This repository neither proves nor cites a verified source for either seed. The two papers that were previously named here by title and date have been removed, because they cannot be identified or checked from the repository.

* **(S1), one-sided seed.** For the lengths $M=N-\lfloor N/L^2\rfloor$ that occur, there are sign polynomials with $\|P\|_\infty\le(1+o(1))\sqrt M$.
* **(S2), two-sided seed.** For those lengths, there are sign polynomials with $\sup_{|z|=1}\left|\,|P(z)|/\sqrt M-1\right|=o(1)$.

(S2) implies (S1), and either implies the norm hypothesis $\|P\|_\infty\le2\sqrt M$ of the theorem for large $M$.

**Consequence of (S1).** Since $\|P_{x_i}\|_\infty\le\|P\|_\infty+C\sqrt{N/L}$,

$$
\max_i\|P_{x_i}\|_\infty=(1+o(1))\sqrt N .
$$

Parseval supplies the lower bound $\sqrt N$ on each maximum.

**Consequence of (S2).** Likewise

$$
\max_i\ \sup_{|z|=1}\left|
\frac{|P_{x_i}(z)|}{\sqrt N}-1\right|=o(1).
$$

Both deductions use $M/N\to1$. The rate in (1) measures the extra cost of imposing a common Hadamard matrix.

**Relation to [Erdős problem 1150](https://www.erdosproblems.com/1150).** That problem is listed as open. A seed (S1) for infinitely many lengths $M$ would by itself answer it negatively, with $n=M-1$ and $\sqrt{n+1}/\sqrt n\to1$, and no Hadamard matrix is needed for that step. So the transfer gives no independent evidence about Erdős 1150. It would show only that such a seed can be placed simultaneously in $k$ rows of a Hadamard matrix. Establishing (S1) or (S2) requires a source that is not part of this repository.

## Proof

### 1. The invariant of a common column operation

In a $k\times N$ sign array, identify a column $v$ with $-v$. There are $m=2^{k-1}$ classes. Two such arrays differ by a signed column permutation exactly when their counts in each class agree. Indeed, match the columns within each class and choose the sign of each match.

For an array $B$, put

$$
b_S(B)=\frac1N\sum_{j=0}^{N-1}\prod_{i\in S} B_{ij}
\qquad (S\subseteq\{1,\dots,k\}).
$$

For a representative $v$ of a class with count $n_v$, character inversion gives

$$
\frac{m n_v}{N}=1+
\sum_{\substack{S\ne\varnothing\\ |S|\ \mathrm{even}}}
b_S(B)\prod_{i\in S}v_i.
\tag{2}
$$

This follows by expanding the indicators of $v$ and $-v$ and adding them. Thus a bound on the sum of absolute nonconstant even moments controls every **relative** count error.

Sample $k$ rows of $A$ independently and uniformly with replacement. For every nonempty $S$,

$$
\mathbb E b_S^2
=\frac1{N^2}\sum_{j,\ell}
\left(\frac1N\sum_r A_{rj}A_{r\ell}\right)^{|S|}
=\frac1N
$$

by column orthogonality. The expected sum in absolute values in (2) is at most $m/\sqrt N\le L^{-3}$. With probability at least $1-L^{-1}$ it is at most $L^{-2}$. On this event the rows are distinct, since a repeated pair would have moment one. This also gives the claimed proportion after conditioning on distinctness. Fix any such tuple and denote its counts by $a_v$.

### 2. Many shifts of a single polynomial

Append $h$ independent fair signs to the coefficients of $P$, obtaining a word $u$ of length $N$. Its cyclic shift to the right by any $0\le t<h$ has polynomial

$$
U_t(z)=z^tP(z)+R_t(z).
$$

Only appended signs can wrap around, so $R_t$ is a sum of $h$ independent fair signs times distinct monomials. There is a choice of the signs for which

$$
\max_{0\le t<h}\|R_t\|_\infty=O(\sqrt{hL}).
\tag{3}
$$

Indeed, at each of the $N^2$ equally spaced points on the circle, the real and imaginary components each have tail probability at most $2\exp(-s^2/(2h))$ beyond absolute value $s$, by Hoeffding's inequality. A union bound over both components, all points and all shifts suffices with $s=4\sqrt{hL}$. The derivative in the angle of any such polynomial is bounded by $\sum_{j<N}j<N^2$, so passing from the grid to the circle costs $O(1)$. Fix this word. In particular $\|U_0\|_\infty\le 3\sqrt N$ for large $N$.

Use indices modulo $N$ and put $c_d=N^{-1}\sum_j u_j u_{j+d}$. With $\zeta=e^{2\pi i/N}$, finite Fourier orthogonality gives

$$
\sum_{d=0}^{N-1}c_d^2
=\frac1{N^3}\sum_{r=0}^{N-1}|U_0(\zeta^r)|^4
\le 9,
\tag{4}
$$

since $\sum_r |U_0(\zeta^r)|^2=N^2$.

Now form an array $B$ from $k$ independent shifts $t_i$ uniform in $\{0,\ldots,h-1\}$. For even $q=|S|\ge2$, set $K_{j\ell}=h^{-1}\sum_{t<h}u_{j-t}u_{\ell-t}$. Since $|K_{j\ell}|\le1$,

$$
\mathbb E b_S(B)^2
=\frac1{N^2}\sum_{j,\ell} K_{j\ell}^{q}
\le\frac1{N^2}\sum_{j,\ell} K_{j\ell}^{2}
=\frac1{h^2}\sum_{s,t<h}c_{s-t}^{2}
\le\frac9h.
$$

For each fixed $t$, the residues $s-t$ in the last sum are distinct. The expected sum of absolute moments in (2) is therefore at most $3m/\sqrt h=O(L^{-2})$. Choose shifts attaining at most this bound. Write $n_v$ for the resulting counts. With an absolute $\delta=O(L^{-2})$ we now have simultaneously

$$
(1-\delta)N/m\le a_v,n_v\le(1+\delta)N/m
\quad\text{for every class }v.
\tag{5}
$$

### 3. Correcting the counts while controlling every frequency

Set $\rho=3\delta<1$ for large $N$. In each class retain a uniform subset of $r_v=\lfloor(1-\rho)n_v\rfloor$ columns, independently across classes. By (5), $r_v\le a_v$. There are

$$
D=N-\sum_v r_v\le\rho N+m=O(N/L^2)
$$

vacancies. Fill them in any fixed order with $a_v-r_v$ copies of each representative $v$, giving every copy a fresh independent fair overall sign. The counts are now exact. Denote the resulting row polynomials by $Q_i$.

Let $T_i$ be the polynomial from the retained entries alone, with zeros elsewhere. Each old entry in class $v$ survives with probability $r_v/n_v$. Hence

$$
\left\|\mathbb E T_i-(1-\rho)U_{t_i}\right\|_\infty
\le\sum_v |r_v-(1-\rho)n_v|\le m.
\tag{6}
$$

At a fixed grid point and row, reveal the $D$ deleted positions by uniform sampling without replacement within each class. The Doob martingale for a real or imaginary component of $T_i$ has differences bounded by two. Indeed, two possible next deletions can be coupled by transposing those positions in the rest of the sample. The final retained sums then differ by at most one exchange of entries in $[-1,1]$. Azuma's inequality bounds the probability of deviation beyond $s$ by $2\exp(-s^2/(8D))$. Conditional on the deletions, the sum of the fresh entries satisfies the same bound by Hoeffding's inequality. If $D=0$ both deviations vanish.

A union bound over $kN^2$ tests for each component and each sum, with $s=8\sqrt{DL}$ for $D>0$, gives a realisation with

$$
\max_i\|Q_i-(1-\rho)U_{t_i}\|_\infty
=O(\sqrt{DL}+m+1).
$$

Here we used (6) and the same grid estimate as in (3), now with coefficients bounded by two. Combining this with (3) bounds the error relative to $z^{t_i}P$ by

$$
O\left(\sqrt{DL}+m+1+\sqrt{hL}+\rho\sqrt N\right)
=O\left(\sqrt{N/L}\right).
$$

The class counts give the common signed permutation by Step 1. This proves (1), with the same error for all the tuples retained in Step 1.

## Tensor powers

Fix any real Hadamard matrix $B$ of order $b\ge2$, for example either of the order-16 matrices in the finite comparison. Let $N=b^r$. For each fixed positive integer $d$, one signed column permutation of $B^{\otimes r}$ gives at least $c_{b,d}(\log N)^d$ simultaneously ultraflat rows as $r\to\infty$, if the two-sided seed (S2) holds. The one-sided seed (S1) gives the corresponding bound on the maxima.

Indeed, split the $r$ factors into $d$ groups whose sizes differ by at most one. Apply (1) to each group and take the tensor product of their signed permutations. All combinations of selected rows occur, and the identity

$$
P_{x\otimes y}(z)=P_x(z^{|y|})P_y(z)
$$

for a row $y$ of length $|y|$ multiplies the normalised bounds on the circle. For fixed $d$ the product still tends uniformly to one in the two-sided case. Each group supplies $\Omega_{b,d}(\log N)$ rows.

A diagonal choice gives a single sequence of permutations whose number of selected rows grows faster than every fixed power of $\log N$. For each $d\ge2$ choose increasing thresholds $r_d\to\infty$ so that for every $r\ge r_d$ the $d$-group construction gives error at most $1/d$ after normalisation and at least $(\log N)^{d-1}$ rows. Use it for $r_d\le r<r_{d+1}$. This argument supplies no fixed positive power of $N$.

## Merit factors

For a length-$N$ sign row set $C_s=\sum_{0\le j<N-s} x_j x_{j+s}$ and $F=N^2/(2\sum_{s=1}^{N-1} C_s^2)$. With normalised circle measure,

$$
1+F^{-1}=\frac{\|P_x\|_4^4}{N^2}
\le \frac{\|P_x\|_\infty^2\|P_x\|_2^2}{N^2}
=\frac{\|P_x\|_\infty^2}{N}.
$$

Thus even the one-sided conclusion forces the minimum merit factor among all selected rows to tend to infinity. The cyclic correlations in (4) served only to select shifts. The merit factor here uses aperiodic correlations.

For completeness, the one-sided input also settles convergence in every fixed finite positive moment for the selected rows. Write $Y=|P_x|/\sqrt N$ and $b=\|Y\|_\infty$. From $Y^2\le bY$ and Parseval,
$$
1/b\le\int Y\le1,\qquad \int (Y-1)^2\le2(1-1/b).
$$
As $b\to1$ uniformly over the selected rows, the bounded functions $Y$ thus converge to one in measure uniformly over those rows. Splitting at $|Y-1|=\varepsilon$ and using uniform continuity of $y^p$ on $[0,2]$ gives $\int Y^p\to1$ for each fixed $p>0$.
