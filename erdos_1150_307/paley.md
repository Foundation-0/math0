# Hadamard rows at orders 20, 24, 28 and 32

The row with the largest merit factor can differ from the row with the smallest maximum modulus. At order 20 in the Paley matrix below, row 15 minimises the autocorrelation energy, while row 13 has the smallest peak. The latter comparison is over the entire unit circle.

Each pair below consists of inequivalent Hadamard matrices. The flatness measurements use the displayed column order and signs. Signing the columns can turn any one row into any prescribed sign sequence, so the measurements describe these representatives. They give finite examples relevant to [Erdős #1150](https://www.erdosproblems.com/1150), where the polynomial degree is one less than the row length.

## Exact comparisons

For a sign row $a$ of length $N$ let $P(z)=\sum_{j=0}^{N-1}a_jz^j$, $X=|P|^2/N$ and $C_s=\sum_{j=0}^{N-s-1}a_ja_{j+s}$. Use normalised circle measure and write $E=\sum_{s=1}^{N-1}C_s^2$ and $F=N^2/(2E)$. The table uses three separate optimisations, with zero-based row indices in parentheses.

* $E$ is the least energy and $F$ the corresponding largest merit factor.
* $K$ encloses the smallest peak over the rows. In each case
  $$(2K-1)/8192\le\min_a\max_{|z|=1} X(z)<(2K+1)/8192.$$
  The indices give all rows in this lowest interval.
* $B$ is the largest certified lower bound from the sixth-moment calculation below, in units of $1/10000$. Each listed row satisfies $\|P\|_1/\sqrt N\ge B/10000$. This column compares certificates, without asserting optimality for the actual means.

| Order | Matrix | $E$ (row) | $F$ | $K$ (row) | $B$ (row) |
|---|---|---|---|---|---|
| 20 | P19 | 38 (15) | $100/19$ | 8080 (13) | 9437 (15) |
| 20 | W5 | 70 (12) | $20/7$ | 8663 (0) | 8983 (13) |
| 24 | P23 | 60 (17) | $24/5$ | 8359 (17) | 9351 (17) |
| 24 | D11 | 228 (20, 21) | $24/19$ | 13075 (20, 21) | 7957 (20, 21) |
| 28 | P13 | 246 (18) | $196/123$ | 11971 (17) | 8336 (18) |
| 28 | W7 | 114 (1, 5) | $196/57$ | 9248 (18) | 9189 (5) |
| 32 | P31 | 96 (21) | $16/3$ | 7533 (11) | 9436 (21) |
| 32 | S32 | 1456 (30, 31) | $32/91$ | 34141 (30, 31) | 5756 (30, 31) |

## Quadratic characters, Gauss sums and Parseval

Use the Paley construction over a prime field. Index the conference matrix by $\infty,0,1,\ldots,p-1$ in that order. Let $\chi$ be the quadratic character extended by $\chi(0)=0$, put $e=\chi(-1)$, and set

$$
Q_{ij}=\chi(i-j),\qquad
C=\begin{pmatrix}0&\mathbf1^\top\\ e\mathbf1&Q\end{pmatrix}.
$$

Write $\zeta=\exp(2\pi i/p)$ and $G(t)=\sum_x\chi(x)\zeta^{tx}$. We have $G(0)=0$. For $t\ne0$, substitution $x=uy$ in the squared modulus gives

$$
|G(t)|^2=\sum_{u\ne0}\chi(u)\sum_{y\ne0}\zeta^{t(u-1)y}
=(p-1)-\sum_{u\ne0,1}\chi(u)=p.
$$

Thus convolution by $\chi$ annihilates constants and multiplies the squared norm of every mean-zero vector by $p$, by Parseval’s identity for the finite Fourier transform. Equivalently $QQ^\top=pI-\mathbf1\mathbf1^\top$. The border gives $CC^\top=pI$ and $C^\top=eC$.

For $p=11,19,23,31$ we have $e=-1$ and the matrix labelled $\mathrm{P}p$ is $I+C$ of order $p+1$ (type I). For $p=13$ we have $e=1$. Put $U=C+I$, $V=C-I$ and take P13 of order 28 (type II) to be

$$
\begin{pmatrix}U&V\\ V&-U\end{pmatrix}.
$$

The blocks commute, are symmetric and satisfy $U^2+V^2=2(p+1)I$. These identities prove the required orthogonality. The Gauss sums also give an exact grid check for type I. Delete the border column from a finite row indexed by $i$. Its polynomial at $\zeta^t$ is $\zeta^{it}(1+G(-t))$. Since $\overline{G(t)}=eG(t)$, its squared modulus is $p+1$ for $t\ne0$ and $1$ at $t=0$. The peak table retains the border and accounts for every point between grid samples.

D11 is the Kronecker product of $H_2=\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)$ with P11, and S32 is $H_2^{\otimes5}$. Orthogonality follows by the product rule for Kronecker products.

## Two Williamson matrices

A word $w$ of length $k$ specifies the circulant with entry $w_{(j-i)\bmod k}$ at $(i,j)$. Use the following four words for $A,B,C,D$.

| Matrix | $A$ | $B$ | $C$ | $D$ |
|---|---|---|---|---|
| W5 | `+----` | `+----` | `+-++-` | `++--+` |
| W7 | `+------` | `+--++--` | `+-+--+-` | `++----+` |

The four circulants are symmetric and commute. For each nonzero cyclic shift their four periodic correlations sum to zero, as verified directly in the first program. Thus $A^2+B^2+C^2+D^2=4kI$, and block multiplication verifies the Hadamard identity for

$$
\begin{pmatrix}
A&B&C&D\\
-B&A&-D&C\\
-C&D&A&-B\\
-D&-C&B&A
\end{pmatrix}.
$$

## Checking inequivalence

For every four-element subset $S$ of the rows form
$h(S)=|\sum_j\prod_{i\in S}H_{ij}|$. Its distribution survives row and column permutations and sign changes. The following table gives the counts at each possible value seen in the eight examples.

| Matrix | 0 | 4 | 8 | 12 | 20 | 24 | 32 |
|---|---|---|---|---|---|---|---|
| P19 | 0 | 4560 | 0 | 285 | 0 | 0 | 0 |
| W5 | 0 | 4560 | 0 | 285 | 0 | 0 | 0 |
| P23 | 6072 | 0 | 4554 | 0 | 0 | 0 | 0 |
| D11 | 6600 | 0 | 3960 | 0 | 0 | 66 | 0 |
| P13 | 0 | 18200 | 0 | 2184 | 91 | 0 | 0 |
| W7 | 0 | 18032 | 0 | 2436 | 7 | 0 | 0 |
| P31 | 16120 | 0 | 19840 | 0 | 0 | 0 | 0 |
| S32 | 34720 | 0 | 0 | 0 | 0 | 0 | 1240 |

At order 20 let $\mathcal B$ be the 285 quadruples with $h(S)=12$. Count unordered pairs of distinct $S,T\in\mathcal B$ for which the symmetric difference $S\triangle T$ also belongs to $\mathcal B$. This is invariant because row permutations preserve symmetric difference. The counts are 1710 for P19 and 3960 for W5, distinguishing that pair as well. The comparison makes no claim of a full classification.

## Circle moments and the mean modulus

Parseval gives $\int X=1$ and $m=\int X^2=1+2E/N^2$ by expanding $|P|^2$ in its Fourier coefficients $C_{|s|}$. The sixth moment gives $t=\int X^3$ with

$$
N^3t=N^3+6NE+6\sum_{j,k\ge1,\ j+k<N} C_j C_k C_{j+k}.
$$

Indeed the constant term comes from three zero frequencies, one zero frequency and an opposite pair, or two frequencies of one sign and their opposite sum. Independently, $N^2m$ and $N^3t$ are the squared coefficient norms of $P^2$ and $P^3$.

For each row let $k$ be its peak index on the same scale as $K$. Take $v$ to be the first multiple of $1/1024$ strictly above $\sqrt{(2k+1)/8192}$. Choose $u$ by rounding $\sqrt{(v^2m-t)/(v^2-m)}$ down to a multiple of $1/1024$, with minimum $1/1024$. Before rounding, its square is the mean of $X$ under weight $X(v^2-X)$. Both programs verify $0<u<v$.

For $0<x\le v^2$, the quadratic
$$
q(x)=\frac1u-\frac{x-u^2}{2u^3}
+\frac{v+2u}{2u^3v(u+v)^2}(x-u^2)^2
$$
satisfies $q(x)\le x^{-1/2}$. Replacing $v$ in the last coefficient by $\sqrt x$ gives equality by expansion, and that coefficient decreases with its positive argument. Consequently $\sqrt X\ge Xq(X)$ even at zero. Integrate and round the result down in units of $1/10000$ to obtain the certificate. In each table row the displayed $B$ satisfies
$B^2(N^2+2E)>10^8 N^2$, so the certificate exceeds even the best lower bound from $\int\sqrt X\ge1/\sqrt m$ by Hölder across that matrix.

## Two independent peak enclosures

With $x=\cos\theta$ the squared modulus is the polynomial
$R(x)=N+2\sum_{s=1}^{N-1}C_s T_s(x)$, where $T_s(\cos\theta)=\cos(s\theta)$. The first program writes $R(2y-1)$ in the Bernstein basis on $[0,1]$. To obtain the coefficients, put $y=z/(1+z)$ and use
$$
(1+z)^s T_s((z-1)/(z+1))
=\sum_{j=0}^s(-1)^{s-j}\binom{2s}{2j}z^j,
$$
the real part of $(\sqrt z+i)^{2s}$. Elevation to degree $N-1$ multiplies the numerator by $(1+z)^{N-1-s}$. Dividing the resulting coefficients by the corresponding binomial coefficients gives the Bernstein control values. Their maximum bounds the polynomial from above, and the endpoints give lower bounds. Midpoint subdivision uses de Casteljau's algorithm with integer scaling.

The second program evaluates $P(x+i\sqrt{1-x^2})$ by symbolic Horner multiplication, squares both components and combines them. It centres the resulting polynomial on each subinterval by affine substitution with local variable in $[-1,1]$. The constant term is a sample, and adding the absolute values of all other coefficients gives an upper bound. The two child substitutions are $x\mapsto(x\pm1)/2$ in this local variable.

In each program a sample of $X$ fixes a candidate index $k=\lfloor4096X+1/2\rfloor$. Keep the largest candidate found so far. Discard an interval only if the upper bound there is strictly less than $(2k+1)/8192$ after normalisation. At termination the retained sample supplies the lower endpoint and every discarded interval satisfies the final upper bound. An unresolved subdivision raises an error.

Run both programs with Python's standard library.

```sh
python -I -B paley.py > paley.json
python -I -B paley_oracle.py > paley_oracle.json
cmp paley.json paley_oracle.json
```

Each record contains the order, a SHA-256 digest of row-major bytes ($+1$ maps to zero, $-1$ to one), the quadruple histogram, the order-20 pair count where applicable, and the array of row records $[E,N^3t,k,\lfloor10000\int Xq(X)\rfloor]$. The first program checks row orthogonality using bit differences. The second constructs entries independently, using Euler's criterion for the character, and checks column orthogonality by dot products.
