# Which periodic points have the same readings?

For the golden map, the entire square grid of denominator 32 can be read without ambiguity, yet two consecutive readings can lose a factor of 1,145 on the continuous torus. The difference comes from the order of the points that give two zero readings. That order is odd, so the grid misses them all except the origin.

## The return set

Write $\mathbb T=\mathbb R/\mathbb Z$. Fix an integer $m$, a sign $\varepsilon=\pm1$ and a positive time $n$. Put

$$
M=\begin{pmatrix}m&-\varepsilon\\1&0\end{pmatrix},\qquad
B_n=M^n-I,\qquad K_n=\ker(B_n:\mathbb T^2\to\mathbb T^2).
$$

The map has characteristic polynomial $X^2-mX+\varepsilon$. Changing a logarithm base only rescales a continuous coordinate. Multiplying by a root of this polynomial acts on two integer coefficients. That action gives the return problem its arithmetic.

Define $U_0=0$, $U_1=1$, $U_{j+2}=mU_{j+1}-\varepsilon U_j$. Take $C_0=1$, $C_{j+1}=-\varepsilon U_j$ and $V_j=2C_j+mU_j$. The quadratic relation gives

$$
M^n=C_n I+U_n M,\quad
\Delta_n=\det B_n=1+\varepsilon^n-V_n,\quad
d_1=g_n=\gcd(C_n-1,U_n).
$$

**Theorem 1.** The Smith factors are $d_1$ and $d_2=|\Delta_n|/d_1$ when $d_1>0$. Use $(0,0)$ when $d_1=0$. Here is the full table, with $s=\gcd(m,2)$ and $D=m^2-4\varepsilon$. Absolute values keep the factors nonnegative for negative traces.

| Time | Condition | $d_1$ | $d_2$ |
|:---|:---|:---|:---|
| $2r$ | $\varepsilon^r=-1$ | $\lvert V_r\rvert$ | $\lvert V_r\rvert$ |
| $2r$ | $\varepsilon^r=1$ | $s\lvert U_r\rvert$ | $\lvert D\rvert\lvert U_r\rvert/s$ |
| $2r+1$ | $\varepsilon=1$ | $w=\lvert U_{r+1}+U_r\rvert$ | $\lvert m-2\rvert w$ |
| $2r+1$ | $\varepsilon=-1$ | $b$ | $\lvert V_{2r+1}\rvert/b$ |

Here $b=2$ if $m$ is odd and $3\mid n$, and $b=1$ otherwise. For $\varepsilon=-1$ the first factor is precisely $\gcd(U_n,U_{n-1}-1)$. Using that minus sign for both families would already fail at $m=4,\varepsilon=1,n=2$, where the factors are $(2,6)$.

To see the integral reduction, set $c=C_n-1$, $u=U_n$. The two entries of the bottom row of $B_n$ are $u,c$. They generate all four entries over the integers. For $g=\gcd(c,u)>0$ write $(c,u)=g(p,q)$ and choose $px+qy=1$. Put $t_0=(p+mq)y-\varepsilon qx$. Then

$$
\begin{pmatrix}0&1\\1&-t_0\end{pmatrix}
B_n
\begin{pmatrix}y&p\\x&-q\end{pmatrix}
=\operatorname{diag}\big(g,g(p^2+mpq+\varepsilon q^2)\big).
$$

Both changes of basis have determinant $-1$. A sign change makes the second factor positive when it is negative. If $g=0$, the whole matrix vanishes.

For even time, multiply $B_{2r}$ on the left by $M^{-r}$. The result is $V_r I$ if $\varepsilon^r=-1$ and $U_r(2M-mI)$ otherwise. For odd time and positive sign, the same operation gives $(U_{r+1}+U_r)(M-I)$. These three reductions give the first three rows, including zero factors.

For odd time and negative sign, $M^n\equiv I\bmod g_n$ forces $-1\equiv1\bmod g_n$ by determinants. Modulo two, the matrix has order three for odd $m$ and two for even $m$. This gives the last row.

Write $\mathbb T[d]=\{x:dx=0\}$. The right change of basis identifies $K_n$ with $\mathbb T[d_1]\times\mathbb T[d_2]$. A positive factor contributes a cyclic group of that order. A zero contributes a circle. Thus $|K_n|=|\Delta_n|$ only when $\Delta_n\ne0$. For negative times use $B_{-n}=-M^{-n}B_n$. Time zero fixes the whole torus.

A denominator $q>0$ returns as an entire square grid exactly when $q\mid d_1$. The same criterion holds for the point $(p/q,0)$ in lowest terms since the first column has gcd $d_1$. The axis spacing is $1/d_1$ when $d_1>0$. The count on the $q$-grid is $\gcd(q,d_1)\gcd(q,d_2)$.

## The observation

**Theorem 2.** Choose coprime integers $a,b$ and $au+bv=1$. Observe $\ell(z)=ax+by$ and $\ell(Mz)$ for $z=(x,y)$. Every nonempty set of points in $K_n$ with the same readings is a translate of a single subgroup. Define

$$
R=b^2+mab+\varepsilon a^2,\qquad t=v(mb+\varepsilon a)-ub,
$$

$$
h_n=\gcd(R,t^n-1)=\gcd(R,C_n-1+tU_n).
$$

That subgroup consists exactly of $(b,-a)s$ with $s\in\mathbb T[h_n]$. Thus the readings determine the state precisely when $h_n=1$. For positive $h_n$ the subgroup has $h_n$ points. For $h_n=0$ it is a circle. On the $q$-grid each observed pair has $\gcd(q,h_n)$ preimages in the return set.

The first zero reading forces $z=(b,-a)s$ with unique parameter $s=vx-uy$. In the integer basis with columns $w=(b,-a)$ and $f=(u,v)$ one has $Mw=tw+Rf$. Hence the second reading is $Rs$. Once it vanishes, iteration multiplies the parameter by $t$. The return condition becomes $(t^n-1)s=0$.

This gives a reason further readings cannot recover the missing state. Every later reading still vanishes on this subgroup. A function of the state can be computed from the two readings exactly when it is constant on these translates. Indeed, that condition lets one assign the same value to any representative of each observed pair.

Changing the Bézout pair changes $t$ by a multiple of $R$. The identity $t(m-t)\equiv\varepsilon\bmod R$ proves the second gcd formula by the recurrence for $U_n$. The two Smith factors bound the loss when $d_1>0$.

$$
\gcd(R,d_1)\mid h_n\mid\gcd(R,d_2).
$$

For the upper bound, multiply $c+ut$ by $c+u(m-t)$. The first term is divisible by $h_n$, the second by $d_1$. Their product differs from $\Delta_n$ by $u^2(t(m-t)-\varepsilon)$, also divisible by $d_1h_n$. The lower bound follows from the common divisor of $c,u$.

### A sharp failure at time four

Take $(m,\varepsilon)=(1,-1)$ and $(a,b)=(23,31)$. Choosing $(u,v)=(-4,3)$ gives $R=1145=5\cdot229$ and $t=148$. The orders of 148 modulo 5 and 229 are 4 and 114. Reducing the exponent modulo 228 gives

$$
h_n=5^{[4\mid n]}229^{[114\mid n]}.
$$

| $n$ | $(d_1,d_2)$ | Fixed points | Points per pair | Distinct pairs |
|:---|:---|---:|---:|---:|
| 1 | $(1,1)$ | 1 | 1 | 1 |
| 2 | $(1,1)$ | 1 | 1 | 1 |
| 3 | $(2,2)$ | 4 | 1 | 4 |
| 4 | $(1,5)$ | 5 | 5 | 1 |
| 8 | $(3,15)$ | 45 | 5 | 9 |
| 12 | $(8,40)$ | 320 | 5 | 64 |
| 20 | $(55,275)$ | 15,125 | 5 | 3,025 |
| 24 | $(144,720)$ | 103,680 | 5 | 20,736 |

At time four, $0$ and $(2,-1)/5$ give equal readings. The numerators of the two readings are 15 and 85, both divisible by five. The point returns because $M^4(2,-1)-(2,-1)=(5,5)$. This is the first positive failure. The probe $(1,0)$ has $R=-1$ and separates the same five points.

## Distance between indistinguishable points

**Theorem 3.** For $\varepsilon=-1$, $m\ne0$, let $h=h_n>0$. The differences lift to vectors $(x,y)/h$ where $ax+by\equiv0\bmod h$. Conversely, the Bézout basis above puts every such numerator on the line spanned by $w$ modulo $h$. For every nonzero numerator,

$$
4h^2\le (m^2+4)(x^2+y^2)^2.
$$

Indeed $Q=x^2-mxy-y^2$ is divisible by $h$ because $Q(w)=R$. It cannot vanish on a nonzero integer vector. If $|x|<|y|$, then $(mx+y)y=x^2$ gives a smaller solution $(mx+y,x)$. If $|y|<|x|$, use $(x-my)x=y^2$. Equality of absolute values would force $m=0$ or the zero vector. The remaining inequality follows from the square

$$
(m^2+4)(x^2+y^2)^2-4Q^2
=\big(m(x^2-y^2)+4xy\big)^2.
$$

For the golden probe, each witness reaches the smallest integer $S$ allowed by $5S^2\ge4h^2$. None represents the origin. The metric is ordinary Euclidean distance minimised over integer translates.

| $h$ | Witness $(x,y)$ | $S=x^2+y^2$ | Minimum squared distance |
|:---|:---|---:|:---|
| 5 | $(2,-1)$ | 5 | $5/5^2$ |
| 229 | $(14,-3)$ | 205 | $205/229^2$ |
| 1,145 | $(8,31)$ | 1,025 | $1025/1145^2$ |

## Cyclic digits

**Theorem 4.** For a positive length $n$, take binary words with no adjacent ones, including across the join. Read the powers cyclically in base $\varphi=(1+\sqrt5)/2$. Two distinct words with the same residue modulo $\varphi^n-1$ can occur only at even length. Their Hamming distance, the number of changed digits, is $n/2$ or $n$. The smaller value is attained.

To see the carry rule, index powers by $X=\varphi^{-1}$, so $1+X-X^{-1}=0$. In the ring $\mathbb Z[X,X^{-1}]/(X^n-1)$ equal residues mean that the difference polynomial is a multiple of $1+X-X^{-1}$. This follows by multiplying the relation by $X$ to get the monic polynomial $X^2+X-1$.

For cyclic carry coefficients $c_i$, the digit differences are $d_i=c_i+c_{i-1}-c_{i+1}$. The digit rule gives $|d_i|\le1$ and $|d_i+d_{i+1}|\le1$. The formal proof derives $c_{i+2}=c_i$, hence $d_i=c_i$. If $n$ is odd the sequence is constant and the adjacent bound forces zero.

For even $n$, the only nonzero patterns alternate a sign with zero or alternate opposite signs. The first forces one word to be zero and the other alternating. The second exchanges the two alternating words. All three words share one residue. Reversing the order of powers preserves these distances.

The number of legal cyclic words is $V_n$ at the golden parameters, by taking the trace of the two-state transition matrix $M^n$. Merging the three exceptional words at even length gives $V_n-2$. Those two counts agree with $|\Delta_n|$. The quotient $\mathbb Z^2/B_n\mathbb Z^2$ maps to $K_n$ by $z\mapsto B_n^{-1}z\bmod\mathbb Z^2$ in this nonsingular case.
