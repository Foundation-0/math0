# A finite witness against the Mertens bound

Suppose that $M(n)^2\le n$ for every positive integer $n$. The argument below would force a particular trigonometric sum to be at most one in absolute value. At height $T=600$ the [integer verifier](../ingham.py) instead gives

$$
\frac{1010284}{10^6}< H(y) < \frac{1010967}{10^6}.
$$

Here $y$ is the rational phase in the certificate. Its size has no direct interpretation as an integer at which to evaluate $M$. This is an indirect disproof, in the tradition of [Odlyzko and te Riele, §2](https://ir.cwi.nl/pub/1823/1823D.pdf). The [summatory calculations](summatory.md) give a separate, explicit violation of von Sterneck's stronger bound.

The mathematical argument uses classical analysis. All numerical premises below can be checked using integers. The finite checks accompany a written proof, with the standard analytic theorems used in that proof stated where they enter.

## Why the bound would survive smoothing

Set $q(u)=e^{-u/2}M(e^u)$ for $u\ge0$ and zero otherwise. Under the hypothesis, $|q|\le1$ and, for $s=1/2+z$,

$$
\int_0^\infty q(u)e^{-zu}\,du=\frac{1}{s\zeta(s)}\qquad(\Re z>0).
$$

Termwise integration gives the identity for $\Re s>1$, then analytic continuation gives it throughout the indicated half-plane. Thus there are no zeros to the right of the critical line. The functional equation reflects the non-trivial zeros about that line. Any zero on the line must be simple, since the absolute value of the integral is at most $1/\Re z$. There is no real zero there, by the alternating series for $\eta(1/2)$.

Write $\rho=1/2+i\gamma$ and $c_\gamma=1/(\rho\zeta'(\rho))$. Define the even window, with $x=|t|/T$, by

$$
W(t)=(1-x)\cos(\pi x)+\frac{\sin(\pi x)}{\pi}\quad(0\le x\le1),
\qquad W(t)=0\quad(x>1).
$$

This is the autocorrelation of $g(t)=\cos(\pi t/T)$ on $[-T/2,T/2]$, extended by zero and normalised by $\int g^2=T/2$. Direct integration gives the displayed expression. With transform $\widehat f(t)=\int f(u)e^{-itu}\,du$, its inverse transform $K$ is $|\widehat g|^2/(2\pi\int g^2)$. In particular $K\ge0$, $\int K=1$ and $|q*K|\le1$.

Subtract $\sum_{|\gamma|<T}c_\gamma e^{i\gamma u}$ from $q$ on $u\ge0$, keeping zero on the negative axis, and call the remainder $b$. Its Laplace transform is regular in a neighbourhood of $i[-T,T]$ since we have removed exactly the principal parts and neither endpoint is a pole. For $a>0$ the convolution of $b(u)e^{-au}$ with $K$ is the inverse transform of $W(t)$ times this Laplace transform at $a+it$. Let $a$ decrease to zero. On the left use boundedness of $b$ and integrability of $K$, and on the right use uniform convergence on the compact interval. The resulting inverse transform tends to zero at positive infinity by the Riemann–Lebesgue lemma. Extending each subtracted exponential to the entire line changes its convolution at $u$ by at most $|c_\gamma|\int_u^\infty K(v)\,dv$. Hence

$$
(q*K)(u)=H(u)+o(1),\qquad
H(u)=2\sum_{0<\gamma<T}W(\gamma)\Re\big(c_\gamma e^{i\gamma u}\big).
$$

The vectors $(e^{i\gamma m})_\gamma$ for integer $m\ge1$ have a convergent subsequence by compactness. Taking differences between increasingly distant indices of that subsequence gives integers $d\to\infty$ with every $e^{i\gamma d}\to1$. Therefore $H(y+d)\to H(y)$ for any fixed $y$. It follows that $|H(y)|\le1$. This step requires no independence assumption on the ordinates.

## Accounting for every zero

The [candidate ordinates](../data/ordinates.txt) are integers in units of $10^{-100}$. Their accuracy and completeness are both checked. Lattice reduction was used to find a promising common phase by aligning the arguments of the larger summands. The calculation uses only that phase and the proposed centres. It needs no trust in the search, a zero database or a numerical library.

At $T=600$, the verifier checks that the real part of every partial sum of $n^{-1/2-iT}$ through 8,191 exceeds $2/5$ in its scaled arithmetic. The error bounds below leave more than $1/3$. By summation by parts the same lower bound holds for the real part of the sum through 8,191 at $s=\sigma+iT$ for $1/2\le\sigma\le2$, since the weights $n^{1/2-\sigma}$ decrease from one. At $A=8192$, Euler–Maclaurin gives the rest of $\zeta(s)$ as

$$
\frac{A^{1-s}}{s-1}+\frac{A^{-s}}{2}+\frac{sA^{-s-1}}{12}+R,
\qquad |R|\le\frac{|s(s+1)|A^{-\sigma-1}}{12(\sigma+1)}.
$$

This uses $|B_2(\{v\})|\le1/6$ in the remainder integral. The total correction is less than
$91/600+1/180+601/(12\cdot8192\cdot90)+601^2/(18\cdot8192\cdot90)<1/5$.
Thus the real part of $\zeta$ stays positive on the horizontal segment. It is also positive on $\Re s=2$ since $\sum_{n\ge2}n^{-2}<1$. The continuously chosen argument along this path therefore has absolute value less than $\pi/2$.

Use the Riemann–von Mangoldt formula in the form of [Brent, Platt and Trudgian, Lemma 2](https://maths-people.anu.edu.au/~brent/pd/rpb276-MC-preprint.pdf#page=4). For $T\ge2\pi$ away from a zero ordinate, with $r=T/(2\pi)$,

$$
\left|N(T)-\big(r(\log r-1)+7/8\big)-\frac{\arg\zeta(1/2+iT)}{\pi}\right|\le\frac{1}{150T}.
$$

Here $N(T)$ counts positive ordinates up to $T$ with multiplicity. The scaled evaluation of the middle term lies within $1/3$ of 341, with error less than $1/1000$. Hence the only possible integer count is 341.

## Isolating a zero in each disc

Take each centre $s_0=1/2+it$ with $t$ rounded down to the grid $2^{-416}\mathbb Z$. The centres are more than $1/1000$ apart, with $10<t<T-1/1000$. Work with $\eta(s)=(1-2^{1-s})\zeta(s)$ to evaluate both a residual and a derivative.

Average the alternating sums ending at $899+j$ with weights $2^{-320}\binom{320}{j}$, $0\le j\le320$. The coefficient of $(-1)^{n-1}n^{-s}$ is the probability that $899+j\ge n$. Differentiating this polynomial in the exponentials simply multiplies each term by $-\log n$. The averaged remainder is an alternating sum from $n=900$ of $2^{-320}$ times the 320th forward differences, up to sign. A difference of order $k$ is the integral of the $k$th derivative over the unit $k$-cube with its coordinates added to the argument. On $|s-s_0|\le1/4$ each $|s+j|<720$ for $0\le j<320$. Thus the remainder is bounded by

$$
(720/1800)^{320}\left(1+\frac{900}{320+1/4-1}\right)
<4(2/5)^{320}<10^{-120}.
$$

Cauchy's estimate bounds the derivative error at the centre by four times this. Also $|\eta|<1220$ throughout the disc, by the number of terms and the same remainder estimate.

The verifier requires a scaled residual below $10^{-97}$ and a scaled derivative of modulus above $1/10$. Allowing for rounding gives $|\eta(s_0)|<2\cdot10^{-97}$ and $|\eta'(s_0)|>9/100$. On the circle of radius $h=10^{-93}$, the Taylor terms of order two and above total at most $1220(4h)^2/(1-4h)$. Together with the residual this is smaller than $9h/100$. By Rouché's theorem each disc contains just one zero. The factor $1-2^{1-s}$ has no zero in these discs. Under the hypothesis the zeros lie on the critical line, so each $|\gamma-t|<h$. The count proves that the list is complete.

## Error budget for the integer arithmetic

Every scaled real quantity denotes an integer divided by $Q=2^{416}$. A shift or floored division at this scale costs less than $1/Q$. The following bounds are deliberately wider than the individual errors.

* Machin's identity uses 100 terms for each inverse tangent, with alternating tails below $1/Q$. The resulting error in $\pi$ is below $3000/Q$. For $1\le a/b\le2$, put $x=(a-b)/(a+b)\le1/3$. In $2\sum_{j=0}^{139}x^{2j+1}/(2j+1)$ the omitted tail is below $1/Q$. Squaring and flooring costs at most $2/Q$ including the initial error in $x$. Each power update contracts the previous error by at least a factor of nine and adds at most $3/Q$. The resulting logarithm error is below $2000/Q$, hence below $30000/Q$ after restoring powers of two for the integers used here. In the zero count, $64<r<128$ and the propagated errors in $r$ and the main term are each below $10^{10}/Q$.
* For the complex exponential, reduce modulo $2\pi$, divide by $4096$ and expand the sine through degree 39. The tail is bounded by $(4/4096)^{41}/41!<1/Q$. At this reduced argument each term update contracts by at least a factor of six and adds less than $4/Q$ of arithmetic error. The sine error is below $200/Q$. The positive cosine follows by integer square root, with error below $201/Q$ since the map $v\mapsto\sqrt{1-v^2}$ has slope of magnitude less than one there. In maximum component norm a doubling step $(a,b)\mapsto(1-2b^2,2ab)$ increases error $e$ to at most $5e+1/Q$ for $e<1/10$. Twelve steps cost less than $10^{12}/Q$. Each removed turn adds at most $6000/Q$ in angle error.
* For $n^{-s_0}$ the angle has magnitude below 6,000. Including the logarithm error, multiplication by the inverse square root and rounding, prime terms have complex error below $10^{13}/Q$. Composite terms use at most 13 prime factors, with true moduli at most one. Multiplication of two such approximations with errors $a,b$ costs at most $a+b+ab+2/Q$ in total. Each term is therefore within $10^{15}/Q$. Even after summing 8,191 terms or differentiating the 1,219 weighted terms with $\log n<10$, the fixed-point error is below $10^{20}/Q<10^{-104}$. This includes the final shift in the residual test.
* At a zero, $c_\gamma=(1-2^{1-\rho})/(\rho\eta'(\rho))$. The derivative changes by less than $10^5h$ from the centre by the differentiated Cauchy series above. The numerator has modulus below 3 and changes by less than $3h$. The derivative has modulus below 5,000 by Cauchy's estimate, so the denominator changes by less than $10^8h$ and stays above $4/5$ in modulus. Both the residue and its scaled approximation have modulus below 4 and differ by less than $10^{-80}$. The real part of the product with the phase is computed by one integer division after multiplying by the conjugate denominator.
* The phase satisfies $|y|<10^{84}$. The ordinate error costs less than $10^{-9}$ in angle, and reduction of fewer than $10^{87}$ turns costs less than $10^{-33}$. The complex exponential error is therefore below $2\cdot10^{-9}$. The window has magnitude at most one and slope of magnitude at most $\pi/T$, so its total error is below $10^{-80}$. Allowing for all final shifts, **each conjugate pair contributes less than $10^{-6}$ absolute error**.

The verifier rounds the scaled sum down to a millionth, subtracts 341 millionths for the lower endpoint and adds 342 for the upper endpoint. Even the lower endpoint exceeds one. This contradicts the consequence of the assumed Mertens bound and proves that some integer $n>1$ satisfies $M(n)^2>n$.
