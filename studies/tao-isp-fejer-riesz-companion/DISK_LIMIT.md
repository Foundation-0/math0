# The mass at fixed radius

**For each fixed $0<\varepsilon<1$,**

$$
 \lim_{M\to\infty}\varepsilon^{2M}W^*(M,\varepsilon)
 =\frac{2}{1-\varepsilon^4}.
$$

At $\varepsilon=1/2$ the ratio starts at $2$, rises to $1+\sqrt{3/2}$ and then decreases strictly to $32/15$, staying strictly above that limit for every $M\ge2$. The change of direction matters. Even the location of the peak changes if we move the radius to $2/3$.

## 0. What does the limit count?

Put $t=\varepsilon^2$, $r=1/t$, and write $W^*$ for the least mass of positive weighted middle atoms in the closed scalar disk. The required power sums are $-2$ in even degrees and zero in odd degrees through $2M$ for $d=2M+1$. Equal unit weights impose an additional integer problem. The dimension $D$ counts two endpoints as well.

## 1. Why does the whole matrix enter?

Square the atoms and divide by $t$. Sweeping onto the unit circle preserves mass and analytic moments by harmonic extension. Conversely lift each resulting atom to the two opposite square roots after rescaling, halving the mass. The circle moments required are $s_0=W$, $s_{\pm k}=-2r^k$ for $1\le k\le M$. The Gram matrix of the monomials through $M$ must be positive semidefinite. Hence

$$
 W^*=2\lambda_{\max}(C),\qquad
 C_{ij}=\begin{cases} r^{|i-j|}&i\ne j,\\0&i=j,\end{cases}
 \qquad 0\le i,j\le M.
$$

For equality take a Gram representation of $WI-2C$ at this threshold. Its only relation is a strictly positive Perron vector. Either consecutive set of $M$ vectors is a basis. Shifting the first basis to the second preserves inner products by the Toeplitz property, hence is unitary. Its spectral masses at the first vector realise the moments. The dual test is the modulus squared of the Perron polynomial divided by the squared coefficient norm. This also proves the lower bound for arbitrary complex lists without any assumed symmetry.

The [finite kernel calculation](COMPANION_AND_KMS_ANALYSIS.md) gives the eigenvector $u^i+u^{M-i}$ where $0<u<t$ and $t-u=u^{M+1}(1-tu)$. The root tends to $t$. We can obtain uniform bounds on the eigenvalue directly.

## 2. How much of the matrix survives the scaling?

Let $a_i=t^i$, $b_i=t^{M-i}$, $S=\|a\|^2=(1-t^{2M+2})/(1-t^2)$ and $K_{ij}=t^{|i-j|}$. Entry by entry,

$$
 t^M C=ab^t+ba^t-t^M(K+I).
$$

For $i<j$ the term $b_i a_j=t^{M+j-i}$ cancels the corresponding entry of $t^M K$. Both diagonal copies of $t^M$ must be removed. The rank-two part has top eigenvalue $S+(M+1)t^M$ with eigenvector $a+b$. Its other nonzero eigenvalue is $(M+1)t^M-S$. The two ends contribute one squared norm to the positive mode.

## 3. What bounds the error for every $M$?

The quadratic form of $K$ integrates the squared modulus of the coefficient polynomial against the Poisson kernel

$$
 \frac{1-t^2}{|1-te^{i\theta}|^2}
 =\sum_{j\in\mathbb Z}t^{|j|}e^{ij\theta}
$$

with normalised angular measure, by two convergent geometric series. Its minimum and maximum are $(1-t)/(1+t)$ and $(1+t)/(1-t)$. Testing $a+b$ below and the full sphere above, and also testing the endpoint vector $e_0+e_M$, gives for $R_M=t^M W^*/2$

$$
 \boxed{\max\left\{1,\ S+\left(M+1-\frac{2}{1-t}\right)t^M\right\}
 \le R_M\le S+\left(M+1-\frac{2}{1+t}\right)t^M.}
$$

Thus $R_M=1/(1-t^2)+(M+O_t(1))t^M$. This proves the limit, the leading correction and eventual approach from above. It also explains how the fixed-order small-radius constant can be $2$. At $t=1$ the off-diagonal matrix gives $W^*=2M$. For $t>1$ the scaled quantity diverges as well since $W^*\ge2r$ by the first moment.

## 4. When is the decrease strict?

Subtract the upper bound at $M+1$ from the second lower bound at $M$ and divide by $t^M$. The result is

$$
 M+1-\frac2{1-t}-t\left(M+2-\frac2{1+t}\right)-t^{M+2}.
$$

It increases strictly with $M$ and eventually becomes positive for every fixed $0<t<1$. At $t=1/4$ it is positive from $M=3$. At $M=2$ the lower bound for $R_M$ already exceeds $1/(1-t^2)$, since $M+1-2/(1-t)>t^{M+2}/(1-t^2)$ there and thereafter. The remaining comparison follows from $2R_2=1+\sqrt{3/2}>2R_3$ by the exact brackets below. At $t=1/9$ and $4/9$ the displayed test works from $M=3$ and $6$ respectively. The finite comparisons complete the proof on those radii as well.

The [certificate](DISK_LIMIT_CERT.json) contains 60 rational intervals for the unscaled mass, each of width at most $2\cdot10^{-36}$, and their exact scaled versions. Selected values of $2R_M$ rounded to nine places are

| $\varepsilon$ | $M=1$ | $M=2$ | $M=3$ | $M=10$ | $M=20$ | Limit |
|---|---:|---:|---:|---:|---:|---:|
| $1/3$ | 2 | 2.048220126 | 2.030396451 | 2.025000005 | 2.025000000 | $81/40$ |
| $1/2$ | 2 | 2.224744871 | 2.189234774 | 2.133350245 | 2.133333333 | $32/15$ |
| $2/3$ | 2 | 2.606314699 | 2.711626601 | 2.497417185 | 2.492311040 | $162/65$ |

For instance $2345624805959.866666666631 < W^*(20,1/2)<2345624805959.866666666632$. For $r=p/q$ the [verifier](verify_disk_limit.py) iterates the integer matrix $q^M C$ with rescaling. For each final positive integer vector $x$ it checks the proposed lower and upper bounds componentwise against $2Cx$. Multiplication by the positive left Perron vector proves the inclusion. No convergence rate of the iteration is assumed.

## 5. What does this say about nine degrees?

At $d=9$ and $\varepsilon=1/2$, $551.797866353705<W^*(4,1/2)<551.797866353706$. Thus at least 552 middle slots are necessary. The closed-disk bracket remains **$554\le D^*_{\rm int}\le558$**. The upper end also holds just below radius $1/2$.

In the squared and rescaled variable use 74 conjugate unit pairs with cosine $623/1000$ and 63 with cosine $-943/1250$. For $r=4$ and separately for $r=40001/10000$, give the remaining four nodes the power sums

$$
 p_j=-r^j-148T_j(623/1000)-126T_j(-943/1250),\qquad 1\le j\le4.
$$

Newton's identities determine a real monic quartic. For descending coefficient vector $v$ with first and last entries $l,c$, the verifier checks $l>|c|$ and replaces $v$ with $lv-c\,\mathrm{reverse}(v)$ after dropping the final zero. The four positive gaps certify all roots strictly inside by Schur–Cohn. Independently multiplying all factors gives the truncated coefficients $1,r,r^2,r^3,r^4$. Lifting 278 nodes gives 556 slots. The second witness fits radius $100/\sqrt{40001}<1/2$, so inclusion gives the same bracket on the whole interval up to $1/2$ and for the open disk of radius $1/2$.

I searched near two groups of angles, allowing the four residual roots to move, and also tried independent angles without conjugation. The exact replay tests 169 rational cosine pairs in each of three families with 73 and 63 pairs, adding no singleton or one at either real endpoint before the quartic. None passed the strict test. The negative results cover only those trials. Excluding 552 through 555 middle slots would require a separate argument. No asymptotic identification of the integer count with the continuous mass is used.
