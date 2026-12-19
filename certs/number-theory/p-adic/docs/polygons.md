# Newton polygons and Strassmann bounds

Both records store coefficients in ascending order. The coefficient list has
between 1 and 65 entries and the prime is below $2^{31}$.

## Tag 20

`[20,p,F,c,G,k,z,edges,e,d]` gives $G(X)=F(X+c)$, with the leading coefficient
of $F$ nonzero. The shift satisfies $|c|\le 4$ through degree 24 and
$|c|\le 1$ thereafter. For $k>0$ the verifier also checks $c=1$ and
$F=\Phi_{p^k}=\sum_{i=0}^{p-1} X^{i p^{k-1}}$. Here $k=0$ omits this claim.

The first nonzero coefficient of $G$ has index $z$, the multiplicity of
its zero root. Each edge `[i,u,j,v,L,h,q,r,s]` joins two finite valuation
points with $L=j-i$. Its reduced slope is $h/q=(v-u)/L$. Exactly $L$ roots
of $G$ in $\overline{\mathbb Q}_p$, counted with multiplicity, have valuation
$r/s=-h/q$ by the [Newton polygon theorem, §2](https://arxiv.org/pdf/math/0406307#page=5).
The polygon describes the translated roots. Python expands by the binomial
theorem and computes a hull by signed cross products. C uses polynomial Horner
evaluation, then checks the spanning chain of chords has strictly increasing
slopes and lies below every finite point.

The bit $e$ tests Eisenstein on $G$. Its leading coefficient must be a unit,
the other coefficients divisible by $p$, and the constant term of valuation
one. The Dumas bit $d$ requires $z=0$ and one edge with reduced denominator
equal to the degree. A monic factor over $\mathbb Q_p$ has integral constant-term
valuation, so its degree must be divisible by that denominator. Either success
certifies irreducibility over $\mathbb Q_p$ and hence over $\mathbb Q$, also for
$F$ by translation. Failure leaves the criterion inconclusive. For instance,
$X^3-p^2$ passes Dumas, while $X^4-p^2$ factors and fails it.

## Tag 21

`[21,p,F,t,m,N,roots]` represents a polynomial prefix of length $L$ with a
specified continuation

$$S(X)=F(X)+\frac{tX^L}{1-pX}.$$

Taking $t=0$ gives a polynomial. A nonzero tail has valuations
$v_p(t),v_p(t)+1,\ldots$, so the prefix and $t$ suffice to check the minimum
$m$ and its **last** index $N$. An identically zero series is rejected.
[Strassmann’s theorem, §10](https://kconrad.math.uconn.edu/blurbs/gradnumthy/infseriespadic.pdf#page=37)
gives at most $N$ distinct zeros in $\mathbb Z_p$. An optional increasing list
of $N$ distinct integer zeros proves sharpness by direct substitution after
clearing the unit denominator. For $N>0$ an empty list leaves only the bound.

With $F=1$ and $t=p$, the bound is zero. Merely tying the minimum by taking
$t=p-1$ changes the series to $(1-X)/(1-pX)$, with $N=1$ and a zero at 1.
This shows why an unspecified tail cannot be discarded. Other records multiply
split polynomials by $p^2(1-pX)$, increasing both the minimum and the degree
while preserving $N$.
