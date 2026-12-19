# A growing test with the first true prime condition imposed

The construction in [Endpoint.md](Endpoint.md) makes $n-1$ composite. We give a version with the opposite requirement. Throughout this note the notation and estimates numbered (1)–(4) in that file are used with the changes detailed below.

**Theorem.** There are absolute $c,C>0$ such that, for all large $X$, with
$$
 L=\log X,\qquad Y=cL^{1/4},\qquad B=\exp Y,
$$
at least $X\exp(-CY)/L$ integers $X<n\le2X$ satisfy

1. $n-1$ is prime and $\tau(n-2)>4$.
2. $2\tau_B(n-k)\le k+2$ for every $1\le k<n$.
3. $2\tau(n-k)\le k$ for every $L^3<k<n$.

Thus even adding primality at the first shift to these tests leaves many false positives. The construction deliberately fails at the second shift. The true first **two** shifts, in the presence of $360360\mid n$, require simultaneous primes $n/2-1$ and $n-1$.

## Distribution input

Use the classical prime number theorem in progressions with the exceptional term retained, and Landau–Page. See [Tao's Notes 2, Theorem 53 and Exercises 54–55](https://terrytao.wordpress.com/2014/12/09/254a-notes-2-complex-analytic-multiplicative-number-theory/). For some absolute $a_0,a_1>0$, all $m\le e^{a_0\sqrt L}$ and reduced $b\bmod m$,
$$
 \sum_{X-1<p\le2X-1,\ p=b\bmod m}\log p
 =\frac{X}{\phi(m)}
 \big(1-\theta {\bf1}_{r\mid m}\chi(b)\big)+O(Xe^{-a_1\sqrt L}).       \tag{P}
$$
Here and below $p$ denotes a prime. The correction is absent or uses a single primitive real nonprincipal character $\chi$ of conductor $r$ and $0\le\theta\le1$. Indeed retain only a zero $\beta>1-a_2/\sqrt L$ with $a_2$ sufficiently small for uniqueness over this range. Any other exceptional term is within the stated error after decreasing $a_1$. A retained zero occurs in the induced character for each multiple of its conductor in range, taking $a_2$ sufficiently small. Its coefficient is $X^{-1}\int_{X-1}^{2X-1} t^{\beta-1}dt$. Removing prime powers costs $O(\sqrt X\log^2 X)$. When the correction is present the largest prime divisor $p_*$ of $r$ tends to infinity. Indeed a primitive real conductor has odd part squarefree and 2-part dividing 8, so bounded largest prime would leave finitely many possibilities with no zero at 1. The conductor fact follows since units congruent to 1 modulo an odd prime have odd order modulo powers of that prime, and units congruent to 1 modulo 8 are squares modulo any higher power of 2 (lift the root one bit at a time). The component at the odd $p_*$ takes each sign on half the units.

## Frozen classes and the independent model

Take $K=\lfloor Y^4\rfloor$, $J=\lceil Y^{7/4}\rceil$, $H=4J$, and the powers $p^{e_p}>H^4$ and modulus $M$ as in Endpoint. Choose $B<q\le 2\lceil B\rceil$ prime, with $q\nmid r$ if needed. Such a choice exists by the prime number theorem, since $\log r=O(\sqrt L)$. Impose $n=2\bmod q$. At $p\le Y$ impose $n=0\bmod p^{e_p}$. At $Y<p\le H$ use independent uniform residues avoiding the shifts $1\le i\le\lfloor Y/8\rfloor$ modulo $p$. Make one exception if $p_*\le H$. At that prime instead take an independent uniform residue avoiding $1\le i\le\lfloor\min(Y,p_*)/8\rfloor$. Every frozen class is reduced for $n-1$ modulo $Mq$. The classes occupy at least $\exp(-O(Y))$ of all classes. If $p_*\le H$, then $r\mid M$ and a proportion bounded below has $\chi(n-1)=-1$, even given all the other residues, by the count of signs. We will use only that sign in this case.

Use the independent model of uniform **units for $n-1$** at every other prime, with uniform lifts. Inspect shifts $2\le i\le h_p$ at $H<p\le B$, with $h_p=J$ up to $4K$ and $h_p=K$ thereafter. In particular $h_p\le p/4$. Shift 1 needs no inspection. Take the same failure events $F_i$ and pass event $E$ as in Endpoint §2, now with $2\le i\le K$, and the same definitions of $t_i,D,G,w_i,r_i,P,W(d)$, with $P$ referring to this independent unit model. After any earlier records, the probability of exponent at least $j$ at an inspected shift is bounded by $p^{-j}/(1-h_p/p)$, since the forbidden residue 1 and all earlier shifts exclude at most $h_p$ residues. A shift congruent to 1 modulo $p$ is never inspected there. The no-hit probability for a deleted coordinate is at least $1-h_p/p$. Thus the moment bound (2), the deletion bound and the proof of (3) apply.

For clarity, the small-configuration estimates used there stay valid as follows. Uniform domination $t_i\le_{\rm st}\tau(i)D_0$ uses also the one exceptional prime if randomized below $Y$, with the same $2p^{-j}$ tails. All moments of $D_0$ remain bounded. Saturation has probability $o(1)$. For $i$ up to $\lfloor Y/8\rfloor$ (or $\lfloor\min(Y,p_*)/8\rfloor$ in the exceptional frozen case) we have $t_i=\tau(i)$. This cutoff tends to infinity, sufficient for the fourth moment bound $O(\sum_{i>\text{cutoff}}i^{-2})=o(1)$ for the remaining small inequalities. The estimates of the means in (3) are unchanged. Choose $C_0$ large so the discarded fraction is smaller than half the lower bound on the desired sign proportion. We have a positive fraction of configurations with (3), the small caps unsaturated, the small inequalities, and the required sign if applicable. For these, $P\ge e^{-C_2 Y}$.

## Lower bound at the primes

Freeze one such class $a\bmod Mq$. Give the independent model on the remaining coordinates the density $1-\theta\chi(n-1)$ when a correction is present, interpreting frozen factors by their fixed values at $a$. Include all unfrozen conductor primes even if they are outside inspection. This is a nonnegative measure bounded by twice the original one, without normalization. It assigns $E$ mass at least a constant times $P$. For $p_*\le H$ this follows from our sign choice. Otherwise fix all other coordinates. At $p_*$ the desired sign together with no hit occupies at least $1/2-h_{p_*}/p_*\ge1/4$ of the units (use $h_{p_*}=0$ outside inspection). No hit makes all inequalities easiest at that prime. Integrating gives the claim, including the case of no correction.

Use the measure of actual $n$ in this class, putting mass $\phi(Mq)\log(n-1)/X$ at each with $n-1$ prime. Formula (P) gives the weighted-model prediction on any single additional congruence of the transfer proof, with error $O(\phi(Mq)e^{-a_1\sqrt L})$. Indeed the uniform part is exactly the probability on the units. The character averages to zero unless the combined modulus is a multiple of the conductor, by primitivity. Nonunit classes have zero mass on both sides since the moduli are smaller than $X-1$.

Apply the proof of Endpoint §3 with the following precise changes.

* The ideal reference for record sizes is the independent unit law. At an occupied prime, a prescribed hit power $p^j$ has mass $1/\phi(p^j)$, at least $p^{-j}$. Fractions excluded in a block are at most $2R/p$, where $R=\lceil R_0Y\rceil$. Thus the same block polynomials have arbitrarily small relative error $O(e^{-A_1Y})$ for that reference. Their expectation gaps under the density above are at most twice the reference gaps, by positivity.
* Each monomial modulus including the hit product and $Mq$ is $\le\exp(C_3Y^2)$ and there are at most $\exp(C_3Y^2)$ monomials per record. Indeed each block adds at most $O(Y)$ primes with log bounded by $2^{-l}Y$, including at most one additional digit per hit prime. The reference mass is $\ge\exp(-C_4Y^2)$ as in the record estimate. Choose $c$ small after fixing all these constants, so $C_3 c^2<a_0$ and $(C_3+C_4)c^2<a_1/2$. Then (P) gives an error per record bounded by $O(e^{-A_1Y})$ **times the independent reference mass**. This bound does not divide by the possibly vanishing biased mass.
* In the stopped expansion the sum of absolute reference contributions is at most $e^{C_0Y}$ for retained terms, and each error leaf is bounded using at most twice its reference mass plus the transfer error. The same choices of stopping constants thus give error $o(P)$.

It follows that the count of primes passing $E$ in this class is $\gg XP/(\phi(Mq)L)$.

## Upper bound for extra divisibilities

For $d\le(2X)^\alpha$ with any required fixed $\alpha<1$, put $g=(d,Mq)$. The count in this class with $n-1$ prime, $E$, and $d\mid n-k$ is
$$
 \ll_\alpha \frac{XP}{L\phi(Mq)}
 {\bf1}_{g\mid a-k}\frac gd W(d)\frac d{\phi(d)} .                    \tag{U}
$$
We need an upper sieve here because the modulus after imposing $d$ can be far beyond (P).

For compatible classes the new progression has step $m=[Mq,d]$ and length $N\asymp X/m\ge X^\delta$ for $\delta=(1-\alpha)/2$. Delete all inspected primes dividing $d$. Put $z=X^{\delta/20}$. Use a nonnegative Selberg weight
$$
 S(n)=\left(\sum_{b\mid n-1}\lambda_b\right)^2
$$
with $b$ in the divisor-closed set $\mathcal D$ of squarefree numbers $\le z$ supported on primes $B<p\le z$ not dividing $m$. Define $G_0=\sum_{r\in\mathcal D}1/\phi(r)$, and define the coefficients by
$$
 \sum_{b\in\mathcal D,\ r\mid b}\lambda_b/b=\mu(r)/(\phi(r)G_0)\quad(r\in\mathcal D).
$$
By Möbius inversion $\lambda_1=1$, $|\lambda_b|\le b$, so $S(n)=1$ at primes $n-1$. Its independent mean is
$$
 \sum_{b,b'}\lambda_b\lambda_{b'}/[b,b']
 =\sum_r\phi(r)\left(\sum_{r\mid b}\lambda_b/b\right)^2=1/G_0.
$$
Here $[b,b']$ means least common multiple. Also
$$
 G_0\gg_\delta \frac L Y\prod_{p\mid m,\ p>B}(1-1/p).
$$
Indeed expand the product of $(1+1/(p-1))$ on allowed primes up to $z^\epsilon$ with a small absolute $\epsilon>0$. Under its normalized weights the mean log product of primes is $\sum (\log p)/p\le(\log z)/2$. At least half the weight is in $\mathcal D$, and Mertens proves the bound.

Under the measure $G_0 S(n)/N$ on the progression, each additional congruence on remaining inspected primes has the ordinary uniform integer prediction with absolute error $O(G_0 z^4/N)$ by CRT and the coefficient bounds. This is a negative power of $X$ since $G_0\le z$. Apply the relative record argument to this measure, imposing also that **no remaining inspected prime hits shift 1**. This just adds one missed residue at each unoccupied prime, automatic at occupied primes. Record masses with this restriction are exactly the independent unit masses times
$$
 A=\prod_{H<p\le B,\ p\nmid d}(1-1/p).
$$
The block argument still applies with $R+1$ forbidden residues, and the common factor $A$ is present also at the empty term and the stopped leaves. The monomial counts and reciprocal record sizes are $\exp(O(Y^2))=X^{o(1)}$. Thus the resulting mass is $\ll A P W(d)$, using the deletion bound in the unit model. This bounds the required prime count by $O(N A P W(d)/G_0)$.

Finally by Mertens,
$$
 A/G_0\ll_\alpha \frac{1}{L}
 \prod_{p\le H}(1-1/p)^{-1}
 \prod_{H<p\le B,\ p\mid d}(1-1/p)^{-1}
 \prod_{p>B,\ p\mid m}(1-1/p)^{-1}
 \le \frac{1}{L}\frac{Mq}{\phi(Mq)}\frac d{\phi(d)}
$$
where the last comparison allows the same implicit constant. This proves (U).

## Completion of the partial theorem

Use the three moment estimates in Endpoint §4, replacing its (4) by (U) in counts. In the first application take $Z=4K$ because for $J<k\le K$ inspection starts above $4K$. The bound remains $o(1)$ since $\log(8K)\asymp\log K$. All error counts are now measured against $XP/(L\phi(Mq))$. The factor $d/\phi(d)$ adds a bounded multiplier in the Euler estimates since it changes the first-order local terms by $O_v(p^{-2})$. The one $q$ factor still costs $O_v(1)$. In the mean over configurations, $g_0$ uses only the primes frozen at zero. Any randomized $p_*\le Y$ has local loss at most 2 and is treated among the randomized factors, even though it lies below their normal range. The other randomized primes have loss $\le 1+Y/p$. These estimates use the original uniform choices, before selecting signs or good classes.

Hence for a proportion $1-o(1)$ of configurations the upper bounds for failures of the additional conditions are $o(XP/(L\phi(Mq)))$ on intersecting with the good classes. This leaves a positive proportion of classes where the lower count survives. The condition at $k=1$ holds since $n-1$ is prime and exceeds $B$. At $k=2$, we have $4\mid n$ and $q\mid n-2$, so $(n-2)/2$ is odd and composite, giving $\tau(n-2)\ge6$. Summing over the classes with $P\ge e^{-C_2Y}$ proves the theorem. $\square$
