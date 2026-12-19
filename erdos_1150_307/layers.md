# Counting arithmetic derivative cycles and their two square conditions

For a positive integer $n$, write

$$
D(n)=n\sigma(n),\qquad
\sigma(n)=\sum_{p^e\parallel n}\frac{e}{p}.
$$

Then $D$ is the arithmetic derivative. Here $\sigma$ denotes its logarithmic derivative. Put $L(X)=\sqrt{\log X\log\log X}$, with natural logarithms. Squares include zero.

Two finite prime sets solve [Erdős #307](https://www.erdosproblems.com/307) precisely when their products $A,B$ satisfy $D(A)=B$ and $D(B)=A$. Indeed, $D(A)/A$ is in lowest terms for squarefree $A$, since modulo each prime $p\mid A$ the sole surviving term of $D(A)$ is $A/p$. Comparing the two reduced fractions also gives $(A,B)=1$. The product $n=AB$ then satisfies

$$
D(n)+2n=(A+B)^2,\qquad D(n)-2n=(A-B)^2.
$$

The two conditions and the possible integer deviation from the cycle equations for squarefree $n$ are discussed in [Bonfioli, version 1.78.4](https://github.com/ElVec1o/erdos307/blob/v1.78.4/paper/erdos307.pdf), including the earlier work of Bado. Compare Propositions 14.1, 15.12, 15.17 and 15.18 and Theorem A.9 there. The estimates below count candidates. They leave the existence question open.

## Bounds

* The number of ordered coprime squarefree cycles with $\max(A,B)\le Y$ is at most
  $Y\exp(-(1-o(1))L(Y))$.
* The number of positive integers $n\le X$ satisfying **both** square conditions is at most
  $\sqrt X\exp(-(1/\sqrt2-o(1))L(X))$. This includes nonsquarefree integers.
* For the plus condition alone the count is at most $X\exp(-(1-o(1))L(X))$. For the minus condition alone the same estimate holds after removing $n=p^{2p}q$ with $p,q$ prime. In particular the unrestricted minus count is
  $$
  \sum_{p^{2p}\le X}\pi(X/p^{2p})+O\!\left(X\exp(-(1-o(1))L(X))\right)
  \sim \frac{X}{\log X}\sum_p p^{-2p}.
  $$
  Every squarefree integer lies outside this exceptional family.

Each upper bound with $c-o(1)$ allows any fixed smaller positive constant in place of $c$ for sufficiently large arguments.

## A smooth number estimate

Let $\Psi(W,z)$ count integers up to $W$ whose prime divisors are at most $z$, including $1$. We will take $z=2T$, $\log T=uL(Y)$ with $u$ in a fixed compact subinterval of $(0,\infty)$, and $\log W=\log Y+O(L(Y))$. Uniformly in this range,

$$
\Psi(W,2T)\le W\exp\left(-\left(\frac{1}{2u}-o(1)\right)L(Y)\right). \tag{1}
$$

In Rankin's bound $\Psi(W,z)\le W^{1-\lambda}\prod_{p\le z}(1-p^{-1+\lambda})^{-1}$ take $\lambda=\log\log Y/(2\log z)$. The logarithm of the product is $O(\log\log z+z^\lambda)=o(L(Y))$. Indeed, higher powers contribute $O(1)$, and $p^\lambda-1\le\lambda p^\lambda\log p$, so partial summation with $\sum_{p\le t}\log p\ll t$ bounds the extra contribution by $O(z^\lambda)$. This proves (1). Fixed powers of $\log Y$ cost $\exp(o(L(Y)))$ throughout.

## Counting each square condition separately

For $n>1$ write $n=mr$ with $r$ its largest prime factor, allowing $r\mid m$. The product rule gives

$$
D(n)\pm2n=m+cr,\qquad c=D(m)\pm2m.
$$

The plus coefficient never vanishes. If the minus coefficient vanishes, $\sum_{p^e\parallel m} e/p=2$. Clearing the squarefree denominator and reducing modulo each $p$ shows $p\mid e$. The possibilities are $m=p^{2p}$ or $m=p^p s^s$ for distinct primes $p,s$. Only the former is square. Conversely every $p^{2p}q$ gives $D(n)-2n=p^{2p}$ even when $q=p$ or $q<p$. The prime with exponent at least four determines $p$ uniquely. This proves the formula for the exceptional count. Its asymptotic follows by the prime number theorem and dominated convergence for $p^{2p}\le\sqrt X$. The remaining contribution is at most $X^{3/4}\sum_p p^{-p}$.

For $c\ne0$ we have $|c|\ll X\log X$. Consider integers $r\in[T,2T)$ giving a square. Their number $K$ is $\ll\sqrt T(\log X)^3$ uniformly in $m,c$. We use Gallagher’s larger sieve. For every odd prime $\ell\nmid c$ they occupy at most $h_\ell=(\ell+1)/2$ classes modulo $\ell$. Counting ordered pairs of distinct integers in the same class, with weight $\log\ell$, gives

$$
K^2\sum_\ell\frac{\log\ell}{h_\ell}
-K\sum_\ell\log\ell
\le K(K-1)\log(2T),
$$

where both sums use the indicated primes through $Q$. Each pair contributes at most the logarithm of its absolute difference. By $\sum_{p\le z}(\log p)/p=\log z+O(1)$, the first sum is at least $2\log Q-2\log\log X-O(1)$. To see the loss, primes dividing $c$ through $\log X$ cost at most $\log\log X+O(1)$ before doubling, and those above cost at most $\log |c|/\log X$. Taking $Q=\sqrt T(\log X)^3$ and using $\sum_{p\le Q}\log p\ll Q$ proves the claim.

For $\log T=uL(X)$, $1/10\le u\le10$, there are at most $\Psi(X/T,2T)$ possible $m$. The estimate on $K$ and (1) give a saving in the exponent of at least

$$
\left(\frac u2+\frac1{2u}-o(1)\right)L(X)\ge (1-o(1))L(X).
$$

Use dyadic intervals throughout. The smaller intervals together are bounded by (1) at $u=1/10$ applied directly to $n$. For larger intervals the trivial $X/T$ choices of $m$ suffice. This proves the one-square bounds.

There is also a direct check on what the larger sieve alone yields for both conditions. Write $c_\pm=D(m)\pm2m$. When $c_-\ne0$, for $\ell\nmid2mc_+c_-$ the two linear forms have distinct roots, and at most $\ell/4+O(1)$ classes give two squares. Expand the product of the two factors $(1+\chi(m+c_\pm r))/2$ using the quadratic character $\chi$, correcting at the two roots. The cross term has sum $-\chi(c_+c_-)$ because for distinct $a,b$ the map $r\mapsto(r-a)/(r-b)$ takes $r\ne b$ bijectively onto the field minus $1$. This gives $K\ll T^{1/4}(\log X)^3$ by the same proof with $Q=T^{1/4}(\log X)^3$. When $c_-=0$, the plus condition on $p^{2p}q$ requires $1+4q$ square, hence $q=2$. The much stronger simultaneous bound uses the factorisation of the difference of the squares.

## Recovering two coprime factors

Suppose $D(n)+2n=x^2$ and $D(n)-2n=y^2$ with $x>y\ge0$. The roots have the same parity. Write $(x+y)/2=gA$ and $(x-y)/2=gB$ with $(A,B)=1$. Then

$$
n=g^2AB,\qquad
\frac AB+\frac BA=2\sigma(g)+\sigma(A)+\sigma(B).
$$

Put $t_A=B/A-\sigma(A)$ and $t_B=A/B-\sigma(B)$. Thus

$$
B=D(A)+t_A A,\qquad A=D(B)+t_B B,\qquad t_A+t_B=2\sigma(g). \tag{2}
$$

Write $v,v_A,v_B$ for the reduced positive denominators of $2\sigma(g),t_A,t_B$. Then $v_A\mid A$, $v_B\mid B$, so $(v_A,v_B)=1$ and $v=v_Av_B$. Also $v$ is squarefree, being a divisor of the radical of $g$. In fact $A,B$ are squarefree too. If $p^2\mid A$ then both $D(A)$ and $t_AA$ are divisible by $p$, contradicting $(A,B)=1$. The argument for $B$ is identical.

Use $Y=\sqrt X\log X$ for the simultaneous conditions. For sufficiently large $X$ the bound $A/B+B/A=\sigma(n)\le\log X/(2\log2)$ gives $A,B\le Y/g$. The ratios and $|t_A|,|t_B|$ are $O(\log Y)$. For the cycle count use its given $Y$, $g=1$, and $t_A=t_B=0$. The ratios there are again $O(\log Y)$.

For each $g$ there are $O(2^{\omega(g)}\log Y)$ possible pairs of shifts, where $\omega$ counts distinct primes. Indeed, allocate the primes of $v$ between the denominators. With these fixed the sum determines each shift modulo one, since a difference with both denominators must be integral. Given the shifts, either member determines the other by (2).

To bound the contribution of large $g$, count using the member whose denominator is at least $\sqrt v$, obtaining at most $Y/(g\sqrt v)$ choices per pair of shifts. The series

$$
\sum_{g\ge1}\frac{2^{\omega(g)}}{g^{2/3}\sqrt{v(g)}}<\infty
$$

converges by an Euler product. For $p^e\parallel g$, one has $p\mid v(g)$ exactly when $p\nmid 2e$, by reducing the numerator modulo $p$. At odd $p$ the exponent-one term is $2p^{-7/6}$ and all higher terms together are $O(p^{-4/3})$. Thus $g>\exp(6L(Y))$ contributes $\ll Y\log Y\exp(-2L(Y))$. For the remaining $g$ we will sum bounds proportional to $Y/g$ using

$$
\sum_{g\le Y}2^{\omega(g)}/g\le(1+\log Y)^2,
$$

by comparison with the divisor function. For $g\le\exp(6L(Y))$ we may discard pairs with either member below $Y^{1/2}$ by counting that member and the shifts directly. The cost is $O(Y^{1/2}\log Y\sum_{g\le\exp(6L(Y))}2^{\omega(g)})=Y^{1/2+o(1)}$.

## A congruence modulo the square of any opposing divisor

Fix $g$ and the shifts. Let $d\mid B$ and $e=B/d$. Since $B$ is squarefree, we may split $t_B=t_d+t_e$ with denominators dividing $d,e$ respectively, by Bézout's identity. Explicitly, if $t_B=w/v_B$, put $f=(d,v_B)$ and take $t_d=j/f$ with $0\le j<f$ and $j(v_B/f)\equiv w\pmod f$. Then $t_e=t_B-t_d$ has denominator dividing $v_B/f\mid e$. In particular $t_d$ is fixed by $d,t_B$ alone. Put $h=D(d)+t_d d$. The product rule in (2) yields

$$
A=he+d(D(e)+t_e e),\qquad
Bh-Ad\equiv0\pmod{d^2},\qquad (h,d)=1. \tag{3}
$$

The last assertion uses $(A,B)=1$. If $A=ar$ with prime $r\nmid v_A$, then $v_A\mid a$ and $B=br+a$ where $b=D(a)+t_Aa$ is an integer. Equation (3) becomes

$$
r(bh-ad)\equiv-ah\pmod{d^2}. \tag{4}
$$

Its coefficient is a unit because $(a,d)=1$ and $d\mid br+a$ imply $(b,d)=1$. Thus for fixed $a,d,t_A,t_B$ there is at most one residue class for $r$. Consequently, for $R\le r<2R$ and $H\le d\le 2R/H$, the union over all such divisors costs

$$
\ll\sum_{H\le d\le2R/H}(R/d^2+1)\ll R/H \tag{5}
$$

possible $r$. The same formulas apply upon exchanging $A,B$.

## Several variable primes

We need a second use of (3) when the available divisor extends beyond the range of (5). Fix $0<\delta<1/2$ and $0<\eta<(1-2\delta)/2$. Take an integer $J>\max(2,4/\eta)$. Suppose

$$
T^\delta\le d\le T^{1-\eta},\qquad
R_i\ge dT^\eta\quad(1\le i\le J),
$$

with $d$ squarefree. Uniformly in $c$ the number of integer tuples $q_i\in[R_i,2R_i)$, $(q_i,d)=1$, with

$$
\sum_{i=1}^J q_i^{-1}\equiv c\pmod{d^2}
$$

is $O_J(\prod_i R_i/d^2)$, where the inverses are modular.

To prove this, use additive characters modulo $d^2$ and reduce each frequency to $a/m$ with $m\mid d^2$ and $(a,m)=1$. For $m>1$ and $R\ge dT^\eta$ we claim

$$
\left|\sum_{R\le q<2R,\ (q,d)=1} \exp(2\pi i a q^{-1}/m)\right|
\le R/m+O(d^{1+o(1)}). \tag{6}
$$

First impose coprimality only to $m$. A full period gives the Ramanujan sum $\mu(m)$, since inversion permutes the units. For a partial period, Fourier expansion of an interval modulo $m$ costs $O(\log(2m))$ times the maximum complete sum with an added linear phase $kq/m$. This follows by the geometric series bound $\min(m,m/(2\min(j,m-j)))$ for nonzero frequency $j$, then dividing the sum of coefficient magnitudes by $m$.

Write $m=s z^2$ with $s,z$ coprime squarefree. By the Chinese remainder theorem the complete sum has magnitude at most $s z\,2^{\omega(z)}$. Use the trivial bound at primes dividing $s$. At each $p\mid z$, write a unit as $x+pj$ modulo $p^2$. The sum over $j$ vanishes unless the linear coefficient equals the inverse coefficient times $x^{-2}$ modulo $p$. The inverse coefficient is a unit, hence at most two $x$ contribute, each at cost $p$. Since $sz\mid d$, this proves the required error for the partial period. To impose coprimality to the remaining primes of $d$, use inclusion and exclusion over $l\mid d$ with $(l,m)=1$ and put $q=lw$. The full-period main terms combine to

$$
\frac{R\mu(m)}m\prod_{p\mid d,\ p\nmid m}(1-1/p).
$$

The endpoint and partial-period errors still total $O(d^{1+o(1)})$ because $2^{\omega(d)}=d^{o(1)}$. This proves (6).

For large $T$ the error in (6) is at most $R T^{-\eta/2}$. Orthogonality, separating the zero frequency, bounds the tuple count by a constant depending on $J$ times

$$
\frac{\prod_i R_i}{d^2}
\left(1+\sum_{m\mid d^2,\ m>1}\varphi(m)(m^{-J}+T^{-J\eta/2})\right).
$$

The parenthesis is bounded because $\sum m^{1-J}$ converges and $\sum_{m\mid d^2}\varphi(m)=d^2\le T^2$.

To apply this estimate, vary distinct primes $q_i$ of $A$ outside $v_A$, writing $A=a\prod_i q_i$. Then $B=(D(a)+t_Aa)\prod_i q_i+a\sum_i\prod_{j\ne i}q_j$. Dividing (3) by the unit $ah\prod_i q_i$ modulo $d^2$ gives exactly the inverse sum above, with $c\equiv dh^{-1}-(D(a)+t_Aa)a^{-1}\pmod{d^2}$ determined by $a,d$ and the shifts. Counting all integer tuples only enlarges the count.

## Finding a divisor and finishing the count

We use two elementary observations about divisors.

1. If $H^2\le M$ and an integer has no divisor in $[H,M]$, the product of all its prime factors below $H$ is less than $H$. Otherwise the first partial product reaching $H$ is at most $H^2$. Every remaining prime exceeds $M$.
2. Suppose $A_0\mid A$ and $B_0\mid B$ are the products of the small primes from this observation, both below $H$ and containing $v_A,v_B$ as divisors. If all remaining primes exceed $M$, then removing them changes each logarithmic derivative by $O((\log Y)/M)$. In the ranges below $M$ grows faster than any power of $\log Y$, so both $\sigma(A_0)+t_A$ and $\sigma(B_0)+t_B$ stay positive by (2) and the bounds on the ratios. Provided that at least one prime was removed, at least one factor strictly decreases. Clearing the denominators gives
   $$
   H^{-2}\le1-(\sigma(A_0)+t_A)(\sigma(B_0)+t_B)\ll(\log Y)^2/M. \tag{7}
   $$
   This is impossible whenever $M/H^2$ grows faster than $(\log Y)^2$.

### Removing the very largest primes

First treat pairs whose largest prime lies in a dyadic interval $[Z,2Z)$ with $Z>\exp(10L(Y))$. Put $H=Z^{1/5}$. A denominator at least $H$ saves a factor $H$ directly by counting multiples of that denominator on its own side. Assume both denominators are smaller. Place the largest prime on side $A$. If $B$ has a divisor in $[H,Z/H]$, (5) gives $O(Z/H)$ choices for the largest prime for each of at most $Y/(gZ)$ fixed parts of $A$.

Otherwise $B$ has a prime $r'>Z/H$, by the first observation and $B\gg Z/\log Y>H$. Now $A$ must have a divisor in $[H,Z/H^2]$, since the absence of one would give (7) with $M=Z/H^2$. In each dyadic range $R'\le r'<2R'$ meeting $r'>Z/H$ we have $Z/H^2\le2R'/H$. Apply (5) after exchanging sides, with at most $Y/(gR')$ fixed parts of $B$. Thus the saving is at least $\exp(2L(Y))$ before logarithmic factors.

### Choosing a scale with several primes available

All remaining primes are at most $2\exp(10L(Y))$. Since both members are at least $Y^{1/2}$, their numbers of prime factors tend to infinity uniformly. Take $T$ dyadic so that the $(2J-1)$-st largest prime of $AB$ lies in $[T,2T)$. At least one member has $J$ primes at least $T$, and at most $2J-2$ primes anywhere in $AB$ exceed $2T$.

When counting a fixed part of either member up to $W$, separate its product $s$ of primes above $2T$. We have $s\le(2\exp(10L(Y)))^{2J}$, and the remaining factor is $2T$-smooth. For $\log W=\log Y+O_J(L(Y))$ and $\log T=uL(Y)$ with $1/10\le u\le 11$, equation (1) gives

$$
\sum_{s\le(2\exp(10L(Y)))^{2J}}\Psi(W/s,2T)
\le W\exp\left(-\left(\frac1{2u}-o(1)\right)L(Y)\right). \tag{8}
$$

Indeed $\log(W/s)=\log Y+O_J(L(Y))$ uniformly and the harmonic sum costs only $O_J(\log Y)$. For $u<1/10$ we may enlarge the smoothness cutoff to $2\exp(L(Y)/10)$ and use (8) with $u=1/10$ on the entire member up to $Y/g$. This suffices for all such smaller scales.

For the remaining scales put $H=T^\delta$ and $M=T^{1-2\eta}$. If either denominator is at least $H$, count its member after dividing by this denominator, using (8) with $W=Y/(gH)$. The quotient still has at most $2J-2$ primes above $2T$, and $\log W=\log Y+O_J(L(Y))$. Otherwise both denominators are below $H$.

Place the member with $J$ primes at least $T$ on side $A$. If $B$ has a divisor $d\in[H,T^{1-\eta}]$, vary these primes in $A$. The inverse sum estimate applies because $dT^\eta\le T$.

If $B$ has no divisor in $[H,T^{1-\eta}]$, the first observation makes $B$ a product of an integer below $H$ and primes exceeding $T^{1-\eta}$. There must be at least $J$ such primes since $H(2\exp(10L(Y)))^J=Y^{o(1)}$. Also $A$ must have a divisor in $[H,M]$. Otherwise (7) applies, since the two small products contain the respective denominators and $M/H^2=T^{1-2\eta-2\delta}$ is a fixed positive power of $T$. Thus we may exchange sides and vary $J$ primes of $B$, since now $dT^\eta\le MT^\eta=T^{1-\eta}$.

In either orientation group the variable primes in intervals $[R_i,2R_i)$ by successive doublings starting at the applicable lower endpoint, $T$ or $T^{1-\eta}$. Write $R=\prod_i R_i$. Count the fixed part using (8) with $W=Y/(gR)$, which is admissible since $\log R=O_J(L(Y))$. For each choice the sum of the tuple bounds over the available $d\ge H$ is $O_J(R/H)$. There are $O_J((\log Y)^J)$ choices of intervals. Including the large-denominator case, the bound per $g$ and shift pair is therefore

$$
\frac Yg\exp\left(-\left(\delta u+\frac1{2u}-o(1)\right)L(Y)\right).
$$

Finally $\delta u+1/(2u)\ge\sqrt{2\delta}$. For each desired constant below one, fix $\delta$ sufficiently close to $1/2$ from below and then fix $\eta,J$. Sum over $g$, shifts and dyadic intervals with these parameters fixed. This proves the cycle count. For both square conditions substitute $Y=\sqrt X\log X$ and use $L(Y)=(1/\sqrt2+o(1))L(X)$ to obtain the stated bound.

## A consequence for prescribed derivative values

Uniformly in integers $e,c$, consider $D(n)=en+c$ for $1\le n\le X$. If $c>0$ and $D(c)=ec$, remove the family $n=cq$ for primes $q$. It contributes exactly $\pi(X/c)$ solutions by the product rule. In all cases the remaining count is at most
$$
X\exp\left(-(\sqrt2-o(1))L(X)\right).
$$
In fact with $n=mr$ as in the one-square estimate,
$$
(D(m)-em)r=c-m.
$$
A zero coefficient forces precisely the exceptional case with $m=c$. Otherwise there is at most one choice of $r$. Repeat that estimate with one choice in place of the larger sieve bound. In the middle ranges the saving is now $(u+1/(2u)-o(1))L(X)$, and the same outside ranges suffice. The single integer $n=1$ is harmless. For squarefree $n$ and $e\ge1$ no exception arises, since a squarefree divisor $c>1$ has $(D(c),c)=1$ and $D(1)=0$.
