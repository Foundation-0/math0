# A quadratic lower bound for the gap

Suppose $k\ge 10^9$, $n\ge0$, $D=m-n\ge k$ are integers and
$$
F(m)=4F(n),\qquad F(t)=\prod_{i=1}^k(t+i).
$$
Then
$$
\boxed{D>\frac{23}{200}k^2.}
$$
The proof uses a divisibility statement valid for every integral ratio. All logarithms are natural.

## 1. Divisibility across a centered interval

Write $L(x)=\operatorname{lcm}\{j\in\mathbb Z:1\le j\le x\}$, setting an empty lcm to 1. Whenever $F(n)\mid F(m)$ and $D\ge k$, one has
$$
\binom{n+k}{k}\ \bigm|\ L(2k-1)\binom{D+k-1}{2k-1}. \tag{1}
$$
Fix a prime $p$ and write $\ell=\lfloor\log_p(2k-1)\rfloor$.
For $q=p^a$, $a\ge1$, let $A_a,B_a,C_a$ count multiples of $q$ in the three intervals
$$
[n+1,n+k],\quad [m+1,m+k],\quad [D-k+1,D+k-1],
$$
respectively. An interval of length $s$ in integers has either $\lfloor s/q\rfloor$ or $\lfloor s/q\rfloor+1$ multiples. Thus the contributions for $a\le\ell$ to the valuations of each of $F(n)/k!$ and $F(m)/k!$ are at most $\ell$.

For $a>\ell$, both $A_a,B_a$ are indicators, nonincreasing in $a$. If both equal 1, the difference of the two multiples lies in the third interval, so $C_a=1$. Consequently
$$
\min\Big\{\sum_{a>\ell} A_a,\sum_{a>\ell} B_a\Big\}
 =\sum_{a>\ell}\min(A_a,B_a)\le\sum_{a>\ell}C_a .
$$
The valuation of $F(n)/k!$ is the smaller of the two full valuations by divisibility. It is therefore at most $\ell+\sum_{a>\ell}C_a$. The first summand is $v_p L(2k-1)$. The second is bounded by the valuation of the binomial on the right of (1), because its high levels contribute exactly this sum and its lower levels contribute nonnegatively. This proves (1).

## 2. An elementary lcm bound

We prove
$$
\log L(x)\le \frac{277}{250}x\qquad (x\ge 10^9). \tag{2}
$$
For clarity, the numerical inequalities needed below are
$$
\log 2<\frac{347}{500},\qquad \log 3<\frac{11}{10},\qquad
 5<\exp(161/100)<\frac{501}{100}.
$$
They follow by rational arithmetic. With $S_h(u)=\sum_{j=0}^h u^j/j!$, one has
$$
S_5(347/500)>2,\qquad S_5(11/10)>3,\qquad
 5<S_8(161/100)< S_8(161/100)+
 \frac{(161/100)^9}{9!}\frac1{1-161/1000}<501/100.
$$
The last upper bound includes the entire tail by geometric comparison.

For $t\ge1$, set
$$
U(t)=\log\frac{\lfloor t\rfloor!\,\lfloor t/30\rfloor!}
 {\lfloor t/2\rfloor!\,\lfloor t/3\rfloor!\,\lfloor t/5\rfloor!}.
$$
The contribution of $q=p^a$ to this logarithm is $w(t/q)\log p$, with
$$
w(z)=\lfloor z\rfloor+\lfloor z/30\rfloor-
 \lfloor z/2\rfloor-\lfloor z/3\rfloor-\lfloor z/5\rfloor.
$$
This is periodic with period 30. On $[0,30)$ it equals 1 when
$\lfloor z\rfloor\in\{1,2,3,4,5,7,8,9,11,13,14,17,19,23,29\}$
and 0 otherwise, by substitution. Thus it is nonnegative and equals 1 on $[1,6)$. Counting all prime powers in $(t/6,t]$ gives
$$
\log L(t)-\log L(t/6)\le U(t).
$$

Write $f(u)=u\log u-u$ for $u>0$. For $0<u\le t$, integral comparison gives
$$
f(u)-\log t\le \log(\lfloor u\rfloor!)\le f(u)+1+\log t .
$$
For $u<1$ use $-1\le f(u)\le0$. For $u\ge1$ put $r=\lfloor u\rfloor$. The integral of $\log v$ from 1 to $r$ lies between $\log(r!)-\log r$ and $\log(r!)$, and its extension to $u$ adds at most $\log t$. Substituting into the factorial ratio gives
$$
U(t)\le ct+2+5\log t,\qquad
 c=\frac{14\log 2+9\log 3+5\log 5}{30}<\frac{4611}{5000}.
$$
Here the $t\log t$ and linear terms independent of the denominators cancel since $1+1/30=1/2+1/3+1/5$.

Sum at $t=x,x/6,x/6^2,\dots$ while $t\ge1$. There are at most $1+\log x$ terms since $6>e$. This gives
$$
\log L(x)\le \frac65 cx+(1+\log x)(2+5\log x).
$$
For $x\ge10^9$, $\log x\le x^{1/4}$ by checking the left endpoint using the displayed logarithm bounds and differentiating the difference. Hence the error is at most $14\sqrt x<x/1000$. Now $(6/5)(4611/5000)+1/1000<277/250$, proving (2).

## 3. Comparing sizes

Every ratio $1+D/(n+i)$ is at least $1+D/(n+k)$, with strict inequality for $i<k$. Therefore
$$
n+k>\frac D{4^{1/k}-1}\ge D\left(\frac k{\log 4}-1\right),
$$
where the second inequality uses $e^{-u}\ge1-u$ with $u=(\log 4)/k$. Thus
$$
n+1>Dk\left(\frac{250}{347}-\frac2k\right)>\frac{18}{25}Dk
$$
by $D\ge k$ and $k\ge10^9$. On the other hand
$$
\frac{(D+k-1)!}{(D-k)!}
 =D\prod_{j=1}^{k-1}(D^2-j^2)\le D^{2k-1}.
$$
Using $(r/e)^r\le r!\le er(r/e)^r$ from integral comparison at integers, (1) and (2) now give
$$
\frac{((18/25)eD)^k}{ek}
 <\binom{n+k}{k}
 \le \exp\left(\frac{277}{125}k\right)\frac{2k}{D}
 \left(\frac{eD}{2k}\right)^{2k}.
$$
Bounding $2k/D\le2$, taking $k$-th roots and rearranging yields
$$
\frac{D}{k^2}>\frac{72/25}{\exp(402/125)(2ek)^{1/k}}.
$$
Finally $\exp(201/125)=\exp(161/100)/\exp(1/500)<(501/100)/(501/500)=5$, so $\exp(402/125)<25$. The binomial theorem gives $(1001/1000)^k\ge k(k-1)/(2\cdot10^6)>2ek$, using $e<3$ from the exponential series. Therefore
$$
\frac{D}{k^2}>\frac{72000}{625625}>\frac{23}{200}
$$
as claimed.
