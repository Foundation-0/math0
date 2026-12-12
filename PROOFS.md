# Certificate arguments

All indices start at zero. Write $\alpha=\sqrt D$ for a positive nonsquare
radicand. Its irrationality lets the verifier decide the sign of $A+B\alpha$
for integers $A,B$ by separating signs before comparing $A^2$ with $DB^2$.

## Finite fractions and periodic tails

Start with the identity. Right multiplication by a digit matrix gives

$$
M_n=\prod_{i=0}^{n}\begin{pmatrix}a_i&1\\1&0\end{pmatrix}
=\begin{pmatrix}p_n&p_{n-1}\\q_n&q_{n-1}\end{pmatrix}.
$$

The new first column is $a_n$ times the old first column plus the old
second column. Each factor has determinant $-1$, hence
$p_n q_{n-1}-p_{n-1}q_n=(-1)^{n+1}$. The columns are primitive.
For a finite rational the verifier also evaluates the digits backwards as
fractions. The canonical expansion ends in a digit greater than one unless
it has a single digit. Replacing the last digit $a$ by $a-1,1$ preserves
the value.

The rational table takes all reduced $P/Q$ with $1\le Q\le40$ and
$|P|\le2Q$, then $F_{501}/F_{500}$ for Fibonacci numbers starting at
$F_0=0,F_1=1$, and both signs of $(10^{100}+1)/(10^{80}+7)$ in lowest terms.

For a square root, set $m_0=0$, $d_0=1$ and $a_0=\lfloor\alpha\rfloor$.
The complete quotient $T_k=(\alpha+m_k)/d_k$ satisfies

$$
a_k<T_k<a_k+1,\qquad
m_{k+1}=a_kd_k-m_k,\qquad d_kd_{k+1}=D-m_{k+1}^2 .
$$

These checks give $T_{k+1}=1/(T_k-a_k)$. The verifier checks every transition,
including the return from state $L$ to state 1. The $L$ states are distinct.
A shorter repeating digit block would repeat the same infinite tail and
therefore the same $(m,d)$ by irrationality. The verifier checks that
$a_1,\ldots,a_{L-1}$ reads the same in reverse, $a_L=2a_0$, and $d_k=1$
exactly at positive multiples of $L$ for $k>0$.

For any $n\ge0$, put $m=m_{n+1}$ and $d=d_{n+1}$. Substituting the tail in

$$
\alpha=\frac{p_n T_{n+1}+p_{n-1}}{q_n T_{n+1}+q_{n-1}}
$$

and equating coefficients of $1,\alpha$ gives
$p_n=mq_n+dq_{n-1}$ and $Dq_n=mp_n+dp_{n-1}$. Elimination yields

$$
N_n=p_n^2-Dq_n^2=d\det M_n=(-1)^{n+1}d .
$$

Thus consecutive convergents straddle $\alpha$. Since $T_{n+1}>1$ and
$0<m<\alpha$, we have $d<\alpha+m<2\alpha$. The exact gap test is
$N_n^2<4D$. These identities propagate through every repetition of the
certified cycle. The stored convergents cover $0\le n\le2L$ and the
verifier computes one extra successor for the last bound.

## Exhaustive best approximation of the second kind

Write the adjacent columns as $(p,q)$ and $(r,s)$ in chronological order,
with $e=q\alpha-p$ and $f=s\alpha-r$. The opposite signs and determinant
give $s|e|+q|f|=1$. In particular $|e|<1/s$ and
$|\alpha-p/q|<1/(qs)\le 1/q^2$.

Suppose integers $a,b$ satisfy $1\le b<s$ and $|b\alpha-a|\le|e|$.
Then

$$
|aq-bp|\le q|b\alpha-a|+b|e|<(q+b)/s<2.
$$

Unimodularity gives a unique integer decomposition
$(a,b)=i(p,q)+j(r,s)$ with $|j|=|aq-bp|$. This exhausts the search in
three cases, $j=-1,0,1$. For each, the exact range is

$$
\left\lfloor\frac{-js}{q}\right\rfloor+1
\le i \le
\left\lfloor\frac{s-1-js}{q}\right\rfloor .
$$

If $j\le0$ then $i\ge1$. If $j=1$ then $i\le-1$. In both cases
$|ie+jf|=|i||e|+|j||f|$, minimized at the endpoint nearest zero.
For each nonempty interval the verifier checks that endpoint using the sign of

$$
(b\alpha-a)^2-e^2=a^2-p^2+D(b^2-q^2)+2(pq-ab)\alpha .
$$

Equality requires $(a,b)=(p,q)$. Empty ranges, including $s=1$, need no
candidate. Summing $s-1$ across the 1,162 bounds gives 1,010,019,505,590,630
denominators counted with multiplicity. The largest range ends at
634,090,257,529,597. For $s\le16384$ an independent loop checks each $b$.
It takes $h=\lfloor\sqrt{Db^2}\rfloor$ by integer square root and rounds
up exactly when $4Db^2>(2h+1)^2$. This minimizes the error over all numerators.

The norm gap and the classical approximation thresholds are distinct.
The verifier tests $4q^2 e^2<1$ (Legendre) and $5q^2 e^2<1$ (Hurwitz)
by signed squaring. The recorded prefixes give 797 and 714 hits respectively.
Every one of the 942 consecutive triples within a radicand has a Hurwitz hit.

## Fundamental units

For any solution $x,y>0$ of $x^2-Dy^2=\pm1$,

$$
|y\alpha-x|=\frac{1}{x+y\alpha}<\frac{1}{2y}
$$

because $x\ge y$ for $D\ge2$. Choose the last convergent with $q_n\le y$.
It exists since the denominators grow without bound. Best approximation
gives $|q_n\alpha-p_n|\le |y\alpha-x|$, whence

$$
|xq_n-yp_n|\le (q_n+y)|y\alpha-x|<1 .
$$

The determinant is an integer, so it vanishes. Both fractions are reduced,
hence this solution is a convergent. This is the Legendre argument applied
to Pell solutions.

The norm formula restricts unit indices to $n=tL-1$ for $t\ge1$, with norm
$(-1)^{tL}$. Therefore the first positive unit occurs at $L-1$ for even $L$
and $2L-1$ for odd $L$. A negative unit exists exactly for odd $L$ and first
occurs at $L-1$. Denominators are increasing after a possible initial tie
at 1, so these are the least positive solutions for their signs.

Multiplication of pairs maps $(x,y),(u,v)$ to $(xu+Dyv,xv+yu)$.
Conjugation sends $(x,y)$ to $(x,-y)$, so norms multiply and every norm-one
pair has its conjugate as inverse. For exponents 1 through 8, the verifier
splits the binomial expansion by parity and checks both the norm and inverse.

## Farey and Stern–Brocot certificates

For $a/b<c/d$ with $bc-ad=1$, put $u=a+c$, $v=b+d$.
Then $bu-av=cv-du=1$. This proves strict order and coprimality, including
the right endpoint $1/0$ interpreted as infinity. An interior reduced pair
is a positive integer combination of both columns, so its denominator is
at least $b+d$. For each Farey order $N$ the verifier checks the endpoints,
$b,d\le N<b+d$, and $1+\sum_{k=1}^N\varphi(k)$ entries by direct coprime
counts. It rebuilds each successive order by inserting mediants as soon
as their denominator becomes admissible.

The tree starts between $0/1$ and $1/0$. The verifier decodes each breadth-first
index as a path and composes the maps $L(t)=t/(1+t)$ and $R(t)=t+1$.
Their images of $0,1,\infty$ give the left endpoint, node and right endpoint.
All node values must be distinct.

## Floating-point obstruction

The generator stores the rounded root's exact integer ratio, its complete
finite expansion, and the iterative quotients through $a_{2L-1}$.
The verifier uses 24 or 53 significant bits. For a scale $2^k$ placing
the leading bit correctly it computes $h=\lfloor\sqrt{D\,2^{2k}}\rfloor$
and compares $4D\,2^{2k}$ with $(2h+1)^2$ to choose the nearest significand.
It checks the finite expansion backwards against that dyadic value.

Removing the integer part of each positive dyadic leaves an exactly
representable remainder. The verifier rounds its reciprocal by integer
division, using the remainder to resolve midpoint ties to even. It verifies
the entire trace, equality before the claimed index, inequality at that
index and every recorded prefix norm. The obstruction concerns direct
expansion of the rounded root over these traces.
