# Why the certificates work

The finite records give examples and check the arithmetic. The arguments below
explain why the tests decide questions that range over infinitely many integers.
Indices of continued fractions start at zero.

## Convergents and the integer lattice

For a positive irrational $\alpha$, put $t_0=\alpha$,
$a_i=\lfloor t_i\rfloor$ and $t_{i+1}=1/(t_i-a_i)$. Each complete
quotient $t_i$ with $i\ge 1$ exceeds one. Starting with the columns
$v_{-2}=(0,1)$ and $v_{-1}=(1,0)$, form

$$
v_k=(p_k,q_k)=a_kv_{k-1}+v_{k-2}.
$$

The first determinant is $-1$ and each step reverses its sign. Thus

$$
p_k q_{k-1}-p_{k-1} q_k=(-1)^{k+1}.
$$

Any common divisor of $p_k,q_k$ divides this determinant. In particular the
fraction is reduced, and any adjacent pair of columns is a basis of the integer
lattice, since its inverse matrix has integer entries.

Substituting $t_i=a_i+1/t_{i+1}$ successively gives

$$
\alpha=\frac{p_kt_{k+1}+p_{k-1}}{q_kt_{k+1}+q_{k-1}},
\qquad e_k=q_k\alpha-p_k=\frac{(-1)^k}{q_kt_{k+1}+q_{k-1}}.
$$

Hence even convergents lie below $\alpha$ and odd ones above it. For
$\alpha=\sqrt D$ the two tests are $p_{2j}^2<Dq_{2j}^2$ and
$p_{2j+1}^2>Dq_{2j+1}^2$. Each uses its own denominator. Also
$|e_k|<1/q_{k+1}$. The denominators start at $q_0=1$, $q_1=a_1\ge1$
and then grow strictly without bound. The error estimate proves convergence,
so an infinite sequence of digits determines its value uniquely.

### Lagrange’s best approximation of the second kind

For integers $p,q$ with $0<q<q_{k+1}$, write
$(p,q)=u v_k+w v_{k+1}$ in the adjacent basis. If $w=0$, then $u\ge1$.
Otherwise $u$ and $w$ must be non-zero and have opposite signs, by the
bounds on $q$. Since $e_k$ and $e_{k+1}$ have opposite signs, the two
terms in $u e_k+w e_{k+1}$ then have the same sign. In all cases

$$
|q\alpha-p|\ge |e_k|,
$$

with equality only at $(p,q)=v_k$. This is the best-approximation law for
the linear form. For $0<q\le q_k<q_{k+1}$, division by $q$ now gives
$|\alpha-p/q|\ge |\alpha-p_k/q_k|$, again with equality only at the
convergent. When $q_1=1$, the range for $k=0$ is empty. In that case
$v_1$ gives the nearest integer.

**Legendre's criterion.** For $q>0$, take the last $k$ with $q_k\le q$.
If $p/q\ne p_k/q_k$, the preceding result gives

$$
1\le |q_kp-qp_k|
\le q_k|q\alpha-p|+q|e_k|
<2q|q\alpha-p|.
$$

Consequently $|\alpha-p/q|<1/(2q^2)$ forces $p/q$ to be a convergent.
For a reduced fraction its column must be $v_k$.

## Periods of square roots

Let $D\ge2$ be a non-square integer and set $s=\sqrt D$,
$h=\lfloor s\rfloor$. Write $t_i=(s+m_i)/d_i$, starting at
$(m_0,d_0)=(0,1)$. Rationalising the reciprocal gives the integer step

$$
a_i=\left\lfloor\frac{h+m_i}{d_i}\right\rfloor,\qquad
m_{i+1}=a_i d_i-m_i,\qquad
d_{i+1}=\frac{D-m_{i+1}^2}{d_i}.
$$

The fractional part of $s$ cannot move the digit past an integer boundary.
Divisibility propagates because $m_{i+1}\equiv-m_i\pmod{d_i}$ and
$d_i$ divides $D-m_i^2$.

Write $t'$ for the conjugate obtained by replacing $s$ by $-s$. Call $t$
reduced if $t>1$ and $-1<t'<0$. The first tail
$t_1=1/(s-h)=(s+h)/(D-h^2)$ is reduced.
The map $T(t)=1/(t-\lfloor t\rfloor)$ preserves these inequalities, as
$\lfloor t\rfloor\ge1$. In the integer step $m_{i+1}<s$ follows from
$a_i<t_i$, and $m_{i+1}>-s$ follows from $m_i<s$ and $a_i d_i>0$ for
$i\ge1$. Thus all denominators stay positive.

For a reduced state $(s+m)/d$, we have

$$
s-m<d<s+m,\qquad 0<m<s.
$$

There are only finitely many such integer pairs. A reduced predecessor of
$z=T(t)$ is unique, since $-1/z'=\lfloor t\rfloor-t'$ determines the
digit $\lfloor t\rfloor$ by taking its floor, and hence determines $t$.
A repeated state therefore gives a return to $t_1$. Let $L$ be the first
positive return time. The digits repeat with this period, and a shorter
period would identify two tails by uniqueness of their infinite expansions.

The reduced predecessor of $t_1$ is $s+h$, so $t_L=s+h$ and $a_L=2h$.
To see the symmetry, put $J(t)=-1/t'$. It is reduced whenever $t$ is, and

$$
J(T(t))=\lfloor t\rfloor-t',\qquad T(J(T(t)))=J(t).
$$

Since $J(t_1)=t_L$, uniqueness of reduced predecessors gives
$J(t_i)=t_{L+1-i}$ for $1\le i\le L$. Taking the floor of $J(t_{i+1})$
yields $a_i=a_{L-i}$ for $1\le i<L$. Thus the block before the terminal
$2h$ is palindromic, including the empty block when $L=1$.

### The norm reads off the next state

Insert $t_{k+1}=(s+m)/d$ into the expression for $\alpha=s$ and compare
rational and irrational parts. This gives $Dq_k=mp_k+dp_{k-1}$ and
$p_k=mq_k+dq_{k-1}$. Subtraction and the determinant identity yield

$$
p_k^2-Dq_k^2=d(p_kq_{k-1}-q_kp_{k-1})=(-1)^{k+1}d_{k+1}.
$$

Since $d_{k+1}<s+m_{k+1}<2s$, the integer test
$(p_k^2-Dq_k^2)^2<4D$ follows at once.

## Pell equations

A solution with $x,y>0$ and $x^2-Dy^2=\pm1$ is coprime and has $x\ge y$.
It satisfies

$$
\left|\frac{x}{y}-s\right|=\frac{1}{y^2(x/y+s)}<\frac{1}{2y^2}.
$$

Legendre's criterion places it among the convergents. By the norm formula,
the next denominator $d_{k+1}$ must be one. The reduced inequalities then
force $s-1<m_{k+1}<s$, so this state is exactly $s+h$. Conversely every
visit to that state gives a solution. The visits have $k+1=jL$ for
$j=1,2,\ldots$ and norm $(-1)^{jL}$.

The numerators grow strictly from $p_0$ onwards and the denominators never
decrease. Thus the first solution of norm $+1$ occurs at $k=L-1$ for even
$L$ and $k=2L-1$ for odd $L$. Norm $-1$ occurs precisely for odd $L$,
first at $k=L-1$. Changing coordinate signs cannot introduce any missing
norm, and zero coordinates cannot give norm $-1$ for $D\ge2$.

### Composition and signs

Write $u=x+ys$ and $N(u)=uu'=x^2-Dy^2$. Multiplication gives the
Brahmagupta–Bhāskara law

$$
(x_1,y_1)(x_2,y_2)=(x_1x_2+Dy_1y_2,\ x_1y_2+x_2y_1),
\qquad N(u_1u_2)=N(u_1)N(u_2).
$$

For $N(u)=\pm1$, the inverse $u'/N(u)$ again has integer coefficients.
Every such unit $u>1$ has $x,y>0$ since $|u'|=1/u<1$. Let $\eta$
be the unit at $k=L-1$, the least such $u>1$. For any positive unit $v$,
choose the integer $j$ with $\eta^j\le v<\eta^{j+1}$. The unit
$v/\eta^j$ lies in $[1,\eta)$ and must equal one. Thus the positive real
units form an infinite cyclic group. Its norm $+1$ subgroup is generated
by $\eta$ for even $L$ and $\eta^2$ for odd $L$. Allowing negative real
values adds an independent factor $\{1,-1\}$.

### A modular obstruction and its failed converse

If a prime $r\equiv3\pmod4$ divides $D$, a negative solution would give
$x^2\equiv-1\pmod r$. Multiplication by $x$ permutes the non-zero
residues, so taking their product and cancelling gives $x^{r-1}\equiv1$.
But $(x^2)^{(r-1)/2}\equiv-1$ since $(r-1)/2$ is odd. This contradiction
works for any multiplicity of $r$.

There is another quick exclusion when $4$ divides $D$. An integer square
is zero or one modulo four, so it cannot be congruent to $-1$.

For $D=34=2\cdot17$ the only odd prime factor is $1$ modulo four. Starting
at $h=5$, the successive reduced pairs are $(5,9),(4,2),(4,9),(5,1)$,
then $(5,9)$ again. They give the digits $1,4,1,10$. The even period
rules out every solution of norm $-1$, although the prime obstruction is
absent. The first positive solution of norm $+1$ is $(35,6)$.

## Hurwitz's bound and its sharp constant

For any positive irrational $\alpha$ put $\theta_k=q_k|q_k\alpha-p_k|$.
The determinant and alternating signs give, for $r=q_{k+1}/q_k$,

$$
1=r\theta_k+\theta_{k+1}/r.
$$

If both errors $\theta$ are at least $1/\sqrt5$, then
$r+1/r\le\sqrt5$, hence $r\le\varphi=(1+\sqrt5)/2$. Equality is
impossible since $r$ is rational. But
$q_{k+2}/q_{k+1}=a_{k+2}+1/r>1+1/\varphi=\varphi$. Therefore every
three consecutive convergents contain one with
$|\alpha-p_k/q_k|<1/(\sqrt5\,q_k^2)$, giving infinitely many.
An integer translation extends the result to all irrationals.

The identity $\varphi=1+1/\varphi$ gives all digits equal to one.
With $F_0=0$, $F_1=1$ and $F_{k+2}=F_{k+1}+F_k$, its convergents are
$p/q=F_{k+1}/F_k$ for $k\ge1$. The step $(p,q)\mapsto(p+q,p)$ negates
$p^2-pq-q^2$, starting from $-1$ at $(1,1)$. This proves Cassini's identity

$$
F_{k+1}^2-F_{k+1}F_k-F_k^2=(-1)^k.
$$

Factoring with $\psi=(1-\sqrt5)/2$ shows that
$q^2|p/q-\varphi|=1/(p/q-\psi)$ on these convergents. As $p/q$ tends
to $\varphi$, the scaled error tends to $1/\sqrt5$.

To exclude better constants for **all** rational approximations, let
$C>\sqrt5$. If $q>0$ and $|p/q-\varphi|<1/(Cq^2)$, then

$$
1\le |p^2-pq-q^2|
=q^2|p/q-\varphi|\,|p/q-\psi|
<\frac{\sqrt5+1/(Cq^2)}{C}.
$$

The first inequality holds because both roots are irrational and the
polynomial value is an integer. The last expression is at most one once
$C(C-\sqrt5)q^2\ge1$. Only finitely many denominators and hence finitely
many fractions can qualify. This proves sharpness.
