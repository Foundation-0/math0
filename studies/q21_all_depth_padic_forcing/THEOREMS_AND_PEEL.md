# Two quadratic filters on Bala differences

Ahraz Arifuddin

## Statements

Use the falling binomial, $C_k=\binom{2k}k$, $W(k)=C_k/4^k$ and

$$
 V(x)=\sum_{k=0}^x\binom xk(-4)^{x-k}C_k\binom{mx+sk}{sk},
 \qquad \Delta_r=V(np^r)-V(np^{r-1}),\quad\Delta_0=0.
$$

Take $s\ge0$, $m\in\mathbb Z$, $n,r\ge1$ integral, $p$ prime and $v_p(0)=+\infty$. With $L$ the backward shift put

$$
 Q_j=1-ap^jL+p^{2j+1}L^2,\qquad F=Q_1\Delta,\qquad G=Q_{21}=Q_2 F.
$$

Set slots zero and one to zero **after each filter**. Thus $G_2=F_2$, $G_3=F_3-ap^2F_2$. The full product applies from depth four. The parameter $a$ is an integer. The matched choice is $a=p+1-\#E(\mathbb F_p)$, including the point at infinity, for

| $s$ | $E$ | trace zero when |
|---|---|---|
| 3 | $y^2=x^3+1$ | $p\equiv-1\bmod 3$ |
| 4 | $y^2=x^3-x$ | $p\equiv-1\bmod 4$ |

**Theorem 1.** For $p\ge5$ and either matched step, with $h=r+v_p(n)$,

$$
 v_p(G_r)\ge 3h-4\quad(r\ge5),\qquad v_p(G_4)\ge8.
$$

At depths two and three the uniform bounds are 3 and 5. At trace zero $v_p(F_r)\ge\lfloor5r/2\rfloor-2$ for every $r\ge2$. There are no exclusions on $m,n$ in this theorem. The bound $3r-4$ is attained at **every** $r\ge4$ within the trace-zero family.

**Extension.** The same bounds hold with $a=0$ for every $s\ge3$ dividing $p+1$. Section 10 proves a larger polynomial version too.

**Theorem 2.** Over arbitrary steps the sharp uniform bound at odd primes is $h$ for both $\Delta_r$ and $G_r$ (for $G$ take $r\ge2$). Section 8 gives an if and only if test for this minimum. Already at $(p,s,m,n)=(5,8,1,1)$ and $a=0$ both orders equal $r$ at every such depth. No fixed loss from $3r$ can cover this family. Even choosing a different single trace for every step and prime cannot work in general.

**Theorem 3.** At $m=0$ or $s=0$ let $c=v_p(C_n)$. For $p\ge5$ the exact criterion for order $3h+c$ is $\sum_{i=1}^{p-1}i^{-2}\not\equiv0\bmod p^2$. Otherwise the order is higher. For $p=2,3$ it is $3h+c-1$. Section 9 gives the first digit, including the two-filter effect.

## 1. Where the four digits go

Here is the algebra that will use the arithmetic. Write $x_r=np^r$. We construct a column $E(x)$ with two integral entries. For $x$ a positive integer and $y=px$ we prove

$$
\begin{aligned}
 V(y)-V(x)&=(yH+y^2J)E(x)+O(y^3),\\
 E(y)&=(M+yD)E(x)+O(y^2).
\end{aligned} \tag{1}
$$

The rows $H,J$ and matrices $M,D$ are integral over $\mathbb Z_p$ and independent of $x$. The second entry in each row of $H,J,M,D$ is divisible by $p$. Moreover $M^2-aM+pI=0$, $\det M=p$. Throughout, $O(z)$ means membership in $z\mathbb Z_p$ entrywise.

The column condition makes $A=HM^{-1}$ and $B=(J-AD)M^{-1}$ integral by the adjugate formula. Thus

$$
 \Delta_r=(A,B)Y_r+O(x_r^3),\qquad
 Y_r=\binom{x_r E(x_r)}{x_r^2 E(x_r)},\qquad
 Y_r=T Y_{r-1}+O(x_r^3),\qquad
 T=\begin{pmatrix}pM&p^2D\\0&p^2M\end{pmatrix}.
$$

This change from the preceding scale to the current one matters. Dividing through by the determinant without the column condition would cost digits twice.

Write $\chi(z)=\sum_{j=0}^4 c_j z^{4-j}$ for the characteristic polynomial of $T$. Its factors are $z^2-ap^i z+p^{2i+1}$ for $i=1,2$, so the coefficients in order are

$$
 1,\quad -a(p+p^2),\quad p^3(1+a^2+p^2),\quad -a(p^5+p^6),\quad p^8.
$$

On cubic errors these give relative orders at least $0,-2,-3,-4,-4$. On the state errors the multipliers at lags $j=0,1,2,3$ are $S_j=\sum_{i=0}^j c_i T^{j-i}$ by telescoping and $\chi(T)=0$. Their orders are at least $0,1,2,5$. For the last use $S_3=-p^8T^{-1}$, whose inverse matrix factor has order at least $-3$ by the block formula. This proves the claimed loss of four. At $r=4$ replacing $(A,B)Y_0$ by zero costs at worst an order-eight term.

For the first filter alone use $\Delta_r=x_r A E(x_r)+O(x_r^2)$ and the first block $pM$. The same calculation gives $2r-1$ from $r=2$, where the discarded input has multiplier $p^3$. This gives the initial bounds on $G$. When $a=0$, induction in $F_r=G_r-p^5F_{r-2}$ gives the staircase since $b_r=\lfloor5r/2\rfloor-2=b_{r-2}+5\le3r-4$ from four, strictly from five. Equality at three and four propagates. At $(5,3,1,1)$ the orders of $F_2,F_3,F_4,G_4$ are $3,5,8,8$ by direct summation. Section 9 supplies equality for $G$ from five on.

## 2. Keeping the two fractional shifts

We prove (1) for $m\ge0$. All valuation conclusions extend to negative $m$ by taking nonnegative integers tending to $m$ in $\mathbb Z_p$, since each fixed finite sum is a rational polynomial in $m$. For the next five sections $s=3,4$, $p\ge5$. Write

$$
 u=1/s,\quad v=1-u,\quad b=1/2,\quad \delta=mx/s,\quad
 A_k=(-4)^x(-1)^k\binom xk W(k)\binom{mx+sk}{sk},\quad B_k=(k-x)A_k/x.
$$

Use square brackets $A[f],B[f]$ for sums with these weights. The letters $A,B$ hereafter denote the sums. For $0\le j\le s$ set

$$
 P_j=\prod_{i=1}^j(1+\delta/(k+i/s)),\quad
 e=P_1-1,\quad f=\gamma\,\frac{\delta}{k+v}P_1,\quad
 \gamma=\begin{cases}1&s=3,\\1-4\delta&s=4.\end{cases}
 \qquad E(x)=\binom{B[e]}{B[f]} .
$$

Every $B_k P_j$ is integral, since $B_k$ uses $-\binom{x-1}k$ and the product shifts $sk$ to $sk+j$ in the last binomial. At step three $f=P_2-P_1$. At four $f=P_3-P_2-4\delta(P_2-P_1)$. This explains the factor $1-4\delta$, including when it vanishes. We never invert it at a unit input.

In reducing polynomials times these two functions use

$$
 (k+u)e=\delta,\qquad (k+v)f=\gamma\delta(1+e).
 \tag{2}
$$

In particular a multiplier $g(k)$ of $f$ leaves $g(-v)f$ and the divided difference times $\gamma\delta(1+e)$. Do the same at $-u$ for $e$. The remaining function of $k$ is called the regular part. Division by these monic linear polynomials preserves coefficient integrality. All series below converge on integral inputs, with the estimates in Section 5.

Put $w=(p-1)/2$, $h_d=\lfloor sd/p\rfloor$, $c_0=4^{p-1}$ and $\mathcal J(l,t)=\binom{p(l+t)}{pl}/\binom{l+t}l$. For $0\le d<p$ define

$$
\begin{aligned}
 R_0&=c_0^{x-k}\mathcal J(k,x-k)\mathcal J(mx,sk)\mathcal J(k,k),\\
 R_d&=R_0\prod_{i=1}^d
 \left(1-\frac{px}{pk+i}\right)\frac{pk+i-b}{pk+i}
 \prod_{\substack{1\le i\le sd\\p\nmid i}}
 \left(1+\frac{pmx}{psk+i}\right).
\end{aligned}
$$

Deleting multiples of $p$ in the factorials gives $B'_{pk+d}=B_k R_d P_{h_d}$, primes denoting scale $px$. At $k=x$ the multiple-of-$p$ term of $A'$ is $R_0(x,x)A_x$. Consequently

$$
 V(px)-V(x)=(R_0(x,x)-1)V(x)+x B[\Phi],
 \quad \Phi=\frac{R_0(k,x)-R_0(x,x)}{k-x}
 +\sum_{d=1}^{p-1}\frac{p R_d P_{h_d}}{pk+d-px}. \tag{3}
$$

At $k=x$ read the divided difference as a derivative. The outside difference is $O(p^3x^3)$ by the product estimate below. Each row of $E(px)$ is $B[\Psi_q]$, where

$$
 \Psi_q=\sum_{d=0}^{p-1}R_d P_{h_d}\,
 \frac{p\delta}{pk+d+q}\begin{cases}
 1&q=u,\\
 \gamma(px)(1+p\delta/(pk+d+u))&q=v.
 \end{cases} \tag{4}
$$

These identities are finite.

## 3. The digits which carry

A digit $d>w$ supplies $p(k+b)$ in $R_d$. Write $R_d=p(k+b)S_d$ there. Thus the half shift disappears. More precisely, at low digits $P_{h_d}$ is $1$ or $1+e$. At high digits the possible products $(k+b)P_{h_d}$ are obtained from

$$
 (k+b)P_1=(k+b)(1+e),\qquad
 (k+b)P_2=(k+b+\delta)(1+e)\quad(s=4),
$$

$$
 (k+b)P_{s-1}=(k+b+(s-2)\delta)(1+e)+(b-v)f .
 \tag{5}
$$

For each $q=u,v$ there is one digit $d_q$ with $d_q+q=p t_q$ for $t_q\in\{u,v\}$. Indeed multiplication by $p$ fixes or exchanges these fractions modulo one. Then $h_{d_q}=st_q-1$, and $d_q>w$ exactly when $t_q=v$. At this digit replace $p\delta/(pk+d_q+q)$ by $\delta/(k+t_q)$. If $t_q=u$ the resulting product with $P_{h_d}$ is $e$. If $t_q=v$ the product including $k+b$ is

$$
 (k+b)P_{s-2}\delta/(k+v)=\delta(1+e)+(b-v)f.
$$

In the second row at digit $d_u$, keep the regular multiplier $p\delta/(pk+d_u+v)$ outside the expression $P_{h_d}(1+\delta/(k+t_u))$. These rules include all possible nonunit denominators.

Reduce by (2). The coefficients of $(e,f)$ in $\Phi$ are
$pH_0+p^2xJ_0+O(p^3x^2)$ and in the two $\Psi$ rows they are $M+pxD_0+O(p^2x^2)$, with integral coefficients. The second columns of $H_0,J_0,D_0$ are multiples of $p$. To see the orders, the regular products $R_d$ at low digits and $S_d$ at high digits, including any extra unit inverses, have constant coefficients integral, linear coefficients in $p$ and terms of degree at least two in $p^2$. A high digit has another $p$ outside. Its explicit $\delta$ in (5) costs no extra $p$, but occurs only linearly. Reducing the $f$ multiplier by (2) can introduce $\delta^2$ only after a divided difference, which costs a further factor $p$ from the multiplier's positive degree in $k$. The coefficient left on $f$ itself is obtained by evaluation at $-v$ and has no explicit $\delta$ from (5). In (4) a nonexceptional factor with numerator $p\delta$ already pays for one degree. This gives the stated orders, and gives the constant matrix explicitly. Its only nonzero entry in row $q$ is in column $t_q$ and equals

$$
 \lambda_q=U_{d_q}(-t_q),\qquad
 U_d(k)=R_d(k,0)=W(pk+d)/W(k).
 \tag{6}
$$

The last identity is on nonnegative integers. The products define its continuous extension.

## 4. Why the regular parts start late

For $j\le s$ and $q\in\{1/s,\ldots,j/s\}$ use the partial fractions

$$
 P_j=1+\sum_q c_{j,q}\frac{\delta}{k+q},\qquad
 c_{j,q}=\prod_{\substack{i\le j\\i/s\ne q}}(1+\delta/(i/s-q)).
$$

The index $i$ starts at one. Differences of distinct fractions are units. In particular $\sum c_{j,q}=j$ by the coefficient of $1/k$ at infinity. The regular part from these simple fractions is the same as in (2), since $e,f$ are proper fractions and the polynomial part is unique degree by degree.

Put $H_d^* =R_d/(pk+d-px)$ for $d>0$. The regular part $\phi$ of (3) inside the bracket is

$$
 \frac{R_0(k,x)-R_0(x,x)}{k-x}
 +p\sum_{d>0}\left(H_d^*(k,x)+
 \delta\sum_{q\le h_d/s} c_{h_d,q}
 \frac{H_d^*(k,x)-H_d^*(-q,x)}{k+q}\right). \tag{7}
$$

Here and below the $q$ in such sums range over positive multiples of $1/s$. We need $\phi\in p^3\mathbb Z_p\langle k,x\rangle$, meaning a restricted series with every coefficient divisible by $p^3$. The product estimates of Section 5 put all terms of degree at least two there. In the last sum the term linear in $k$ in $H_d^*$ has divided difference independent of $q$, so that $\sum c_{h_d,q}=h_d$ removes all the apparent higher powers of $x$ from this coefficient.

Work now over $\mathbb F_p$. Set $H_i=\sum_{j=1}^i 1/j$ for $0\le i<p$, $P(z)=\binom{z+w}{w}$ and $r_d=sd-ph_d$. We have $P(d)=W(d)$, zero for $d>w$, and

$$
 [k]R_d(k,0)/p=P'(d).
$$

Indeed $-(4^{p-1}-1)/p=H_w$ by expanding $2^p$ with $\binom pj/p\equiv(-1)^{j-1}/j$ and separating even and odd indices. For $d\le w$, the logarithmic derivative after dividing by $p$ is $H_w+\sum_{i=1}^d((i-b)^{-1}-i^{-1})=H_{w-d}-H_d$, as for $P$. For $d>w$ only differentiation of $p(k+b)$ survives. This gives $2W(d)/p$ modulo $p$, equal to $P'(d)$ by deleting the single multiple of $p$ in $\prod_{i=1}^w(d+i)/i$ (equivalently compare the two products $\prod_{i=1}^d(w+i)/i$ and $W(d)$ at that factor).

The coefficients of $k,x,mx$ in (7), after division by $p^2$, are respectively

$$
\begin{aligned}
 &H_w^2/2+\sum_{d=1}^{p-1}(P'(d)/d-P(d)/d^2),\\
 &-H_w^2/2+\sum_{d=1}^{w} P(d)(-H_w-H_{d-1})/d,\\
 &\sum_{d=1}^{p-1}P(d)H_{r_d}/d+
 \frac1s\sum_{d=1}^{p-1}h_d(P'(d)/d-P(d)/d^2).
\end{aligned} \tag{8}
$$

For instance, the divided difference in the first term of (7) uses $c_0^{x-k}$ through degree two. In $H_d^*$ the last factor $1-px/(pk+d)$ cancels with the denominator shift, leaving $H_{d-1}$. The incomplete block of units gives $H_{r_d}$, and the sum of the divided differences supplies the term with $h_d$.

All three expressions vanish. For the first, sum the derivative of $(P(z)-1)/z$ over the field. Its value at zero is $H_w^2/2$ since $\sum_{j=1}^w j^{-2}=0$ by reflection. For the second use $P(d)=(-1)^d\binom wd$, $\sum_{d>0}P(d)/d=-H_w$ and $\sum_{d>0}P(d)/d^2=-H_w^2/2$ from the partial fractions of $w!/(z(z+1)\cdots(z+w))$ at zero. Also $\sum_{d>0}P(d)H_d/d=-\sum_{j=1}^w j^{-2}=0$. Indeed, increasing the upper binomial index from $j-1$ to $j$ changes this sum by $\sum_{d=1}^j(-1)^d\binom jd H_d/j=-1/j^2$, by interchanging the two finite sums.

For the third let $K=\sum_{i>0} h_i/i$ and $C=\sum_{d>0}P(d)/d$, with indices below $p$. Then

$$
 \sum_{i\ne d}\frac{h_i}{i-d}=K-sH_{r_d}+sH_d,\qquad
 \sum_{d\ne0,i}\frac{P(d)}{d(i-d)}
 =P'(i)/i-P(i)/i^2+C/i-1/i^2\quad(i>0).
$$

For the first substitute $i=d+t\bmod p$. The two carries are $[r_d+r_t\ge p]-s[d+t\ge p]$. Divide by $t$ and sum, permuting the nonzero residues by $t\mapsto r_t$. For the second use partial fractions and sum $(P(z)-P(i))/(z-i)$ over the field. Substitution reduces the last expression of (8) to $\sum_{d>0}P(d)H_d/d+s^{-1}\sum_{i>0} h_i/i^2=0$ by pairing $h_i+h_{p-i}=s-1$. Finally $\phi(0,0)$ is independent of $m$. At $m=0,x=1$ only $B_0=4$ contributes in (3) and $R_0(1,1)V(1)=-C_p=V(p)$. Thus $\phi(0,1)=0$ exactly. This settles the constant term as well.

For (4) first omit the extra multiplier in row $v$. To restore it take $\gamma(px)$ times $(1-p\delta/(v-u))$ times that row plus $\gamma(px)p\delta/(v-u)$ times row $u$, by partial fractions. The regular part in either unmodified row has a factor $\delta$. After removing it, the coefficient modulo $p^2$ is

$$
 p\left(P'(d_q)+\sum_{d\ne d_q} P(d)/(d-d_q)\right)=0\pmod {p^2},
 \tag{9}
$$

where the parenthesis is computed modulo $p$. In the exceptional term the regular contribution comes from dividing the linear coefficient of $R_{d_q}$ by $k+t_q$, since $P_{h_{d_q}}$ has constant polynomial part one and all its poles precede $t_q$. The other terms use only the constant coefficient of $R_d$ at this precision. Equation (9) follows by summing the polynomial $(P(z)-P(d_q))/(z-d_q)$ over the field. Thus the two regular parts are in $p^2 x$.

## 5. Denominators in two successive reductions

We give the estimates because knowing the regular parts modulo $p^3$ alone would leave a gap at small primes. Define $\mu(j)=j$ for $0\le j\le4$, and $\mu(j)=\lceil(2j+1)/3\rceil$ thereafter. Every term of total degree $j$ of $R_d$, or of $S_d$ after the high factor is removed, has order at least $\mu(j)$. Unit inverses as above preserve the estimate.

To prove this, deleting nonunits gives $\log\mathcal J(l,t)=U(l+t)-U(l)-U(t)$ with

$$
 U(z)=\sum_{i\ge1}\frac{(-1)^{i-1}p^i}{i}
 \left(\sum_{j=1}^{p-1}j^{-i}\right)\sum_{0\le a<z}a^i .
$$

The final power sum is its polynomial continuation. Express powers in falling factorials. Summing a falling factorial of degree $d$ divides by $d+1$, so the coefficient orders at index $i$ are at least

$$
 i-v_p(i)-\lfloor\log_p(i+1)\rfloor+[p-1\nmid i].
$$

This proves convergence. The product over one block $\prod_{j=1}^{p-1}(1+pa/j)$ is invariant under $a\mapsto-1-a$, so summing backwards shows $U$ is odd. Its linear term cancels in $\log\mathcal J$, which starts in degree three. At $i=2,3$ the estimate gives at least 3. At $4,5$ it gives at least 5 except at $p=5$ where it gives 3,4 and the mixed terms of degree five gain a digit from $\binom5j$. At $6,7$ it gives at least 6 apart from $i=6,p=7$, where degree seven gains a digit in the same way. At 8 it gives at least 7. For $i\ge9$, $i-2\lfloor\log_p(i+1)\rfloor\ge(2(i+1)+1)/3$ by checking 9 and the block starts $5^j-1$, $j\ge2$. These bounds imply the stated estimates for the logarithm, also allowing the linear term $(x-k)\log c_0$. Exponentiating a product of $l$ log terms of total degree $j$ gives order at least $(2j+l)/3-(l-1)/4$. Through degree four there is no factorial loss. Finite unit products satisfy the stronger estimate $j$ by geometric expansion. In particular $\mathcal J-1$ starts in degree three with coefficients in $p^3$.

Let $\mathcal T g=(k+b)g(k+1)-k g(k)$. Its inverse takes the falling factorial of degree $j$ in $k$ to the one in $k-1$ divided by $j+b$. This follows by multiplication. Write $e_j^*=\lfloor\log_p(2j+1)\rfloor$. The first inverse loses exactly $v_p(2j+1)$ in this basis. The next can lose at most $e_j^*$ on any polynomial of degree at most $j$.

In (7) the coefficient of $x^a k^j$ has order at least $\mu(j+1+[a>0])$. Indeed the first divided difference gives $\mu(j+a+1)$, the undivided sum gives $1+\mu(j+a)$, and the last divided differences give $1+\mu(j+1)$ and require $a>0$. We already proved a minimum of three. The same bounds hold in falling factorials by the integral triangular change of basis. For $a=0$ we need two inverses, for $a=1$ one, then none. For $j\ge5$, $\mu(j+1)-2e_j^*\ge3$ and tends to infinity, by checking $e_j^*\le1$ and $j\ge(5^{e_j^*}-1)/2$ otherwise. Degrees zero and one lose nothing. At degrees two through four, a single inverse on $a=1$ is covered by order four. For $a=0$ the only unpaid cases are $j=w$ at 5 and 7. Indeed at $j=2,p\ge7$ there is no loss, and at $j=3,4$ a nonresonant first inverse leaves at least four digits.

Those two coefficients equal $\nabla^w\phi(0,0)/w!$ for the **forward** difference in $k$. The finite calculation is

$$
 \phi(k,0)=\frac{U_0(k)-1}{k}
       +p\sum_{d=1}^{p-1}\frac{U_d(k)}{pk+d},\qquad
 \nabla^w\phi(0,0)\equiv
 \begin{cases}5^6\bmod 5^7&p=5,\\2\cdot7^6\bmod 7^7&p=7.\end{cases}
$$

Use $-\log c_0$ for the first quotient at zero, summing its first eight terms. All later orders are at least seven. The verifier evaluates these rational sums directly. This pays both losses.

For (4) after removing $\delta$ in the unmodified rows, a nonexceptional digit gives order at least $1+\mu(j)$ in degree $j$ of $k$. The exceptional digit gives at least $\mu(j+1)$ by division by $k+t_q$ and partial fractions with the earlier poles. These bounds, with (9) in degree zero, preserve two digits under one inverse. All estimates tend to infinity with the degree, so the reductions also apply to the series.

## 6. Summing the regular parts

We must still show that no additional sequence contributes at degree two. Put $L_q=B[\delta/(k+q)]$. For $p\mid x$ each of these sums is integral even termwise with its weight, by triangular inversion of the partial fractions of $P_j-1$ whose diagonal coefficients are then units. Also

$$
 L_1(x)\in x\mathbb Z_p\qquad (p\mid x).
$$

Indeed use the unmodified (4) at $q=1$ to compute $L_1(px)$. All digits except $p-1$ already give $O(px)$ since $B_kP_{h_d}$ is integral. The last one gives $p B[(k+b)S_{p-1}(P_s-P_{s-1})]$. This is in $p$ even when $x$ is a unit. For $p\mid x$, $P_s-P_{s-1}$ has simple fraction coefficient $1+O(x)$ at $q=1$ and $O(x)$ at every earlier pole. Splitting the multiplier at $k=-1$ leaves a multiple of $pL_1(x)$ plus $O(px)$. This proves the assertion inductively.

For any polynomial $g$ the exact identities are

$$
\begin{aligned}
 B[\mathcal T g]&=x(A+B)[g]-B[(k+b)(P_s-1)g(k+1)],\\
 A[g]&=g(0)V+x(A+B)[(g-g(0))/k].
\end{aligned}
$$

The first uses $k^2 A_k/x=(k-1+b)B_{k-1}P_s(k-1)$ and the second uses the definition of $B_k$. In particular, writing $Z(k)=(k+b)g(k+1)$, the first line is

$$
 \sum_q(q-b)c_{s,q}g(1-q)L_q+x g(0)V+
 x B\left[g-\frac ms\sum_q c_{s,q}\frac{Z(k)-Z(-q)}{k+q}\right]
 +x^2(A+B)[(g-g(0))/k]. \tag{10}
$$

The polynomial inside $B$ has degree at most that of $g$. This is the degree bound needed for the second inverse in Section 5.

Write $\phi=\phi_0(k)+x\phi_1(k)+O(p^3x^2)$ and take $g=\mathcal T^{-1}\phi_0$. We claim $g(0)=0$ exactly. The function $\phi_0$ is independent of $m,s$. Set $m=0$ and $x=p^t$. Then all $L_q$ vanish. Equations (3) and (10) give $V(px)-V(x)=x^2g(0)V(x)+O(x^3)$, applying (10) once to $\phi_1$ and to the remaining regular bracket. The left side is $O(x^3)$ by the centre product, while $V(x)$ is a unit. Let $t$ tend to infinity. This proves the claim, removing the first terminal coefficient and the scalar term simultaneously.

Now take $p\mid x$. In (10) retain $c_{s,q}$ through linear order in the first sum and only its constant in the bracket. Apply (10) once more to that bracket plus $\phi_1$, retaining only the constant pole coefficients. The residual error in $B[\phi]$ is $O(p^3 x^2)$ by Section 5. The half pole always has multiplier zero, and the second terminal term is absorbed since $xL_1=O(x^2)$. This leaves only $L_u,L_v$ with coefficients in $p^3$ through degree one in $x$. Convert to $E(x)$ by $E_u=L_u$ and

$$
 E_v=\gamma\left((1-\delta/(v-u))L_v+\delta L_u/(v-u)\right).
$$

The inverse is integral for $p\mid x$ and its expansion through degree one suffices. Likewise the regular parts of (4) already have a factor $p^2 x$, so one application of (10) leaves just these two coordinates with error $O(p^2 x^2)$. Hence the corrections to $H_0,J_0,D_0$ are in $p^2,p,p$ respectively. At unit $x$ the same corrected formulas hold since the regular parts and the corrections themselves are already within the errors in (1), using integral $E(x)$. This proves (1) with its column conditions.

## 7. The trace of the two shifts

The odd logarithm of Section 5 gives $U_0(-k)=1/U_0(k)$. By reflecting the second finite product in (6),

$$
 U_d(k)U_{p-1-d}(-k-1)=p\,\frac{k+b}{pk+d+b}.
$$

Indeed divide the two finite products by $U_0(k+1)/U_0(k)=\frac{k+1}{k+b}\prod_{i=0}^{p-1}(pk+i+b)/(pk+i+1)$. The reflected factors have numerator $pk+i+b$ and denominator $pk+i$ for $d+1\le i\le p-1$. Cancel before evaluation. At $k=-t_q$ the result is $p(b-t_q)/(b-q)$. When the columns are exchanged this gives $M^2=-pI$. The trace is zero by the cube permutation at step three and by pairing $x,-x$ at step four. This proves the inert case entirely by products.

In the split case $M$ is diagonal with product $p$. To identify its unit eigenvalue we use the [classical Frobenius equation](https://math.mit.edu/classes/18.783/2023/LectureNotes8.pdf#page=2) $\pi^2-[a]\pi+[p]=0$ on the reduced elliptic curve. Here are the details of the passage to coefficients. Put $y=\sqrt{1-t^s}$ with constant one. Use the path $(-t,y)$ at step three and $(t^{-2},y/t^3)$ at step four on the respective curves. Translate the first by the inverse of its initial point. Both paths are integral in the formal group at the identity, the second with parameter $-t/y$. The invariant differential pulls back to a unit times $dt/y$. Its primitive, up to that unit, is

$$
 \ell(t)=\sum_{k\ge0} W(k)t^{sk+1}/(sk+1).
$$

For the path $P(t)$ the point $[p]P(t)-[a]P(t^p)+P(t^{p^2})$ has parameter in $pt\mathbb Z_p[[t]]$ by reduction. Its formal logarithm belongs to the same ideal since integration in degree $j$ costs at most $v_p(j)$ and $j-v_p(j)\ge1$. Additivity follows from invariance and zero constant. Thus $p\ell(t)-a\ell(t^p)+\ell(t^{p^2})$ belongs to this ideal. At degree $p^r$, $r\ge2$, this gives

$$
 b_r-a b_{r-1}+p b_{r-2}\in p^r\mathbb Z_p,\qquad
 b_r=W((p^r-1)/s).
$$

These are units since the repeated digit $(p-1)/s$ doubles without carry. Successive ratios converge by (6) to $U_{(p-1)/s}(-u)$. Dividing by $b_{r-2}$ and taking the limit proves the quadratic for this entry, hence also for the other by their product. This completes Theorem 1.

## 8. A test at arbitrary steps and a counterexample at every depth

Let $p$ be odd, $N=np^r=l p^h$ with $p\nmid l$, $h=r+v_p(n)$. Write $q=(4^{p-1}-1)/p$. Work in $\mathbb F_p$ with basis vectors $[i]$ indexed by $0\le i\le\lfloor s/2\rfloor$. Define

$$
 z_1=q[0]-\sum_{d=1}^w\frac{W(d)}d[\lfloor sd/p\rfloor],
 \qquad
 R[i]=\sum_{d=0}^w W(d)[\lfloor(i+sd)/p\rfloor],\qquad
 z_h=R^{h-1} z_1.
$$

Use a linear functional defined at $[i]$ by

$$
 \Lambda[i]=(-4)^l\sum_{j=0}^{l-1}(-1)^j\binom{l-1}j W(j)
 \binom{ml+sj+i}{sj+i}.
$$

Then

$$
 \Delta_r/N\equiv d_h:=\Lambda z_h\pmod p,\qquad
 G_r/N\equiv d_h-a d_{h-1}\pmod p\quad(r\ge2). \tag{11}
$$

Both quotients are integral at $p$. Thus nonvanishing is necessary and sufficient for the exact minimum. The shift by $v_p(n)$ in $h$ does not restart the filters.

Here is a proof. First take $m\ge0$. Pair $k=pt$ with the input term at $t$ for $N/p$. The three binomial ratios can be replaced by one modulo $p^{h+1}$ **after multiplication by the lower term**. To check the precision, let $e=\min(h-1,v_p(t))$. For nonnegative $A,B$ both divisible by $p^e$, $\mathcal J(A,B)-1$ has order at least $2+2e$. Indeed deleting multiples leaves the product of $1+pA/i$ over units $1\le i<pB$. Pair $i,pB-i$, so each pair differs from one by $p^2 A(A+B)/(i(pB-i))$. This applies to all three ratios. The lower binomial $\binom{N/p}t$ has order at least $h-1-e$ by extracting $(N/p)/t$ for $t>0$. Hence the claim, including the endpoints.

Only the power of $-4$ changes at the first surviving digit. With $a'=N/p-t$, use $(1+pq)^{a'}-1\equiv pa'q\bmod p^{2+v_p(a')}$ for $a'>0$, by the binomial expansion. The normalized contribution thus uses $q\binom{N/p-1}t$, with the last endpoint omitted. For $p\nmid k$, divide out $N$ directly to obtain $\binom{N-1}{k-1}/k$.

For clarity, in the unpaired case put $k=j p^h+D$ with $1\le D<p^h$ and units digit $d$. By $(1+z)^p\equiv1+z^p$, the first binomial after division has sign $(-1)^{D-1}$ times $\binom{l-1}j/d$. The factor $(-4)^N(-1)^k W(k)$ leaves sign $-(-1)^j$ and $W(j)$ times one $W$ per digit of $D$. A digit greater than $w$ forces a carry on doubling and gives zero. The last binomial reduces to $\binom{ml+sj+\lfloor sD/p^h\rfloor}{sj+\lfloor sD/p^h\rfloor}$. The paired contribution follows the same calculation with $h-1$ digits of $t$ below $j$, sign $(-1)^j$ and initial coefficient $q$. Reading digits from the units end updates the carry by $i\mapsto\lfloor(i+sd)/p\rfloor$. This is exactly $z_h$. Continuity extends the result to signed $m$. In the filters only the terms $\Delta_r-ap\Delta_{r-1}$ survive division by $N$ and reduction modulo $p$. The early slots obey the same rule.

Take $p=5,m=n=1$, so $\Lambda[i]=i+1$ modulo five. Trailing zero coordinates are suppressed.

* At $s=8$, $z_1=(1,2,0,2)$, $z_2=(0,4,1,0)$ and $Rz_2=3z_2$. Hence $d_1=3$ and $d_h=3^{h-2}$ for $h\ge2$. With $a=0$ the minimum is attained for all $r\ge2$. Even the raw order is exactly $r$ from one on.
* At $s=12$, $z_2=(0,0,4,1,1,4)$ and $R^4z_2=z_2$. The digits starting at two repeat $0,2,3,1$. At $r=4j+3$ the normalized second filter has digit two for **every** $a$. This also rules out a single trace with any fixed intercept on slope three.

In fact every odd prime attains the minimum with $a=0$. At 3 take $s=8,m=n=1$. The states at two and six coincide and the digits through five are $1,1,1,2,2$. For $p\ge5$ take $s=p-1,n=1$. Put $\eta_i=\sum_{d=i+1}^w W(d)/d$ for $1\le i<w$. On differences $[i]-[i-1]$ the operator $R$ is diagonal with eigenvalue $W(i)$, since only $d=i$ crosses a carry boundary. Also $z_1=-\sum_{i=1}^{w-1}\eta_i([i]-[i-1])$ by $\lfloor sd/p\rfloor=d-1$ for $1\le d\le w$ and the zero total mass from (8) and $q=-H_w$. At $m=-1$ the functional has only its first difference nonzero. This suffices if $\eta_1\ne0$. Otherwise $p\ge7$ and $\eta_2=-W(2)/2\ne0$. At $m=-2$ the second difference $\Lambda[2]-\Lambda[1]$ is nonzero and all later ones vanish. These choices can be replaced by $p-1,p-2$ since the active indices are less than $p$.

The step itself can still force additional digits. At $s=p=5,m=1,n=1,a=0$ the orders of $G_3,G_4,G_5$ are $4,7,9$. At the same step with $(m,n)=(3,2)$ one gets $V(2)=40672$, $V(10)=557685434623077887089260672$. The five raw orders are $4,7,10,12,15$ and the filtered orders from two are $7,7,10,12$. Slot one is zero by definition. A first difference cannot test a four-lag cancellation.

### Exact classes beyond the first digit

For fixed $p,s,n,r,a$ there is also a finite residue test in $m$ for **all** equalities and exceptions to a specified nonnegative bound $B$, including $B=3r-4$ at $r\ge2$. It can be considerably larger than (11). For $s=0$ use Section 9. Otherwise put $D=snp^r$ and

$$
 t=\max(0,B+1+\lfloor\log_p(sn)\rfloor-v_p(n)).
$$

Compute the forward differences $b_j=\sum_{i=0}^j(-1)^{j-i}\binom ji G_r(i)$ modulo $p^{B+1}$ for $0\le j\le D$, with $i$ in place of $m$. For each $0\le u<p^t$ reduce $\sum_j b_j\binom uj$ to its least residue $R_u$. The complete failed classes are $m\equiv u\bmod p^t$ with $p^B\nmid R_u$. Exactly the classes with $R_u\in\{p^B,2p^B,\ldots,(p-1)p^B\}$ attain equality. Zero gives a strict lift. The same rule applies to the raw difference. Indeed the degree bound gives Newton interpolation over the integers, and at each scale $x=np^i$ the shift in the top argument is $p^t x$. Vandermonde's identity and $v_p\binom{p^t x}j\ge t+v_p(x)-v_p(j)$ for $1\le j\le sx$ prove periodicity. This is an exact parameterised test, with no claim of a short list uniform in the other four parameters.

## 9. The centre and its first surviving digit

At $m=0$ or $s=0$, taking the constant term of $(z+z^{-1}-2)^N=z^{-N}(z-1)^{2N}$ gives $V(N)=(-1)^N C_N$. Let $N=l p^h=np^r$ as before, $c=v_p(C_n)$ and $S_j(A)=\sum_{0<i<A,\ p\nmid i}i^{-j}$. Deleting nonunits gives

$$
 T_N=C_N/C_{N/p}=\prod_{0<i<N,\ p\nmid i}(1+N/i).
$$

In particular $v_p(C_{N/p})=c$, the number of carries in doubling $n$ by the factorial valuation formula. Except for $p=2,h=1$ the signs at the two scales agree and the units pair freely. Each pair has product $1+2N^2/(i(N-i))$. Use

$$
 2/(i(N-i))=N^2/(i^2(N-i)^2)-i^{-2}-(N-i)^{-2}
$$

to get $T_N-1\equiv-N^2 S_2(N)\bmod p^{4h}$.

For odd $p$, reflection gives $S_3(p^j)\equiv0\bmod p^j$. Expanding reciprocal squares in blocks gives $S_2(dp^j)\equiv dS_2(p^j)\bmod p^{2j}$. For $d=p\ge5$ this holds modulo $p^{j+2}$, since at $j=1$ the first and second powers of the block indices both sum to zero modulo $p$. Also $S_2(p)\equiv0\bmod p$ for $p\ge5$. Iterating gives $S_2(N)\equiv(N/p)S_2(p)\bmod p^{h+1}$. Hence for $p\ge5$

$$
 \frac{\Delta_r}{p^{3h+c}}\equiv K:=(-1)^n(C_n/p^c)\,l^3\left(-S_2(p)/p\right)\pmod p.
$$

In particular the order equals $3r$ if and only if $p\nmid n$, doubling $n$ has no carry, and $S_2(p)\not\equiv0\bmod p^2$. The last test is equivalent to failure of the Wolstenholme-prime congruence $C_p\equiv2\bmod p^4$ by taking $N=p$. At higher lifts the exact order is $c+v_p(T_N-1)$ by the product, without assuming a maximum possible lift.

At 3 the block estimate modulo $3^{j+1}$ suffices and $S_2(3)$ is a unit. At 2 the derivative factor two gives the block estimate modulo $2^{j+1}$ and $S_2(2)=1$. Both give $v_p(S_2(N))=h-1$. At $p=2,h=1$ the middle factor is 3 and all pairs are one modulo eight. The sign change uses $T_N+1\equiv4\bmod8$, giving the same formula $3h+c-1$.

For $p\ge5$, the last two lags in Section 1 now give

$$
 G_r/p^{3h+c-4}\equiv
 \begin{cases}
 -aK&r=4,\\
 (1-a)K&r\ge5
 \end{cases}\pmod p .
$$

For either matched curve $1-a$ is a unit. Indeed the affine point count is odd by pairing opposite ordinates and counting roots. Thus $a\equiv1\bmod p$ would require an affine count $p-1$ or $2p-1$. The first is even. The second requires just one root and every other value a nonzero square. The quartic-step cubic has three roots and the other cubic with only one root has bijective cubing, ruling this out. At $a=0,r=4$ the order is $3h+c-3$ if $K$ is a unit by the unique lag two. For $p=5,7,n=1$ the criterion gives a unit, proving the asserted sharpness for every $r\ge5$. At 3 with $a=0,n=1$ the centre alone gives $3r-5$ from depth five, and at 2 the corresponding $3h+c-5$ has $c\ge1$.

## 10. More shifts and one common quadratic

**Theorem 4.** Let $p\ge5$, $3\le s\le p+1$, $p\nmid s$, $g=\lfloor(s-1)/2\rfloor$. There is a $2g$ by $2g$ matrix $M$ specified below. Write $P(z)=\det(I-zM)$. For full convolution on $\Delta$ with $\Delta_0=0$,

$$
 v_p\big((P(p^2L)P(pL)\Delta)_r\big)\ge3r-4g\qquad(r\ge4g).
$$

For $r>4g$ replace $r$ on the right by $r+v_p(n)$. **Whenever $s\mid p+1$**, the two original quadratics with $a=0$ suffice, with the same bounds and staircase as in Theorem 1. For example $p=5,s=6$ is included. In general the degree of the annihilating polynomial matters.

Finite support beyond $s\mid p+1$ is one row. At $p=7$, $s=5$, $m=n=1$ the verifier takes $P(z)=1+p^2z^4$, the reduced $L$-polynomial of $y^2=x^5+1$ as computed from point counts over $\mathbb F_7$ and $\mathbb F_{49}$, and finds the order of the filtered difference at $r=8$ to be exactly $16=3r-4g$. The raw difference has order 13 there.

The row assumes $\det(I-zM)$ is this polynomial and does not test that. It covers only $r=4g$, so the gain at $r>4g$ has no finite check.

Here are the changes to the proof. Keep $b=1/2$, $q_j=j/s$. Take indices $1\le j<s$ omitting $2j=s$, and call them low for $j\le g$, high for $j>s/2$. Use the coordinates $E_j=B[e_j]$ where

$$
 e_j=\begin{cases}
 P_j-P_{j-1}&j\le g,\\
 ((k+b)(P_j-P_{j-1})-\delta P_g)/(b-q_j)&j>s/2 .
 \end{cases}
$$

Include $j=s$ only as a terminal coordinate. These expressions are integral against the weights. All $b-q_j$ used here are units. The products telescope to

$$
 P_j=1+\sum_{i\le j}e_i\quad(j\le g),\qquad
 (k+b)P_j=(k+b+(j-g)\delta)P_g+\sum_{s/2<i\le j}(b-q_i)e_i
 \quad(j\ge g).
$$

The omitted middle term for even $s$ contributes $\delta P_g$. At low indices $(k+q_j)e_j=\delta P_{j-1}$. At high ones,

$$
 (k+q_j)e_j=\delta P_g+
 \frac{\delta}{b-q_j}\left((j-1-g)\delta P_g+
 \sum_{s/2<i<j}(b-q_i)e_i\right).
$$

These identities replace (2) and (5). Each divided difference sends a coefficient to earlier indices with at least one factor $\delta$, without increasing its degree in $k$. The fractions are proper and the half pole cancels. Among indices below $s$ all shift differences are units, including at $s=p+1$. Thus by taking residues the change from simple fractions to these coordinates is triangular over integral polynomials in $\delta$ with identity constant term. At scale $px$ each degree $i$ in $x$ in this change has a factor $p^i$.

For row $i$ choose $1\le j<s$ with $pj\equiv i\bmod s$. Then $d=pq_j-q_i$ is a digit with $h_d=j-1$, since $1\le i\le p$. It exceeds $w$ precisely for $j>s/2$ (at the closest possible shift use $p\ge s-1$). The only nonzero entry is

$$
 M_{ij}=U_d(-q_j).
$$

Indeed the exceptional digit in the simple-fraction row gives $R_d e_j$ when low, and $p S_d(\delta P_g+(b-q_j)e_j)$ when high. Other digits in (3) and (4) use $P_{h_d}$ with $h_d\le g$ at low digits and $h_d\ge g$ at high digits. Thus Section 3 applies with every high column divisible by $p$. In detail, for a low multiplier the first divided difference gains one $p$ and a second gains at least two in total. Each low reduction introduces only one $\delta$. For a high multiplier the external $p$ pays for the explicit linear $\delta$ in the product formula on the low columns. A quadratic $\delta$ in the reduction of a high coordinate occurs only after another divided difference. A transfer between high columns also requires a divided difference, so their linear coefficients retain the additional digit. The triangular change at $px$ preserves these estimates. Sections 4 and 5 use only indices below $s$ in the transferred products. The exceptional simple fraction still has all poles of its prefix strictly earlier. Thus (7)–(9) and the same inverse estimates apply.

At $s=p+1$ one must avoid partial fractions between $q_s$ and $q_1$. In (10) use the exact identity

$$
 (k+b)(P_s-1)=\delta\left(\sum_{j=1}^g P_{j-1}+(s-g)P_g\right)
       +\sum_{j\text{ low or high, including }s}(b-q_j)e_j .
$$

The projection at degree zero in $x$ is now $\sum_j(q_j-b)(\mathcal T^{-1}\phi_0)(1-q_j)E_j$. The regular remainder gains $x$ and does not increase polynomial degree by the two multiplication rules. Terms with $x$ times coordinates are retained through degree one as in Section 6. The terminal coefficient vanishes at degree zero by $(\mathcal T^{-1}\phi_0)(0)=0$.

For completeness $E_s(x)=O(x)$. At $K=pk+d$ its upper fraction is

$$
 \frac{p\delta}{b-1}\left(\frac{K+b}{K+1}P'_{s-1}-P'_g\right).
$$

Only the first term at $d=p-1$ needs attention. In $B'_K P'_{s-1}$ the last product in $R_d$ extends through $sp-1$, giving exactly the lower prefix $P_{s-1}$ and an integral multiplier with factor $p(k+b)$. The contribution is therefore $pB[\psi(k,x)((b-1)e_s+\delta P_g)]$ for an integral restricted series $\psi$. Evaluate at $k=-1$ and apply the multiplication rule to the divided difference. This gives a multiple of $p E_s(x)$ plus $O(px)$, proving the assertion inductively. These calculations prove (1) in the larger dimension, including the endpoint.

The nonzero entries of $M$ in low columns are units, and those in high columns have order one by the extracted factor and $b-q_j$ being a unit. Therefore the change to $Y_r$ remains integral. Now $\det T$ has order $8g$ and $T^{-1}$ has order at least $-3$. For $\chi$ of degree $4g$, its coefficient $c_i$ has order at least $8g-3(4g-i)=3i-4g$ by expanding $\det(I-zT)$ from the highest term using $T^{-1}$. Also $S_j=-\sum_{i>j}c_i T^{j-i}$ has order at least $3j-4g$. This proves the full bound, including the initial omission with multiplier $c_{4g}$. If $s\mid p+1$, Section 7 pairs each row with its complementary row and gives $M^2=-pI$. The quartic $(z^2+p^3)(z^2+p^5)$ already annihilates $T$ since the two factors kill the respective diagonal blocks. The argument of Section 1 applies unchanged.

## 11. Six questions about the bound

**L0. Which observation needs proof?** At $(5,3,1,1)$ the orders of $G$ from four start $8,11,14,17$. At $(5,8,1,1)$ they start $4,5$. The second step of the filter alone does not determine the slope.

**L1. Why does the step matter?** Delete multiples of $p$ in the factorials. The remaining digit acts on fractional shifts $j/s$. Equation (11) gives the obstruction even when the shifts collide modulo $p$.

**L2. Which shifts survive?** A digit above the middle introduces $p(k+1/2)$. The half denominator cancels. The endpoint at $k=-1$ has order at least that of $x$, while its sole potentially dangerous coefficient is exactly zero by the central binomial product.

**L3. Why two copies?** One regular reduction transfers the shifted sums to first order. Two reductions transfer the difference to second order. The remaining state has components $xE$ and $x^2E$, with diagonal actions $pM$ and $p^2M$.

**L4. Why four digits?** The determinant in the two-coordinate case contributes eight powers at lag four. A cubic input has lost twelve there. The complementary-minor estimate controls errors injected inside the recurrence as well. On the centre that last term actually wins at trace zero.

**L5. Where could a digit have been lost earlier?** Inverting $\mathcal T$ on degree $j$ divides by $j+1/2$. Two uses exceed the generic coefficient estimate only twice. The two finite differences at 5 and 7, the unit product and the elementary harmonic sums account for those digits. Reflection alone identifies the common inert quadratic. The split identification additionally uses elliptic Frobenius.
