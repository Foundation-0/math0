# Tate-twist supercongruence lifts

Higher differences of signed Bala sums at the center −4. Write $C_k=\binom{2k}k$, with falling binomials for signed tops, and
$$V(N)=\sum_{k=0}^N \binom Nk(-4)^{N-k}C_k\binom{mN+sk}{sk},\qquad
\Delta_r=V(np^r)-V(np^{r-1})\quad(r\ge1),\quad \Delta_0=0.$$
Here $n\ge1$, $m\in\mathbb Z$, $p$ prime, $L$ shifts backwards, $u=v_p(n)$, $D_j=1-p^jL$, $Q_j=1-ap^jL+p^{2j+1}L^2$. The trace $a$ is $p$ minus the affine point count on $y^2=x^3+1$ at steps 3,6 or $y^2=x^3-x$ at step 4. Step 6 has a second trace $(-1|p)a$. Equal traces are counted once. The results below use $p\ge5$ unless specified.

## Status

Three tiers, kept separate.

**Argued in prose here, steps 1 and 2, numerically tested on cases whose data is not in this PR (see Computational audit), not formalized**, with $h=r+u$:
$$
 v_p(\Delta_r)\ge3h\ (r\ge1),\quad
 v_p(D_3\Delta_r)\ge4h-1\ (r\ge2),\quad
 v_p(D_4D_3\Delta_r)\ge5h-4\ (r\ge3).
$$
The operator at general fixed $K$ is $\prod_{j=3}^K D_j$. A finite loss independent of $m,n,r$ exists for every $K$ by the argument below. No explicit general loss function is claimed; the claim is existence only. The proposed triangular loss already fails at $K=4$: at $p=5,m=-26,n=1$ both steps give order 11 at $r=3$, against 12. At $p=7$ there is an obstruction at $K=6$ with the explicit witness $(p,s,m,n,r)=(7,1,-1,1,5)$, where $v_p(D_6D_5D_4D_3\Delta_5)=24$ against $7r-10=25$; the $K=5$ witness at $p=5,m=-26,r=4$ gives 17 against 18.

**Conditional operator algebra, formalized in Lean.** `TateLift.lean` contains ten theorems plus two defs, all proved from `Init` alone with `propext` as the only axiom. It certifies the inert staircase, sharp propagation, the linear lift, and the two-layer cubic loss. It does not formalize the binomial or analytic inputs, and it proves nothing about $V$ or the $\Delta$ values: it is abstract sequence bookkeeping only. The `sharp` theorem is proved but never instantiated; propagation of equality is therefore only conditionally formalized. The build and checker results are quoted from a build log that is not committed in this PR, and the kernel was not re-executed under a memory guard.

**Open for the full family.** $v_p(Q_2Q_1\Delta_r)\ge3r-4$ at $r\ge4$ for a single trace remains unproved. The exponent is optimal even at inert primes. The optimality is not uniform in method: for $r\ge5$ it follows from the central-ratio argument, while $r=4$ rests on the exact finite computation at $m=n=1$, which attains 8. The inert staircase follows rigorously from this one estimate and the two initial bounds. The remaining step is a mod-$N^2$ cancellation between the quadratic weight and the derivative of the linear weight. No conclusion about elliptic cohomology is assumed.

$Q_3Q_2Q_1$ alone cannot have slope four, even with an arbitrary fixed loss. $D_2$ does not repair this. $D_3Q_3Q_2Q_1$ passed the $4r-10$ test from $r=7$. The polynomial at step 6 with unequal traces needs separate treatment.

## A reflected two-moment proof

First take $m<0$. Use $x=N$, $M=mx=-l$, $B=l/s$, and set $(C,D)=(0,-x)$ or $(l/2,l)$ at steps 1 or 2 respectively. In this section the plain letter $C$ is a shift, distinct from the subscripted central binomial. For $j=x-k$ put
$$\ A_k=\binom M{sk} C_k
 \begin{cases}(-1)^j C_j&s=1,\\
 4^j\binom{M-k-1/2}{j}&s=2.\end{cases}
$$
Then $V(x)=\sum A_k$. For a verification first treat $M$ as an independent nonnegative variable. Summing the original expression in $z^x w^M$ gives
$[S(1-w)]^{-1}(1-4z/(S(1-w)^s))^{-1/2}$ with $S=1+4z$. For step 1 this is $S^{-1/2}(1-w)^{-1}(1-4zw/(1-w))^{-1/2}$. For step 2 use $S(1-w)^2-4z=(1-Sw)^2-4zSw^2$ to get
$\sum_k C_k S^{-1/2}(zS)^k w^{2k}(1-Sw)^{-2k-1}$. Extract coefficients and extend by polynomiality.

Write $[f]_x=\sum A_k f(k)$ and $U(x)=([1]_x,[k]_x/x)^t$. Both coordinates are integral at $p$, since $k\binom M{sk}=(M/s)\binom{M-1}{sk-1}$ for $k>0$. Also
$$[k^b]_x\in x^2\mathbb Z_p\qquad(b\ge2). \tag{1}$$
Indeed the consecutive ratio is
$$ (k+1)^2 A_{k+1}= (k+B)(k-x)\frac{k+1/2+C}{k+1/2+D}A_k. \tag{2}$$
Alternatively count carries directly. For $q=p^i\mid x$, $q\nmid k$, extraction of $M/(sk)$ accounts in total for at least $v_p(x)-v_p(k)$ when positive. Each such level contributes another digit from $C_k$ when $k\bmod q>q/2$, and otherwise from $C_j$ at step 1. At step 2 the last factor is $(-2)^j\prod_{a=k+1}^x(2a-1+2l)/j!$. Full blocks pay the denominator at every level, and in the latter case the partial block contains $(q+1)/2$ modulo $q$. This proves (1) termwise.

### The digit transfer

Use $A'_{pk}$ at scale $px$ and put $R=A'_{pk}/A_k$. Write $J(a,b)=\binom{p(a+b)}{pa}/\binom{a+b}a$, $T(a)=J(a,a)$. Factorial cancellation gives
$$R=\begin{cases}
 J(l,k) T(k)T(x-k),&s=1,\\
 J(l,2k) T(k) T(x+l)J(x-k,k+l)/T(k+l),&s=2.
\end{cases} \tag{3}$$
For instance the second summand before scaling is
$(-1)^{x-k}\frac{l}{l+2k}\binom{l+2k}{2k} C_k C_{x+l}\binom{x+l}{x-k}/C_{k+l}$.

Group the upper indices into $pk+d$, $|d|\le(p-1)/2$. For $f=1,k$ the exact transform $[f]_{px}=[\mathcal T f]_x$ is
$$\ \mathcal T f=R\left(f(pk)+p^2\sum_{d\ne0}
 \frac{f(pk+d)}{(pk+d)^2} E_d
 \begin{cases}(k+B)(k-x)&d>0,\\ k^2&d<0\end{cases}\right). \tag{4}$$
Here $E_d$ is obtained by iterating (2) for the weights $i^2 A'_i$. For forward steps from $i$ to $i+1$ multiply by
$(1+pB/i)(1-px/i)(i+1/2+pC)/(i+1/2+pD)$,
omitting the first two factors at $i=pk$. For backward steps use reciprocals with $i$ the smaller index. The omitted factors are already outside. All remaining denominators are units, including at the extreme half digits. The outside factors kill the missing endpoint terms. Each $E_d$ equals 1 at $x=0$ and has homogeneous coefficients of degree $b$ in $(x,k)$ divisible by $p^b$, by geometric expansion. The same estimate holds for the inverse powers of $pk+d$.

### Precision ledger for the unit products

Here are details to control reduction denominators. For $a\ge0$ define
$$\ F(a)=\sum_{i=0}^{a-1}\sum_{t=1}^{p-1}\log(1+pi/t)
 =\sum_{b\ge1}\frac{(-1)^{b-1}p^b H_b}{b}S_b(a),
\quad H_b=\sum_{t=1}^{p-1}t^{-b},\quad S_b(a)=\sum_{i<a,\ i\ge0}i^b .
$$
The polynomial $S_b$ loses at most $\lfloor\log_p(b+1)\rfloor$ digits. Expand $i^b$ in falling factorials with integer coefficients and sum the degree-$j$ one to $(a)_{j+1}/(j+1)$. Thus these series converge coefficientwise and uniformly on integral inputs with linearly increasing coefficient orders. Removing multiples of $p$ from factorials gives $\log J(a,b)=F(a+b)-F(a)-F(b)$. The block product at $-1-i$ equals that at $i$ by $t\mapsto p-t$, so $F$ is odd by summing backwards and continuity. Linear terms cancel. In particular $R(0,k)=1$ by (3).

For clarity, in $R-1$ the minimum orders by total degree $d$ are bounded below by
$$\begin{array}{c|cccccc}
d&1,2&3&4&5&6,7,8&\ge9\\ \hline
 &\infty&3&\infty&5-[p=5]&6&\lceil(2d+1)/3\rceil .
\end{array} \tag{5}$$
To see this first consider a log, in odd degree $d\ge3$, so only $b\ge d-1$ enters. Each summand has order at least $b-v_p(b)-\lfloor\log_p(b+1)\rfloor+[p-1\nmid b]$ by summing powers in the residue field. There is an extra digit for $d=p$ from the mixed binomial coefficients of $(a+b)^p$. For $b=2,3$ this bound is at least 3. For $b=4,p=5$ the only nonlinear denominator of 5 in $S_4$ is on the leading term ($S_4=z^5/5-z^4/2+z^3/3-z/30$ also has a linear denominator, which cancels). For $b=5,p=5$ the bound is 4 before the extra digit. For $b=4,5$ at larger primes it is at least 5. For $b=6,p=7$ the bound is 5 before the extra digit at degree 7, and at other primes at least 6. For $b=7$ it is at least 6, for $b=8$ at least 7. For $b\ge9$ one has $b-2\lfloor\log_p(b+1)\rfloor\ge (2(b+1)+1)/3$; this is checked directly on the first block of each $p$-adic range and at the worst cases $b=5^j-1$, $j\ge2$, and then holds by monotonicity between those points. This gives the table for logs. In exponentiating, a product of $q$ log terms has order at least $(2d+q)/3$ before losing $v_p(q!)\le(q-1)/4$. For degrees through 8 the only extra products are $3+3,3+5$. This proves (5).

### Reducing moments without assuming analyticity of the original sequence

For $b\ge2$ solve
$$\ (k-1/2)q(k)-(k+1/2)q(k+1)=k^{b-2}.$$
Take the negative discrete primitive of the right side, adjust its constant to vanish at $1/2$, and divide by $k-1/2$. This gives degree $b-2$ and loses at most $e_b=\lfloor\log_p(b-1)\rfloor$ by the falling factorial argument. Telescoping (2) gives exactly
$$\ [k^b]_x=\left[
 ((k+B)(k-x)(k+1/2+C)-k^2(k+1/2))q(k+1)
 -Dk^2q(k)\right]_x . \tag{6}$$
Every term picks up at least one $x$, with $k$-degree at most $b$. The constant coefficient has at least two $x$'s. A monomial $x^a k^b$ is already of order $(a+\min(b,2))v_p(x)$ on summation by (1). Reduce only while $b\ge2$ and $a+2<J$, leaving terms of order $Jv_p(x)$ as errors. This takes at most $\max(0,J-2-a)$ reductions along a branch, with at most $e_b$ lost per step. The outputs of degrees 0 and 1 in $k$ are expressed in $U$ with $[k]_x=xU_2$. For each fixed $J$ the linear growth in (5) dominates all these losses, so the output coefficients and the error bounds converge uniformly, including for unit $x$. In particular one obtains arbitrary finite expansions in $x$ with bounded denominators, independent of $m,n$.

We record the sharper accounting for $J=5$ on $\mathcal T1-1$.
For $d\le5$ no moment denominator occurs. For $d\ge6$ every coefficient after all reductions retains at least $5-[p=5]$ digits, as follows.

* For a mixed term ($a\ge1$), at most two losses occur. For $6\le d\le8$ use (5) and $e_b\le1$, with $e_b=0$ for $p\ge7$ since $b\le7$. The extra sum in (4) starts in degree 2 with order at least its degree before multiplication by $R$. Products of degree 3 from $R$ with degree 3 or higher, or degree 5 with degree 2 or higher, satisfy the same required bound. For $d\ge9$ use $\lceil(2d+1)/3\rceil-2\lfloor\log_p(d-1)\rfloor\ge5$ (up to 25 check directly, then use the starts of the blocks).
* Pure terms at $x=0$ come solely from
$$p^2 k^2 H(k),\qquad H(k)=\sum_{0<|d|\le(p-1)/2}(pk+d)^{-2}.$$
They have even degree $b$ and coefficient order at least $b$. At $b=6,p=5$ the coefficient has the extra factor 5 from expanding the inverse square. Thus $b-3e_b$ suffices at $b\ge8$ and also at 6 with that correction.

The terms of total degree 2 in the reduced answer vanish **exactly**. Indeed the degree-two polynomial of (4) before reduction is
$p^2 H(0)(2k^2+(B-x)k-Bx)/2$, and $H(0)\equiv0\pmod p$. For an even right side $h(k)$ in the discrete primitive equation, $P(k)=(k-1/2)q(k)$ satisfies $P(1-k)=-P(k)$ by uniqueness, so $q(1)=-h(0)$. Apply this to $H$ term by term. The degree-two contribution of $p^2[k^2H]_x$ in (6) is therefore
$-p^2 H(0)[(B-x)k-Bx]_x/2$, cancelling the remaining mixed and constant terms. Further reductions on terms with an extra $x$ cannot contribute in degree two. The combined degree-two input has order at least 3. For degree four in the output one must also check the degree-two and degree-three inputs of order 3. This point is addressed next.

Put $w=(p-1)/2$, $S_j=\sum_{d=1}^w d^{-j}$, $h_0=2S_2/p$, $f=-H_2/(6p)$. The cubic coefficient of $F$ is $p^3 f$ modulo $p^4$ by the ledger. Let $T_*=\sum_{1\le i<j<p}1/(ij^2)$. Modulo $p$,
$$ T_*=3H_2/(2p),\qquad S_3=-2T_*,\qquad h_0=H_2/p-2S_3.$$
Indeed summing $1/(abc)$ over positive triples of sum $p$ gives $3(H_1^2-H_2)/p$ by multiplying by $(a+b+c)/p$ and reflecting the triangular sum by $b\mapsto p-b$ (equivalently sum by $a+b$). Modulo $p$ the same sum is $-2T_*$ by grouping $a+b$. Here $p\mid H_1$. For the second identity take Bernoulli numbers defined by $z/(e^z-1)$, integral through index $p-2$ by series inversion. Summing $i^{p-2}$ for $0\le i<j$ gives $(B_{p-1}(j)-B_{p-1})/(p-1)$, with $B_k(t)$ generated by multiplying by $e^{tz}$. Against $j^{-2}$ only degree two survives, giving $T_*=B_{p-3}$. Summing $d^{p-4}$ to $w$ gives $(B_{p-3}(1/2)-B_{p-3})/(p-3)=-2B_{p-3}$ using $B_k(1/2)=(2^{1-k}-1)B_k$. Both polynomial formulas follow by subtracting or adding the generating functions. Pairing the full inverse squares gives the third identity.

Write $B_*=\sum_{i<d\le w}1/(id^2)$ with positive indices. Reflection of the upper half and the vanishing cross sum give $T_*=2B_*+S_3$. Consequently
$$ A_*=2B_*-S_3=h_0-3f,\qquad
 O_*=2\sum_{d\le w}d^{-2}\sum_{i=1}^d(i-1/2)^{-1}=2(B_*-S_3)=A_*-18f\pmod p.$$
For the middle equality replace the inner sum by the harmonic sum through $w-d$ minus that through $w$ by reflection. Group $1/(id^2)$ by $k=i+d\le w$ using $1/(kd^2)+(1/i+1/d)/k^2$, and use $S_2=0$ modulo $p$.

Subtract from (4) for $f(k)=1$ the zero-sum polynomial
$$p^3 h_0((k+B)(k-x)(k+1/2+C)-k^2(k-1/2+D)).$$
The entire degree two disappears. In degree three only the $k^2$ term can require reduction, since the pure cube vanishes. Dividing its coefficient by $p^3$ gives modulo $p$
$$\ f\begin{cases}3l+18x&s=1,\\-9l-3x&s=2\end{cases}
 +(B-x)A_*+(C-D)O_*-h_0(B-x+C-D)=0.$$
Indeed the first term expands the cubes in (3). For a pair $\pm d$ the first-order factors in $E$ give the harmonic sums through $d-1,d$ for $B-x$ and twice the half-integer sum for $C-D$. Expanding the squared denominator adds $-2/d^3$ to the former coefficient. Substitution gives the displayed zero in both cases.

Thus with constant integral rows $a,b$ depending on $p,m,s$,
$$ V(px)-V(x)=p^3x^3 aU(x)+p^4x^4 bU(x)+O(p^4x^5). $$
Here and below $O(z)$ means membership in $z\mathbb Z_p$. All terms after reduction of degree at least four retain four digits, as proved above. Similarly
$$U(px)=U(x)+px E U(x)+O(p^2x^2)$$
for an integral matrix $E$. Indeed in (4) for the first moment subtract $pk$. Degree two has order two and no pure square by pairing opposite reciprocal digits. Higher degrees retain three digits by (5) with at most one reduction for $J=3$ (the extra sum now uses a single reciprocal). Divide by $px$.

With $y=x/p$ integral this yields
$$ D_3\Delta_r=p^7 y^4 (aE+(p-1)b)U(y)+O(p^7 y^5),\qquad x=np^{r-1}.$$
Taking $D_4$ once more gives order at least $11+5v_p(y/p)=5h-4$. This proves the stated uniform bounds. The tests support one more digit for the last bound at $p\ge7$. Negative $m$ suffice by approximating any integer by $m-p^j$ and using polynomial continuity.

More generally (4)–(6) give a matrix expansion for $U(px)$ in $x$ to any fixed order with constant term identity and bounded denominators. To expand a filtered difference at the oldest scale $z=np^{r-d-1}$ after $d$ linear factors, substitute these matrices finitely many times. If the leading row is $z^j A U(z)$, the next filter $D_j$ replaces it at the new oldest scale $w=z/p$ by $(pw)^j A(U(pw)-U(w))$, raising the degree by one. Remainders retain bounded denominators. This proves slope $K+1$ with some finite loss, without an infinite analytic interpolation assumption.

## The elliptic obstruction and the exact remaining reduction

At $m=0$, $V(N)=(-1)^N C_N$ by the reflected identity at step 1 and independence of $s$. For $p=5,n=1$, $C_{5^j}$ is a unit by deleting multiples of 5 from factorials (the unit blocks cancel modulo 5). By (5) and the cubic calculation,
$T(x)-1\equiv 6p^3 f x^3\pmod{p^4x^3}$ with $f$ a unit by direct summation at 5. Thus $v_5\Delta_r=3r$ and $\Delta_r/5^{3r}$ is constant nonzero modulo 5. At step 3 the trace is zero. After $Q_1,Q_2$ the respective orders are $3r-3,3r-4$ whenever the oldest input has positive depth, by strict dominance of the last lag each time. At $r=4$ the missing last lag precludes this argument; the optimality there rests on the exact finite computation at $m=n=1$, which attains 8. Applying $Q_3$ keeps the order $3r-4$ for $r\ge7$, and $D_2$ then lowers it by one from depth 8. This rules out any uniform second half-step and proves necessity of further cancellation. The same conclusion at step 4 follows since $a=-2$, and at the second factor the tied leading terms have multiplier $1-a$ modulo 5 after removing the common power, also a unit. The third factor preserves that nonzero digit.

For the inert implication put $F_r=(Q_1\Delta)_r$. If $v_p F_2\ge3,v_p F_3\ge5$ and
$$F_r=-p^5 F_{r-2}+O(p^{3r-4})\quad(r\ge4),$$
then $v_p F_r\ge\lfloor5r/2\rfloor-2$ by induction. The error is strictly higher from depth 5, hence equality at depths 3 and 4 propagates forever on each parity. The two initial bounds are the established $2r-1$ estimate evaluated at $r=2,3$ ($2r-1$ gives 3 and 5). For $p\mid n$, shifting the starting point by $u$ is exact beyond the polynomial degree. At degree four the omitted term for the double quadratic is $p^8\Delta_u$ at the primitive starting point, so the stronger shifted estimate does not follow there.

Here is a precise second-order test still needed. For $m<0$ let $G=-t/(1-t)$, $X=G^m(t^s(2+z+z^{-1})-4)$, $\sigma$ substitute $p$th powers, and $H=p^{-1}\log(X^p/\sigma X)$. After leading monomial cancellation the quotient is 1 modulo $p$, hence $H$ is integral. Writing $N=np^r$,
$$\ \Delta_r/N=\operatorname{CT} X^N G(H-NH^2/2)+O(N^2).$$
Indeed $G^{mN+1}=(1-t^{-1})^{-mN-1}$ gives the signed binomial extraction, and keeping every $p$th coefficient fixes $G$, so the lower value uses $G\sigma(X^{N/p})=GX^N\exp(-NH)$. For $j\ge3$, $v_p(j!)\le(j-1)/(p-1)\le j-3$ for $j\ge4$, and $3!$ is a unit. The constant term is taken on the ring of formal Laurent series in $z$ over $\mathbb Z_p$ completed with respect to the $p$-adic norm, on which it is continuous, so the lift before cohomological reduction is valid. More generally retain all terms through $j=2K$ for error $O(N^K)$ after division, by the same factorial bound.

Set $B_r$ to $N$ times the displayed constant term, $B_0=0$. Then the desired $3r-4$ assertion is **equivalent** to the same assertion on $B$. Indeed the error at each positive depth has order at least $3r$, and each $Q_k$ costs at most $5-2k$ on a cubic error for $k=1,2$. The combined loss is four. A sufficient stronger condition is a decomposition into sequences killed by $Q_1,Q_2$ respectively plus such an error. That decomposition, equivalently the mod-$N^2$ cancellation between the quadratic weight $H^2$ and the derivative of the linear weight, is not established. The trace-zero equation alone supplies no such decomposition.

## Computational audit

`verify.py` replays the modular rows against exact integer sums, convolves the operator polynomials, and checks the bounds, witnesses, and depth vectors. It contains no bare asserts; every check raises on failure. `grid.cpp` is the exact streaming generator behind the recorded rows: it strips prime powers from consecutive terms, accumulates a common unit denominator, and uses Montgomery reduction at radix $2^{128}$ for odd moduli, keeping moduli below $2^{120}$. **This PR cannot run the checker.** `verify.py` loads `jobs.py` (the case list) and reads `data.csv` (one row per case), and neither file is committed here, so `python3 -I -B verify.py` stops with `FileNotFoundError` at line 9. The counts below come from the author's own runs on those files and cannot be reproduced from this PR: at step 6 with distinct traces the single-trace double product fails 122/137 tests, including order 5 at $(p,m,n,r)=(7,-1,1,4)$, and using both traces at both levels passed only one available test at $3r-8$. The claim that output is identical under `-O` and `-W error` is likewise unverified here. The missing files, or a regeneration route with hashes and real verifier output, are still to be added. No general Weil polynomial theorem is claimed.

## Files

- `TateLift.lean` — ten theorems plus two defs, pure `Init`, no Mathlib, no `sorry`/`axiom`/`native_decide`.
- `lakefile.toml`, `lean-toolchain` — single library `TateLift` on Lean `v4.36.0`.
- `verify.py` — replay of the modular verification. Not runnable from this PR because `jobs.py` and `data.csv` are not committed.
- `grid.cpp` — exact streaming generator for the recorded rows.
