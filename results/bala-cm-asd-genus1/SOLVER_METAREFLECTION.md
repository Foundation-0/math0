# Solver Metareflection: What Had to Be Proved After the First 1,296 Checks Passed

The most useful result in the first minute was a failure. The step-six product had passed the inherited example; changing the sign of the shift cost a digit, and widening the range of $n$ cost a second attractive conjecture. The harder lesson: both statements could have been fixed without any proof that elliptic curves control these sums.

## 1. From conjecture to the three proofs

Conventions: $C_k=\binom{2k}{k}$, falling products for signed tops, $\Delta_r=v(np^r)-v(np^{r-1})$, $\Delta_0=0$ even if $p\mid n$, $L$ the backward shift, $Q_a=1-paL+p^3L^2$, base $c=-4$, $p\ge5$ prime.

The opening exact grid (six primes 5–19, three steps, nine signed shifts, $n=1,2,3$, depths to 5) passed all 1,296 step-3/4 recurrence checks at $2r-1$. At step 6 the distinct traces at $p=7,19$ demanded attention; at $p=7$, $m=-1$, $n=1$ the product orders were 6 and 8 at depths 4 and 5, so the stronger claim was known false before the weaker one was known true.

**Why the measure factor survived.** With $G=(1-t^{-1})^{-1}=-t/(1-t)$, $F=t^s(2+z+z^{-1})-4$, $X=G^mF$, one has $v(N)=\operatorname{CT}GX^N$; the extra 1 in the exponent matters. Cartier fixes $G$, so the lower scale is $\operatorname{CT}G\,\sigma(X^{N/p})$, and $d_r=\Delta_r/N\equiv T_r(G(H_F+mH_G))\pmod{p^r}$. Pairing indices shows $GH_G$ is an integral Euler primitive, so the $mH_G$ term drops by integration by parts. With $y^2=1-t^s$, $\alpha=(1-y)/(1+y)$, factoring $F=-(1+y)^2(1-\alpha z)(1-\alpha/z)$ and summing both geometric tails gives the Poisson kernel $P$ with $PF=-4y$, isolating $\theta=-GH_\alpha$ and $d_r\equiv T_r(P\theta)\pmod{p^r}$. The measure was testable: reconstructing $H_\alpha$ independently from $D\log\alpha=s/y$ and its constant term, 202 Cartier coefficients and 40 transfers via $PF=-4y$ were checked; removing $G$ spoiled 38 of 40.

**Paying for every division in the pole reduction.** A reduction over $\mathbb{Q}_p$ could erase the very digit being proved. With $R=(1+Y)/(A+B)$ and $U=(R-1)/(R+1)$, the odd expansion $H_\alpha=\frac4p\sum_j U^{2j+1}/(2j+1)$ gives, at assigned order $k$, integral combinations of odd poles $y^{-l}$, $1\le l\le p-2+2k(p-1)$. Since $-G=(t+\cdots+t^s)/y^2$, the differentiated recurrence $f_{l+2}=\frac{2}{sl}Df_l+\frac{sl-2i}{sl}f_l$ reduces everything to $\omega_i=t^i/y$ ($1\le i<s$, $2i\ne s$) plus an integral derivative, with total denominator loss at most $\lfloor\log_p l\rfloor\le k$ because $p-2+2k(p-1)<p^{k+1}$ for $p\ge5$. The subtle part is integrality of the whole iteration; the referee check is the prefix count $\lceil H/q\rceil-\lfloor(H-1)/q\rfloor=1$ at each modulus $q=p^v$.

**The elliptic argument covered only half the indices.** Low indices $i<s/2$ pull back $dx/(2Y_E)$ to a unit multiple of $\omega_i\,dt/t$ via $(-t,y)$ for step 3, $(t^{-2},y/t^3)$ for step 4, and the two step-6 maps; the formal-group Frobenius equation gives $b_{pn}\equiv a_i b_n\pmod p$ and $\nu_p(b_{p^2n}-a_i b_{pn}+p b_n)\ge2+\nu_p(n)$. High indices $j=s-i$ split by $p\bmod s$: in the split case the doubling carries make $\omega_j$ an integral derivative; in the inert case ($a_i=0$) the unit ratio $U(h)=W(ph+b)/W(h)$ with $b=(pi-j)/s<(p-1)/2$ extends continuously to $\mathbb{Z}_p$ via $U(h+p^d)\equiv U(h)\pmod{p^{d+1}}$, yielding $(C^2-a_iC+p)\omega_j\in pD\mathbb{Z}_p[[t]]$ without any ordinarity hypothesis.

**Three corrections to what the first grid suggested.** (i) The $p\mid m$ extra-digit upgrade failed: the wider $n$-sweep produced 128 exceptions, and $p=m=13$, $n=5$ attains $[3,5,7,9]$. (ii) No single integer trace can replace the two traces at $s=6$, $p=7$: $m=1$ forces $c'\equiv10\pmod{49}$, $m=2$ forces $38$. (iii) The lift and the determinant sign matter: replacing $-4$ by $+3$ at $p=7$ or flipping the $p^3$ sign at $p=5$ drops the order from 5 to 4.

**The separate proof at 5.** The detector $f(c)=c^5+10c^4+60c^3+200c^2+349c+250$ has five simple roots mod 5 lifting to $0,49,72,121,123\bmod125$; the signed test at $m=-1$ leaves $0$ and, for $s=1,2$ only, $121\equiv-4$. Writing $c=b+d$ at a surviving center with $e=\nu_5(d)\ge3$, the fixed-$M$ expansion $B_s(N,M;b+d)-B_s(N,M;b)=\sum_j\binom Nj d^j B_s(N-j,M;b)$ has $j=1$ term of exact valuation $2a+e$ at $m=0,n=1$, so the first failure is exactly $r=e-1$ with order $3r-1$, forcing $e\ge R+2$. Hence the all-$r$ $5^{3r}$ locus in $\mathbb{Q}_5$ is exactly $\bigcup_{b\in B_s^*}(b+5^{R+2}\mathbb{Z}_5)$.

## 2. Where the proof is exposed

The vulnerable passage is the odd-logarithm expansion through the differentiated recurrence to a convergent integral primitive: a finite check on $\theta$ can pass even if a proposed primitive has denominators. The defense is the explicit pole bound $(2j+1)(p-2)+2h(p-1)\le p-2+2(h+j)(p-1)$, the prefix count giving at most one excess denominator per modulus, and the tail estimate $k-\lfloor\log_p(p-2+2k(p-1))\rfloor\to\infty$. A referee should demand a separate verification of that argument. The linearization $d_r\equiv T_r(P\theta)\pmod{p^r}$ also cannot see the inert-prime staircase: at depth 4 the linearized term and the remainder each had order 3 after $Q_0$, yet together reached 5, exposing the $H^1(2)$ cancellation only visible inside the unlinearized crystal.

## 3. The twelve kernel-checked declarations

`CmAsdCore.lean` (pure `import Init`, Lean 4.36.0, zero warnings) certifies twelve algebraic identities: seven with empty axiom lists `[]` (`signedFilters`, `rootCheck`, `allRoots`, `failureDigit`, `radiusDigit`, `shiftFactor`, `twistTerms`) and five with `[propext]` only (`chooseShift`, `scaled`, `split`, `reduceStep`, `poisson`), the partition recorded in `FINDINGS.md` (lines 357-358). This count concerns dependencies of particular terms; it says nothing about the fraction of the mathematics formalized. Each leaves out exactly what its name suggests: convergence, universal quantifiers, the formal-series ring, and the Frobenius argument are not in Lean.

## 4. Open questions a counterexample could settle

1. For inert primes at $s=3,4$ (and trace-zero $s=6$), does $\nu_p((Q_0\Delta)_r)\ge\lfloor5r/2\rfloor-2$ hold for every $r\ge2$? Probe: $r\ge6$, $n>3$, signed $m$; save the first residue below the bound. Currently 409/409 exact checks pass.
2. For $s=3,4$, does $(Q_a^{(2)}Q_a^{(1)}\Delta)_r\in p^{3r-4}\mathbb{Z}_p$ hold for every $r\ge4$? Currently 268/268 exact checks pass, sharp at $p=m=13,n=5$.
3. At $s=6,p=7,m=-1,n=1$, does the product attain exactly $2r-2$ at every $r\ge4$?
4. For $p\ge7$, do the two depth-one filters ($m=0,-1$, $n=1$) leave precisely $B_s^*\bmod p^3$?

## 5. Revised process rule

Before promoting a stronger exponent: freeze the predicted residue, vary one previously narrow parameter, retain a failing input if one exists, and publish the completed tuple set by atomic rename after checking count and hash. For each proof step that spends a digit, record input precision, output precision, and a mutation the check can detect; if a mutation survives, state what remains untested.
