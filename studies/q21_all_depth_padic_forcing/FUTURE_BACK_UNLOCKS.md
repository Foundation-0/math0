# What the estimate settles and what remains

## 1. The two slopes

The [earlier inert recurrence](../bala-inert-harmonic-and-q21/README.md) assumes a bound on its input. Theorems 1 and 4 supply it when the step divides $p+1$ and $p\ge5$. Let $b_r=\lfloor5r/2\rfloor-2$ and $U_r=F_r/p^{b_r}$. For $r\ge4$,

$$
 U_r+U_{r-2}\equiv0\pmod {p^{\lfloor(r-3)/2\rfloor}} .
$$

This follows by subtraction of $b_r$ from $3r-4$. Each signed parity sequence therefore converges. The two terms tie at four. From five on, strict inequality fixes the leading digit. The Newton polygon of $X^2+p^5$ gives the slope $5/2$ for the homogeneous recurrence. The input estimate required a separate calculation.

## 2. Sharpness and a converse

At $p=5,s=3,m=n=1$ the orders at three and four of the first filter are 5 and 8. Thus this one row attains the staircase forever. At $p=7,s=4,m=n=1$ those same orders occur, but the raw orders at one and three are 2 and 5. Since $\Delta_{2j+3}=F_{2j+3}-p^3\Delta_{2j+1}$ and $5j+5>3j+5$ for $j\ge1$, the raw odd orders are $3j+2$ at $2j+1$ for all $j\ge0$.

At the centre, a carry in doubling $n$ increases $c$ and a factor of $p$ in $n$ increases $h$. Either one precludes equality with $3r$. The inverse-square sum at 16843 supplies another obstruction even for $n=1$. The certificate checks $-S_2(p)/p^2\equiv3323\bmod p$ and $v_p(C_p/2-1)=4$ there.

## 3. A third quadratic cannot force slope four

Take $p=5,s=3,m=0,n=1$. At $r\ge7$ the two terms of $(1+p^7L^2)G_r$ have orders $3r-4$ and $3r-3$. Thus even a fixed loss from $4r$ fails. More generally a trace-zero factor $1+p^{2k+1}L^2$ shifts the order of an exact cubic sequence by $\min(0,2k-5)$ once both inputs are present. Every $k\ge3$ leaves it unchanged. A filter designed for higher precision must also cancel this cubic component. Theorem 4 changes the number of active shifts while keeping the order of the expansion fixed.

## 4. The first carry and the power-sum denominator

At $n=1$ and steps three and four the first carry polynomial is linear in $m$. The [carry calculation](../bala-carry-harmonic-uniqueness/README.md) gives its coefficients modulo $p^2$ as 3805416 at $(3109,3)$ and 42 at $(7,4)$, both checked again here. The [unit-factor calculation](../bala-morita-depth2-odd-doubling/EXPOSITION.md) uses the recursion of Morita's gamma function to separate the next digit. Equation (6) keeps the entire continuous unit ratio. A vanishing first digit alone would give no control on the second filter.

In a Faulhaber expansion at degree $p-1$, summing the leading falling factorial divides by $p$. In Section 5 the mixed binomial terms of degree $p$ recover a digit. A second possible loss comes from the inverse on degree $(p-1)/2$. The two finite differences settle those costs here. A general formula for the losses in higher linear filters would require controlling further inverse operations and cancellations at equal valuation.

## 5. Boundaries

The raw cubic classification at base $-4$ for positive steps uniform in all $p\ge5,m,n,r$ is [steps one and two](../bala-supercongruence-classification/README.md). Applying the two quadratic filters to any cubic tower gives the loss of at most four by the coefficient calculation in Section 1. The converse fails at step three. At $p=2,3$ even $s=3,m=n=1,a=0$ gives fourth-depth order seven. At $(5,4,1,1)$ dropping the trace $-2$ changes the fourth-depth order from eight to four.

For $p\mid s$ or $s>p+1$, the finite carry test and the residue-class test remain available in their stated ranges. A short classification of all steps admitting some single quadratic pair is open here. An early test is whether the first-digit row in (11) is eventually killed by $R-aI$ on the states it visits. Step twelve at 5 fails this test for every $a$.
