# A cubic quadrature bound for minimum overlap

Reusing the 149 Fourier guards in [Devin Wright’s cover](https://github.com/d3lefts/d3lefts/tree/1233b42774a277a41909b90be3b0778de2a23f16/research/erdos-minimum-overlap/2026-12-15) gives

$$C_{1b}>0.380683413.$$

The gain comes from bounding the integral of a positive part more closely. Each guard kernel already had 12,001 or 24,001 samples. Four adjacent samples give a cubic whose Bernstein coefficients bound the integral by convexity. The interpolation error then depends on the fourth derivative and the fourth power of the cell width. We use the resulting margins to retarget secants and subdivide the boxes that still need them.

## Replay

Use Python 3.10 or later with the standard library. From this directory run

```sh
curl -fLO https://raw.githubusercontent.com/d3lefts/d3lefts/1233b42774a277a41909b90be3b0778de2a23f16/research/erdos-minimum-overlap/2026-12-15/lower.zip
python3 -I -B check.py lower.zip 0.380683413 overlay.json
python3 -I -B oracle.py lower.zip 0.380683413 overlay.json
```

The archive SHA-256 is `03793bd85456e22db47a2938a85085bf9899ffb1c9a415df9ca8eb97ad2b588b`. Four JSON members supply the rows and geometry. Both programs recompute the scalar and comparison bounds from the raw rows. They do not run the archive’s Python code or rely on its precomputed scores. The SHA-256 of the replacement tree is `0e0911bf3080310eec9e711c280a2ee52ff439f9d75c0bdb33017456c9cdbda3`.

## Reduction

Use Sections 2–4 of [Astra2026](https://isitsolved.com/journal/2612.01406/a-lower-bound-of-0-380681-for-the-erdos-minimum-overlap) with the cellwise lift of [Devin Wright, NW2026L](https://github.com/d3lefts/d3lefts/tree/346324475893b9800ecf53270be2b237eca5156f/research/erdos-minimum-overlap/2026-12-14-lower). Take measurable $0\le f\le1$ on $[-1,1]$, $\int f=1$ and $g=1-f$ there. Extend both by zero. Write $C(x)=\int f(y)g(y+x)\,dy$, $\mu=\sup C$, and $E,D_o$ for its even and odd parts. Put $d=|D_o|$ on $[0,1]$. Cancellation of the autocorrelation gives $D_o(2-x)=D_o(x)$ and $d(x)\le x/2$. Hence for $y=x,2-x$,

$$d(x)\le E(y)\le\mu-d(x),\quad d(x)\le\mu/2,\quad \int_0^1 d\le\mu-1/4.$$

The last inequality follows by integrating both upper bounds since $\int_0^2 E=1/2$.

Put $H(x)=(f(1-x)+f(x-1)-1)/2$, $m=4\int_0^1 D_o$, $U_t=2\int_0^1 H(x)\cos(t(1-x))\,dx$, $\psi_t(x)=2t\cos(t(1-x))$ and $V_t=\int_0^1 D_o\psi_t$. The Fourier and moment identities are

$$2\int_0^2 E(y)\cos(ty)\,dy+U_t^2+V_t^2=(\sin(t)/t)^2,\qquad
2\int_0^2 y^2 E(y)\,dy=2/3+m^2/2.$$

Each row forms $L$ and kernels $X,W,Z$ by the tangent, secant, conditional and subadditivity rules of Section 3, including $E(ky)\le kE(y)$ on $0\le y\le 2/k$. In the notation of that section let

$$I=\int_0^2 XE+\int_0^1(WH+ZD_o),\quad G(x)=|X(x)|+|X(2-x)|,\quad F=\tfrac12\int_0^1 |W|,$$

$$T=\tfrac12\int_0^1\big(X(x)+X(2-x)+\max(G(x),|Z(x)|)\big)\,dx.$$

Then $I\le\mu T+F$. When $Z=0$ this improves to $I\le\mu T+F-\int_0^1 Gd$.

Assume $\mu\le c_0=0.380685$. The five preliminary rows verify $\min L-F>c_0T$ on their branches, where $I\ge L$. Reflection and exchange as in Section 4 reduce the remaining domain to $|m|\le0.0045$, $|V_{3.14}|\le0.0063$, $0.384\le U_{3.14}\le0.395$. The other five coordinates have $t\in\{25,30,27.5,23,35.75\}$. Since $|2H|\le1$, Cauchy–Schwarz gives $U_t^2\le 1/2+1/(4t)<(3/4)^2$. The common preliminary row with $Z_0=0$ verifies

$$\int_0^1(G_0+4\cdot10^{-6})d\le c_0(T_0+2\cdot10^{-6})+F_0-\min L_0<\epsilon=77\cdot10^{-6}.$$

### Paying for the odd part

For each guard, use the tangent weights $w_i>0$, secant weights $p_j\ge0$ and comparison matrix $B$ in their real units (the integer entries are scaled by $10^{15}$). Append the first moment as an atom with $\phi_*=4$ and weight $-\gamma/2$ rounded upward to a grid multiple, where $\gamma\le0$ is the quadratic coefficient in `abcd`. The other atoms are $\phi_j=\psi_{\tau_j}$ at the secant frequencies. Write $Y_j=\int_0^1\phi_j D_o$, $A=\sum_i w_i V_{t_i}^2$. The row inequalities yield $I-L(0)\ge A-\sum_j p_jY_j^2$.

Set $r_j=\phi_j-\sum_i B_{ji}\psi_{t_i}$ and $S=\sum_{ji}p_j B_{ji}^2/w_i$. The programs verify $S<1$ and compute a nonnegative cellwise lift $e$ by rounding upwards so that

$$\epsilon\sum_j p_j r_j^2\le (1-S)(G+e)(G_0+4\cdot10^{-6})$$

on each open cell. The triangle inequality and Cauchy–Schwarz as in the comparison lemma of Section 4 give

$$\sqrt{\sum_j p_j Y_j^2}\le \sqrt{SA}+\sqrt{(1-S)\int_0^1(G+e)d}
\le \sqrt{A+\int_0^1(G+e)d}.$$

Consequently $L(0)-F\le \mu T+M$, where for $n=12000$ and lift $e_i$ on cell $i$ (starting at zero) the charge is

$$M=\min\left\{\frac{1}{2n}\sum_i e_i\min((i+1)/n,c_0),\quad (\max_i e_i)(c_0-1/4)\right\}.$$

Both terms bound $\int_0^1 ed$ by the estimates on $d$. The guard lift remains on the original comparison grid.

### Cubic quadrature

For a guard, $Z=0$, so $T=\int_0^2 X_+$ with $z_+=\max(z,0)$. Remove the subadditivity steps from $X$. They are constant on each open cell because the subadditivity grid divides $n$. For either smooth kernel $K$ (the remaining $X$ or $W$), interpolate at indices $j-1,j,j+1,j+2$ on cell $j$. At an outer boundary use the first or last four consecutive nodes. On the unit cell coordinate $u=nx-j$, the interpolating cubic $P$ has Bernstein controls

$$P(0),\quad P(0)+P'(0)/3,\quad P(1)-P'(1)/3,\quad P(1).$$

Restore the cell’s constant step to all four controls of $X$. The Bernstein basis functions are nonnegative, sum to one and have integrals $1/4$ on $[0,1]$. Thus the mean of $P_+$ is bounded by the average of the four positive parts. The same holds for $|P|$ and the four absolute values.

For $K$ with cosine coefficients $c_t$, let $E_K=10^{-18}\sum|c_t|$ and $B_K=\sum |c_t|t^4$. The polynomial part has degree at most two. The exact nodes differ from their stored rational values by at most $E_K$. Each control is a linear combination of four samples with absolute coefficient sum at most four (see `controls`). The interpolant error due to sampling is therefore at most $4E_K$. In units of cell width the Lagrange remainder contains $z(z-1)(z-2)(z-3)$ with $0\le z\le3$. This equals $(z^2-3z+1)^2-1$ and has absolute value at most one. The combined error is at most

$$4E_K+B_K/(24n^4).$$

The primary checker allows the larger $4E_K+B_K/(16n^4)$. The positive part and absolute value are both 1-Lipschitz. The error is multiplied by two in $T$ and by one half in $F$.

The primary checker uses the Taylor enclosures of Astra2026 Section 5 for all trigonometric samples. For $0<u=t/n\le1/20$ it checks $u^{19}/19!<10^{-32}$ and evaluates the degree 18 and degree 19 polynomials for cosine and sine. In the complex recurrence the error increases by at most $10\cdot10^{-32}$ per step, including rounding, through at most $2n$ steps. The code checks that the total is below $10^{-18}$. The preliminary branches keep the original trapezoid bounds. In the comparisons the linear interpolation error for a kernel with second derivative bounded by $B$ is at most $B/(8n^2)$ pointwise. Its integrated absolute error on a unit interval is at most $B/(12n^2)$, by integrating the linear interpolation remainder cell by cell. Each discontinuity is handled with the step value of its own cell. Only finitely many Fourier identities enter the argument, so no infinite Fourier series is truncated.

### Retargeting the secants

A chord with endpoints $l,r$ and weights $p,q,b$ contributes $p(l+r)+q-b$ to the half-amplitude of the relevant cosine in $W$. Keeping this value and $p$ fixed leaves all kernels and the odd comparison unchanged. The slack available at $U_t=u$ is

$$p(u-l)(r-u)+q(u-l)+b(r-u).$$

This formula follows directly by expansion, even when $u$ is outside the old interval. The odd term $-pV_t^2$ is already charged. For the preliminary low and high rows the remaining term $p(R^2-V_t^2)$ is nonnegative by the preliminary exclusions. Sum the displayed quadratics separately for each coordinate. Each sum is concave, so its least value on a closed interval is at an endpoint. Add these six minima to the row’s lower estimate for $L(0)-F-M$, or $\min L-F$ for a preliminary row.

The [Sam2026m partition](https://github.com/jsamar/erdos36-1b-lb-0380683/tree/23ee63e81a7b5b771f9b8d609e16d668f2b0cf98) has 55,395 direct boxes and 3,646 pieces in the other 1,305 boxes. The primary checker verifies containment, disjoint interiors and equality of volumes in each of these 1,305 boxes. The union is finite and closed, so this also covers their faces. Roots are numbered from zero in the order of [NW2026L2](https://github.com/d3lefts/d3lefts/tree/1233b42774a277a41909b90be3b0778de2a23f16/research/erdos-minimum-overlap/2026-12-15), with the direct boxes followed by the refinement pieces in file order.

We kept every root whose original row sufficed at $c=0.380683413$. We searched for another row on each of the remaining 163 roots and bisected only where necessary, rounding cuts down in integer units of $10^{-15}$. In `overlay.json` a string selects a row and `[j,x,left,right]` splits coordinate $j$ at $x$. The programs require a strict interior cut and verify both closed children. Of the 163 replacements, 144 change only the row and 19 split the root. The 3,841 splits yield 62,882 leaves with zero uncovered pieces. The final cover uses 148 of the 149 guards and the preliminary `low` row.

Each adjusted lower estimate is strictly greater than $c$ times the row’s upper estimate for $T$. The comparisons are finite and affine in $c$, and the exclusions and charges hold up to $c_0>c$. Consequently some common $c'>c$ still gives a contradiction to $\mu\le c'$ in every box. Taking the infimum gives $C_{1b}>c$.

### Independent computation

The oracle read only the harmonic coefficients and geometry from the pinned archive. It rebuilt the five preliminary exclusions, the shared budget, all 149 comparison rows and every retargeted margin.

* The orthant prefix sum of the signed corners of a half-open box gives its indicator. Subtracting the signed corners of the residual grid boxes from those of the refinement left the zero measure. This proves coverage with multiplicity one off shared faces. Taking the closure of a finite union covers those faces too.
* The Taylor polynomials through degree 23 gave the rotation by $t/n$ at scale $P=2^{106}$. Each component lost less than $2/P$ to truncation and flooring together. While the accumulated error is at most one, multiplication and flooring therefore add at most $8/P$ in complex norm. The check $16n/P<2^{-74}$ closes the induction and pays for conversion to a $2^{74}$ denominator with total error at most $2^{-73}$. Linear combinations were evaluated by packing each cosine column into base $2^{240}$, with a translation removed in the dot product. The bound on the sum of absolute coefficients guarantees every final digit lies in the required interval.
* The oracle used the identity $x(x-1)(x-2)(x-3)=(x^2-3x+1)^2-1$, whose absolute value on $[0,3]$ is at most one. Its cubic interpolation error was therefore bounded by the fourth derivative bound divided by $24n^4$, plus the sample error multiplied by four.
* With $D=10^{15}$, let $w_j,\rho_i,B_{ij}$ denote the raw integers before division by $D$. On indices with positive $\rho_i$, the oracle cleared denominators in $\operatorname{diag}(D^2/\rho_i)-B\operatorname{diag}(1/w_j)B^\top$ and tested its leading minors by fraction-free elimination. This is a redundant check of strict contraction. The quantitative residual estimate still used the squared Frobenius norm. All 844 pivots in the 149 matrices were positive.

## Sources

The preliminary formulas and the trigonometric recurrence in `check.py` adapt the [Astra2026 paper and checker](https://isitsolved.com/journal/2612.01406/a-lower-bound-of-0-380681-for-the-erdos-minimum-overlap) (retrieved 18 December 2026). The comparison uses Wright’s charged lift. The grid and 149 rational guards come from [J. P. Samar’s certificate](https://github.com/jsamar/erdos36-1b-lb-0380683/tree/23ee63e81a7b5b771f9b8d609e16d668f2b0cf98), including his 49 new rows. The [inherited notice](LICENSE) describes the contents of that archive. The cubic quadrature, replacement tree and independent replay are new here.
