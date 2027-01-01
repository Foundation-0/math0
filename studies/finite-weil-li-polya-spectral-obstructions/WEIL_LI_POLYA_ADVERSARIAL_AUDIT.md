# Independent audit of finite Weil and Jensen certificates

[Proofs and definitions](WEIL_LI_POLYA_SPECTRAL_OBSTRUCTIONS.md) · [Independent verifier](verify_weil_li_polya_independent.py)

## What was checked

The verifier is standalone. It reads no data files and imports only standard-library arithmetic and iteration tools. Its input constants specify the mathematical examples and their expected answers. It reconstructs the witnesses before comparison. The two programs share no executable code.

| Question | Independent calculation |
|---|---|
| What are the two curve numerators? | Enumerate extension-field points through degree $2g$, then expand the closed-point product. |
| What are the moments and Li sums? | Trace multiplication in a rational polynomial quotient. Cross-check by binomial expansion of the explicit roots. |
| Where does positivity first fail? | Construct the involution form in the quotient, enumerate subsets and use signed permutation sums for determinants. Check all earlier Li indices and lags. |
| How many real roots does each Jensen polynomial have? | Count by Sturm variations and repeated gcds. Separately test every Hermite and Bézout principal minor and compute the Sylvester resultant. |
| Is the coefficient radius sharp? | Evaluate all 32 vertices for the sign bounds and reduce the exit direction to a quadratic. |

These calculations certify finite instances. The arguments for arbitrary spectra, all indices and the analytic sign comparison require the proofs in the accompanying text.

## Li normalization and the Weil form

The distinction between the three variables is essential. In $P(T)=\prod(1-\alpha T)$ the zero is $T=1/\alpha$. The polynomial involution is $T\mapsto1/(qT)$. It pairs $\alpha$ with $q/\alpha$. Setting $z=\alpha^2/q$ gives $z\mapsto1/z$ and hence $\rho=1/(1-z)\mapsto1-\rho$. The squaring merges antipodes and preserves the circle test. Both multiplicities must remain.

At $z=1$ the projective convention $1/\rho=0$ gives zero contribution at every index.

Three substitutions give distinct answers on the elliptic example. Using $T$ for $\rho$ gives $\lambda_1=-3$. Using $\alpha$ gives $-3/5$. The stated finite coordinate gives $11/5$. Even with the correct coordinate, replacing $1-1/\rho$ by $1-\rho$ would give a sum of $1$ at index one on a finite reflected pair. For the positive split $r=11/10$ the correct value is $-441/12100$, reversing the sign.

Let $F(X)=X^mP(1/X)$. In $\mathbb Q[X]/F$, multiplication by $X$ has characteristic polynomial $F$. Triangularizing over a splitting field shows that the trace of multiplication by $h(X)$ sums $h(\alpha)$ with multiplicity even when there are nilpotents. The verifier reduces powers modulo $F$ and adds diagonal coefficients in the monomial basis. This evaluates

$$
 \lambda_n=m-\operatorname{Tr}((X^2/q)^n),\qquad
 W_{ij}=\operatorname{Tr}(X^i(q/X)^j).
$$

The reciprocal element exists since $F(0)\ne0$. Reciprocity gives $W_{ij}=q^{\min(i,j)}S_{|i-j|}$. As a separate test the verifier recovers $R$ by expanding $P(T)=T^g R(1/T+qT)$. Sturm counts test reality of the trace nodes. The two Hankel forms test reality and support in $[-2\sqrt q,2\sqrt q]$. A split real pair has real trace node but fails the support test.

The all-index implications survive two potential failures. Interpolation assigns values $1,-1$ at two distinct nodes exchanged by $\alpha\mapsto q/\bar\alpha$ and zero elsewhere. Their equal multiplicities yield a negative direction already at degree at most $m-1$. For Li termination the simultaneous phase argument chooses a multiple $n$ of $K$ with every cosine above $1/2$.

Choosing $K$ so that $\max_j|z_j|^K>2m$ forces the real power sum above $m$. The rational search needs no numerical angles. At $c=3/5$ the trace $2c=6/5$ precludes a root of unity by the monic integer recurrence for $w^j+w^{-j}$. Thus at $r=1$ every fixed finite prefix has strict Li and two-index margins, which persist for nearby rational $r>1$. No uniform finite prefix bound follows even at degree four.

### Point counts and ranks

The checked moduli for extensions of degrees two through four are $w^2-2$, $w^3+w+1$ and $w^4-2$ over $\mathbb F_5$. Trial division by every monic polynomial through half the degree verifies irreducibility. Counting square fibers and the unique point at infinity gives the following results.

| Curve | Point counts through $2g$ | Numerator in ascending order |
|---|---|---|
| $y^2=x^3+x+1$ | $9,27$ | $1,3,5$ |
| $y^2=x^5+x^3+x+1$ | $7,33,130,689$ | $1,1,4,5,25$ |

Solve $N_k=\sum_{e\mid k}eB_e$ for the closed-point counts. Multiplying $\prod_{e\le2g}(1-T^e)^{-B_e}$ by $(1-T)(1-5T)$ recovers these coefficients through $2g$. The proof that later coefficients vanish uses cancellation by a nonsquare unit in the residue algebra. The independent count of zeros of the branch polynomial similarly gives its factor degrees through $2g$.

Excluding their multiples determines the number of coprime monics. Their signed excess is the numerator coefficient, which recovers every displayed character census.

For $P_E,P_C,P_E^2$ all eight Li values per row agree with the binomial traces and the printed Newton values. At $N=m$ the respective ranks are $2,4,2$. Summing the rank-sized principal minors and dividing by the trace to the power rank minus one gives $385/62$, $2609375/43307231$, $22560/71$. These are lower bounds on the orthogonal complement of the kernel. Each full matrix at this size is singular.

### Negative controls and first failures

For the splits, $q=4$ and $c=\cos\theta$. Each nonreal example uses all four conjugate and reciprocal nodes. The additional pair is $\pm2i$. The independent code compares every Li value through 20 and every trace and two-index lag through 40. It also compares all principal minors through $W_m$ to locate the earliest failure. In each row the only negative minor at that first truncation is the whole determinant.

| Nodes | $r$ | $c$ | First $N$ | $\det W_N$ | First bad lag | $n^*$ |
|---|---|---|---|---|---|---|
| Real pair | $11/10$ | $1$ | 1 | $-441/3025$ | 1 | 1 |
| Quartet | $11/10$ | $3/5$ | 2 | $-351100689408/5719140625$ | 7 | 7 |
| Quartet | $101/100$ | $3/5$ | 2 | $-16881600660838848/25405371337890625$ | 17 | 17 |
| Quartet plus pair | $11/10$ | $3/5$ | 4 | $-243927884650424123794633261056/19155446635260009765625$ | 10 | 10 |
| Quartet | $6/5$ | $4/5$ | 2 | $-244346432/3515625$ | 4 | 5 |

The last row refutes equality of the two thresholds in general. In every row the smallest failing order over unbounded truncations is two. Lag $2n^*$ suffices, and a simultaneous shift by $j$ scales the determinant by $q^{2j}$. Thus there is no smallest numerical determinant over all sizes. At $r=1$ the quartet has rank two and the positive repeated endpoint has rank one with identically zero Li sums.

A deliberately nonreciprocal polynomial is rejected before testing positivity.

For the separate bidiagonal example the verifier forms every compression defect $I-A^*A$ through size five. The first failures at $a=1/2$ occur in dimension three for $t=3/4$ and dimension two for $t=1$. At $t=3/4$ the dimension-two determinant is zero and the form is PSD. The triangle inequality covers all sizes at $t=1/2$. The shear leaves power traces unchanged.

## Jensen polynomials and finite multipliers

For each polynomial $f$, start with $f,f'$ and append negative remainders to the last nonzero term. At each infinity use the sign of the leading coefficient with the degree parity for the negative end. The variation drop counts **distinct** real roots. Indeed dividing the chain by the final gcd leaves the variations unchanged at either infinity.

At a real root of multiplicity $b$, the reduced second term equals $b$ times the derivative of the reduced first term there, so the variation drops by one. Zeros of intermediate terms have neighbors of opposite signs. Repeating on the gcd counts each real root once per surviving layer.

The table gives **distinct / with multiplicity** in increasing shift order. These are the 42 nonlinear windows. All 28 linear windows also passed, with one simple real root each. A window passes exactly when the second count equals the degree.

| Sequence | Degree 2 | Degree 3 | Degree 4 |
|---|---|---|---|
| $(1,2,5/2,2,1)$ | 2/2, 2/2, 2/2 | 3/3, 3/3 | 4/4 |
| Boundary at $1/16$ | 2/2, 2/2, 2/2 | 3/3, 3/3 | 3/4 |
| $(11,25,29,25,11)$ | 2/2, 2/2, 2/2 | 3/3, 3/3 | 2/2 |
| Constant ones | 1/2, 1/2, 1/2 | 1/3, 1/3 | 1/4 |
| Normalized absolute even Bernoulli values | 0/0, 0/0, 0/0 | 1/1, 1/1 | 0/0 |
| $P_3(s)$ for $s=2,\ldots,6$ | 0/0, 0/0, 0/0 | 1/1, 1/1 | 0/0 |
| $\sum_{k\mid 6} k^{-s}$ over the same range | 0/0, 0/0, 0/0 | 1/1, 1/1 | 0/0 |

The independent Bernoulli calculation inverts $(e^x-1)/x$ formally through order ten. For each window the Hermite matrix $H$ uses quotient traces. A separate Sylvester determinant gives

$$
 (-1)^{d(d-1)/2}\operatorname{Res}(f,f')/a_d
 =\operatorname{disc}(f)=a_d^{2d-2}\det H
$$

where $a_d$ here is the actual leading coefficient of $f$. For the monic normalization $p$, direct bivariate division of $p(X)p'(Y)-p'(X)p(Y)$ by $X-Y$ gives the Bézout matrix. Its entries agree with $UHU^{\mathsf T}$, where $U_{ik}=p_{i+1+k}$ with coefficients outside the degree range set to zero. This matrix $U$ is triangular after reversing columns, with diagonal one after that reversal.

All principal minors of both forms were checked independently of the Sturm decision. On the separating sequence the six discriminants in table order are

$$
 1224,\quad864,\quad1224,\quad1670868,\quad1670868,\quad-17375440896.
$$

The quartic has $\det H=-1579585536/161051$ and zero-based principal minor on $\{1,2,3\}$ equal to $-2759982336/161051$.

Three controls catch common shortcuts.

* The boundary quartic and $(1+X)^4$ are hyperbolic with Hermite ranks three and one. A strict determinant test rejects both.
* $(1+X)^4+1$ has weakly nonnegative leading minors $4,0,0,256$ and principal minor $-16$ on $\{0,2\}$. Sturm counts no real roots. The three moment quartics likewise have positive discriminant and no real roots.
* $(X+1)^2(X^2+1)^2$ has two real roots counting multiplicity in degree six.

A zero discriminant alone cannot distinguish it from a hyperbolic collision.

The radius concerns the five **sequence entries** before the binomial factors. In the closed box of radius $1/16$ around the center, evaluating all corners gives a maximum of $-127/16$ at $-4$, a minimum of zero at $-1$, a maximum of $-127/4096$ at $-1/4$, and a minimum of $15/16$ at zero. Each evaluation is affine and the leading coefficient stays positive.

Only one corner attains the zero, where the quartic is $(1+X)^2(15+102X+15X^2)/16$. In the exit direction $(-1,1,-1,1,-1)$, dividing the quartic by $X^2$ gives $y^2+8y+13-t(y-2)^2$ for $y=X+1/X$. For $1/16<t<1$ its values at $-2$ and $2$ are $1-16t<0$ and $33$. A root strictly between them produces a nonreal pair. Thus arbitrarily small increases of the radius fail.

The finite multiplier argument also covers inputs of degree less than the window size. In a polarization step with $k$ remaining slots the diagonal polynomial $G$ has degree $l\le k$. If its derivative is nonzero at $z$ in the upper half-plane, the only forbidden next argument is $z-kG(z)/G'(z)$. The logarithmic derivative estimate puts its imaginary part at most $(1-k/l)\Im z\le0$. A constant diagonal is unchanged.

The multiplier assertion therefore holds for the specified finite window. No infinite extension is needed.

## Euler identities and the analytic boundary

The product over primes $2,3$ has infinitely many Dirichlet terms, whereas restricting both exponents to zero or one yields a four-term polynomial $D$. For $s=2,\dots,6$ the independent checks include the inverse identity, the divisor expansion and $D(s)P_3(2s)=P_3(s)$. The values $P_3(2)=3/2$ and $P_3(-1)=1/2$ refute bare reflection. A separate obstruction applies to the completion.

At zero $G(0)=-1$ and each prime contributes one pole. At one the product is regular and positive while $G$ has a simple zero.

The lower bound in the receipt follows from $\pi>3$ and $e^3>4$. The tail integral at the center is positive and strictly below $\frac13\sum_{n\ge1}4^{-n}=1/9$, giving $\xi(1/2)>1/2-1/36=17/36$. The stronger sign claims were reviewed analytically.

* For a fixed finite prime set the other possible singularities are farther from $1/2$ than zero is. Subtracting the pole at zero leaves a Taylor remainder bounded coefficientwise by $M R^{-k}$ for some $R>1/2$. Each pole term $b_j s^{-j}$ contributes $2^j(-2)^k b_j\binom{k+j-1}{j-1}$. The highest-order coefficient $b_h$ is negative.

For each fixed cutoff the even coefficients are eventually negative and the odd ones eventually positive. The proof provides no uniform threshold in the cutoff.
* For the global function, the Gaussian transformation yields the Mellin boundary term $1/(s(s-1))$. The even theta combination gives $F'(0)=-1/4$, so the term $-2F'(0)$ restores the constant $1/2$ in the two integrations by parts.

Since $y\ge\pi>3/2$, every summand with factor $4y^2-6y$ is positive. Double exponential decay justifies integration against each even power. The independent Fourier check on Bernoulli normalization uses the two frequencies $\pm m$, giving the factor $2$ in $2\zeta(2l)/(2\pi)^{2l}$.
* For an alternative midpoint check, the paired eta series has terms $(2k-1)^{-s}-(2k)^{-s}=s\int_{2k-1}^{2k}x^{-s-1}dx$.

This gives local uniform absolute convergence of the paired series for $\Re s>0$. Its identity with $(1-2^{1-s})\zeta(s)$ extends from $\Re s>1$. At $1/2$ each pair is positive and the factor $1-\sqrt2$ negative. Thus $\zeta(1/2)<0$, and $G(1/2)<0$ gives $\xi(1/2)>0$. The finite product is positive there, so its completion has opposite sign.

The program checks the rational completion prefactor and sample squared comparisons only.

**NO_FORCED_LINK.** Finite algebra certifies the specified spectra and windows. The prime products converge to zeta on right half-planes $\Re s\ge1+\epsilon$ by the stated tail bound. Even the sign at the center prevents passage to the completed global function there. None of these results decides the Riemann hypothesis or establishes logical independence.

## T1-T4 review

All five sections of the [sieve](RECURSIVE_WHY_PEEL_WEIL_LI_POLYA.md) pass the four checks. The stopping rules are substantive in each case.

| T1 prototype | T2 representation checked | T3 stronger inference refuted | T4 limit |
|---|---|---|---|
| Elliptic trace $-3$ | Reflection through $z$ and $\rho$ | Raw zero and reciprocal substitutions | The stated finite coordinate |
| Quartet at $11/10$ | Involution and weighted Hankel forms | Lag 4 versus index 5, or masking to 10 | Full spectrum and specified ordering |
| Bidiagonal $t=3/4$ | Compression defects | Zero pivot followed by a negative determinant | One-step norm amplification |
| Two passing cubics | Sturm, Hermite, Bézout and polarization | Quartic failure and weak leading minors | Specified windows and closed radius |
| Two-prime product | Completion, Laurent expansion and theta integral | Opposite center signs | Right half-plane convergence only as proved above |

## Reproducibility and falsification

Both scripts ran in isolation under `-I -B`, `-I -O -B` and `-I -B -W error`. Every exit status was zero. Within each row the three stdout streams agreed byte for byte. All six runs gave **0 B stderr** and **PYCACHE=0**. The programs print different evidence. The common Li values, off-circle witnesses and compression determinants agreed exactly.

| Script | Stdout bytes | SHA-256 of stdout |
|---|---|---|
| `verify_weil_li_polya.py` | 2468 | `a6998649d415775700249ca33c7a8f63c4e05cffbc08537ff4f8fca81e867edc` |
| `verify_weil_li_polya_independent.py` | 2680 | `d41b5077e2cea39c1fb411da51c0860aac3633cf4d91d606cca3eeca01b0bad5` |

Syntax inspection found no bare assertions or floating-point literals. A separate instrumented run checked the result type of every executed true division and exponentiation. All 9,118 primary and 33,006 independent results were integers or fractions. The instrumentation preserved stdout.

Sixteen single changes were tried in memory under optimization. Each raised an arithmetic check failure. In the primary verifier the changes altered the Li index, denominator, Toeplitz lag, strictness of the PSD test, use of the determinant alone, restriction to quadratics, and Euler reflection.

In the independent verifier they reversed the Bézout kernel sign, substituted the raw coordinate, flipped the Sturm remainder sign, discarded gcd layers, advanced the expected first failure, removed the extra pair, equated lag and Li index, enlarged the box, and shifted the Dirichlet exponents. The distributed files contain none of the changes.

The release manifest covers the six deliverables, including this audit. Its verification command is `sha256sum -c SHA256SUMS.txt`.
