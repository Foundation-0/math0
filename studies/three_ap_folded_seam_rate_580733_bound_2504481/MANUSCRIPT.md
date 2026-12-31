# A folded-seam bound for three-term progression-free sets

Let $r_3(N)$ be the largest size of a subset of $\{1,\ldots,N\}$ with no nonconstant three-term arithmetic progression (AP). Define $C$ as the least coefficient for which $r_3(N)\ge N\,2^{-(C+o(1))\sqrt{\log_2 N}}$. The scope is this three-term lower bound. Four-term progressions and Erdős problem 142 remain outside the claim.

**Theorem.** A folded-seam construction with exact rate $\lambda=580733/1000000$ gives
$$
C\le\sqrt{8\log_2(1000000/580733)}<2.50448090870<2.504481.
$$

The argument continues the construction of Behrend, the refinements of Elkin and Green and Wolf, and the changes to the leading coefficient of Hunter and of Elsholtz, Hunter, Proske and Sauermann. Donahue's folded seam supplies the immediate comparison.

[Behrend](https://doi.org/10.1073/pnas.32.12.331), [Elkin](https://arxiv.org/abs/0801.4310), [Green and Wolf](https://arxiv.org/abs/0810.0732), [Hunter](https://arxiv.org/abs/2401.16106)

[Elsholtz, Hunter, Proske and Sauermann](https://arxiv.org/abs/2406.12290), [Donahue](https://github.com/0thernes/erdos142-folded-seam-25049/blob/v1.0.1/STATEMENT.md)

| Construction | Exact rate | Certified upper bound for $C$ | Ordinary intervals |
|---|---:|---:|---:|
| Prior folded seam | $3629/6250=0.580640$ | $2.5049$ | $3,525$ |
| This construction | $580733/1000000=0.580733$ | $2.504481$ | $1,168$ |

The exact rate gain is $93/10^6$. The displayed bound on $C$ decreases by $0.000419$, and the interval count is smaller by a factor of $3525/1168\approx3.02$. The carry and transfer arguments are given as mathematical proofs, with exact arithmetic certificates for the volume and exponent inequalities.

## 1. The folded construction

All terminating decimals in what follows denote exact rationals. Write $c=2/3$. The function $C(p)$ denotes a phase cap, while the unadorned $C$ denotes the asymptotic coefficient.

### Parameters

The parameters change the slopes, seam widths, continuation intervals and clipping functions of the earlier folded seam.

| Parameter | Original | New |
|---|---:|---:|
| $b$ | $19/16$ | $61/50$ |
| $g$ | $-1/6$ | $-163/1000$ |
| $j$ | .095 | .120 |
| $H$ | .195 | .234 |
| $d_1$ | .014 | .014 |
| $d_2$ | .004 | .006 |
| $a$ | -.293 | -.300 |
| $a'$ | -.257 | -.250 |
| $k$ | 2 | $19/10$ |
| Activation $p_*$ | $1016/2375$ | $128/305$ |
| Sheet cutoff $P_*$ | $253/360$ | $347/500$ |
| Certified rate | .580640 | **.580733** |

The sheet cutoff lies strictly below the upper angular boundary throughout the seam.

Define

$$
\begin{aligned}
A&=-g/6,& B&=1/2-b/6,\\
L_0&=1-2(B-A),& c_0&=3/2-2B,\\
x_0&=2/3-2(A+j)-L_0,\\
\kappa&=2/3-x_0-c_0,\\
\beta_1&=(1/2-\kappa)/2,&
\beta_{i+1}&=\kappa\beta_i.
\end{aligned}
$$

The resulting constants are

$$
A=\frac{163}{6000},\quad
B=\frac{89}{300},\quad
L_0=\frac{461}{1000},\quad
c_0=\frac{68}{75},
$$

$$
x_0=-\frac{133}{1500},\qquad
\kappa=-\frac{227}{1500},\qquad
\beta_1=\frac{977}{3000}.
$$

We work on $\mathbb T=\mathbb R/\mathbb Z$, with normalised Haar measure.

All displayed phase intervals use their indicated real representatives. Branch boundaries may be discarded, since they have measure zero.

### Ordinary rows

The state belongs to

$$
I=[-11/20,1].
$$

Define

$$
m(p)=\max\left\{\frac{gp}{2},
             \min\left(\frac{bp}{2}-\frac14,0\right)\right\},
$$

$$
C(p)=\min\left\{\frac12+\frac{bp}{2},\frac34\right\}.
$$

An ordinary row accepts a phase

$$
q\in(m(p),C(p)).
$$

It records $q$. Its two branches have state updates

$$
Z_L(q)=2q-\frac13,\qquad
Z_H(q)=\frac83-4q.
$$

The branch is $L$ below $m(p)+1/2$ and $H$ above it. At each row we discard the switch point along with the other branch boundaries.

After consuming this coordinate, transform every unread coordinate $W_i$ by

$$
W_i\longmapsto
\sigma W_i+\frac12\mathbf1_H+\beta_i Z(q)
\pmod1,
\tag{1}
$$

where $\sigma_L=1$ and $\sigma_H=-2$.

A forced ordinary row may have a prescribed common floor and a prescribed cap. Its threshold is the prescribed floor plus $1/2$.

### Timing and enlarged rows

Start a block with state $p=1$.

- With one coordinate remaining, accept precisely $q\in(.08,.12)$.
- With two or three coordinates remaining, use ordinary rows.
- With at least four remaining, enlarge precisely when $p\ge p_*$, where

$$
p_*=\max\left\{\frac{1/2+2d_2}{b},-\frac{2d_1}{g}\right\}
=\frac{128}{305}.
$$

The enlarged row accepts

$$
q\in(-.014,.756).
$$

Its four pieces are as follows.

| Interval | Action |
|---|---|
| $(-.014,.486)$ | Direct $L$ |
| $(.486,.526)$ | Folded seam |
| $(.526,.736)$ | Ordinary $H$ |
| $(.736,.756)$ | Restricted $H$ |

The direct and ordinary high pieces use (1).

For restricted $H$, write $q=.75+h'$. Apply the high update, then require a forced direct low row

$$
t\in(j-2gh',H-2bh').
$$

Apply (1) at that second row and resume normal selection.

### The folded seam

Write $q=.5+r$, where

$$
-.014<r<.026.
$$

Define

$$
L=L_0-2(b-g)r,\qquad
U=\frac{1+L}{2},\qquad
c_r=c_0-2br.
$$

The new sheet cutoff is

$$
P_*=2L_0-2(H-j)=\frac{347}{500}.
$$

Let $w$ be the next unread phase and let $W_i$ denote those after $w$.

The two virtual updates are

$$
\theta=w+\beta_1(2/3+2r),
$$

$$
\phi=-2w+\frac12+\beta_1(2/3-4r).
$$

In particular,

$$
\phi\equiv\frac12-2\theta+2\beta_1\pmod1.
$$

Record

$$
u=(c_r-\phi)\bmod1,\qquad 0<u<U.
$$

There are two preimages, distinguished by $e\in\{0,1\}$, satisfying

$$
\theta\equiv B-2A-j+br+\frac u2+\frac e2\pmod1.
$$

Keep sheet zero throughout and sheet one only for $u<P_*$.

Define the two raw continuation states

$$
X=x_0+u+2br,\qquad
Y_v=2(c_r-u)-\frac13.
$$

### Low fold $u<L$

Set

$$
X_0=\min(a+ku,X),\qquad X_1=a'+ku.
$$

Use the common floor

$$
M=\max\{m(X_0),m(X_1)\}.
$$

On sheet $e$, force an ordinary third row with floor $M$ and cap $C(X_e)$. Its input tail is

$$
W_i+\beta_{i+1}(2/3+2r)+\beta_iX.
\tag{2}
$$

### High fold $L<u<U$

Set

$$
Y=\min\{-a-a'-k(2u-1),Y_v\}.
$$

Force an ordinary third row with floor $m(Y)$ and cap $C(Y)$, using the tail

$$
-2W_i+\frac12+\beta_{i+1}(2/3-4r)+\beta_iY_v.
\tag{3}
$$

The third row uses its actual branch in (1), resets the state, and resumes normal selection.

Raw states determine the affine changes of later coordinates. Clipped states determine the floor and cap of the forced row.

## 2. Carry exclusion

### Lemma 1 - range and admissibility

All ordinary and forced states remain in $I$. Ordinary row widths exceed $1/10$.

Indeed, on $I$,

$$
-.03<m(p)\le .044825,\qquad C(p)\ge .1645.
$$

The extrema follow by checking the linear pieces of $m,C$. The resulting ranges of $Z_L,Z_H$ lie in $I$.

The enlarged row satisfies

$$
-d_1\ge gp/2,\qquad
.75+d_2\le .5+bp/2
$$

whenever $p\ge p_*$.

On the fold,

$$
.389084\le L\le .499724,
$$

$$
.694542\le U\le .749862.
$$

Consequently,

$$
0<L<1/2<P_*<U<3/4.
$$

The clipped low states lie in $[-.30,.700)$, and the high states lie in $(-.400,.575)$.

For restricted rows,

$$
A-2gh'<j-2gh'<H-2bh'<B-2bh'<1/2.
$$

Thus they are legitimate direct low rows with the effective state $-1/3-4h'$.

For an ordinary row the uniform width lower bound is $.1645-.044825=.119675>1/10$. For low updates the phase is between the least floor and the greatest floor plus $1/2$. For high updates it is between the least floor plus $1/2$ and $3/4$. Applying the two affine maps gives states in $I$.

For an enlarged direct or high update the displayed phase endpoints give the same containment. In the low fold, the common floor lies between the least and greatest ordinary floors, and the cap is at least the least ordinary cap. The same state bounds therefore apply, even when the cap belongs to a different sheet. A restricted row's next state comes from its direct low update within the ordinary phase bounds.

The terminal interval lies inside every ordinary phase interval and has no continuation state. Both verifiers compute the width and the state bounds at the affine endpoints. They also check the three initial volume bounds in Section 4.

### Lemma 2 - signed obstruction

Suppose three accepted continuations of equal remaining length begin at row starts, with effective states $p_1,p_2,p_3$ satisfying

$$
p_1+p_2+p_3\le0.
$$

Suppose also that their corresponding unread inputs have ordinary sum $1/2$ modulo one in every coordinate.

This is impossible.

**Proof.** Let the current floors and caps be $M_i,C_i$. All permitted rows have

$$
M_i\ge gp_i/2,\qquad C_i\le1/2+bp_i/2.
$$

As $g<0<b$,

$$
\sum M_i\ge0,\qquad \sum C_i\le3/2.
$$

The real sum of accepted phases therefore lies strictly between $0$ and $3/2$. Its congruence forces it to equal $1/2$.

Each phase is below its own floor plus $1/2$, because the other two exceed their floors.

Hence all three use direct low branches. Their new states have sum

$$
2\sum q_i-1=0.
$$

Equation (1) preserves the unread sum $1/2$ modulo one.

Iterating reaches the terminal row, where three phases in $(.08,.12)$ have sum in $(.24,.36)$, a contradiction. $\square$

### Lemma 3 - ordinary negative carries are impossible

Denote the endpoint, midpoint, endpoint by subscripts $1,2,3$.

Suppose the current input tails form a torus AP and the three rows have the same floor $M$, with caps at most $M+3/4$.

If

$$
q_1+q_3-2q_2=-1,
$$

then in coordinates measured from $M$, the endpoints sum to less than $1/2$, and the midpoint exceeds $1/2$.

The branch pattern must be $L,H,L$.

But

$$
Z_L(q_1)+Z_H(q_2)+Z_L(q_3)
=2(q_1+q_3-2q_2)+2=0.
$$

Equation (1) changes the unread AP into a triple whose ordinary sum is $1/2$ modulo one.

Lemma 2 gives a contradiction.

This applies equally to a forced third row with unequal caps, since the low-fold floor is common and

$$
C(X_e)\le m(X_e)+3/4\le M+3/4.
$$

### Lemma 4 - enlarged-row negative carries are impossible

A negative carry requires

$$
q_1+q_3=2q_2-1.
$$

The enlarged intervals give the following exhaustive classification.

- A direct midpoint is impossible, since the endpoint sum exceeds $-.028$.
- A seam midpoint forces two direct endpoints, since the endpoint sum is less than .052.
- An ordinary high midpoint forces two direct endpoints, since the endpoint sum is less than .472.
- A restricted midpoint permits two direct endpoints or one seam and one direct endpoint, since the endpoint sum is less than .512.

The two-direct cases with ordinary or restricted high midpoint follow from Lemma 3's state calculation and Lemma 2. The restricted continuation satisfies the necessary bounds.

Two mixed cases remain.

### Case A - seam midpoint

Let the direct endpoints be $s_1,s_3$. The negative carry gives

$$
s_1+s_3=2r,\qquad -.014<s_i<.066<1/6.
$$

Their next states are negative, so their next rows are ordinary and entirely low. Let their next phases be

$$
t_i\in(A+gs_i,B+bs_i).
$$

Applying virtual $H$ to the seam midpoint gives

$$
t_1+t_3+\phi\equiv1/2\pmod1.
$$

Thus

$$
u\equiv c_r-1/2+t_1+t_3\pmod1.
$$

Substituting the two endpoint phase bounds and $s_1+s_3=2r$ gives the lower endpoint $c_r-1/2+2A+2gr=L$ and the upper endpoint $c_r-1/2+2B+2br=1$. Thus

$$
L<c_r-1/2+t_1+t_3<1.
$$

Therefore $u>L$, and the actual fold is high.

Moreover,

$$
t_1+t_3+c_r-u=1/2,
$$

so

$$
Z_L(t_1)+Z_L(t_3)+Y_v=0.
$$

The clipped state satisfies $Y\le Y_v$. The virtual parent raw states also sum to zero. Substituting into (1) and (3) produces ordinary sum $1/2$ in every remaining coordinate.

Lemma 2 excludes the continuation.

### Case B - seam endpoint

Let the other endpoint be $s$ and the midpoint be $.75+h'$.

Then

$$
s+r=2h'.
$$

The relation and the enlarged bounds give $s<.026<1/6$, so the direct endpoint has an ordinary low continuation. The next phases satisfy

$$
t_s\in(A+gs,B+bs),
\quad
t_h\in(j-2gh',H-2bh').
$$

The virtual low seam phase satisfies

$$
\theta_e\equiv D_0=1/2-t_s-t_h\pmod1,
$$

where

$$
1/2-B-H+br<D_0<1/2-A-j+gr.
$$

Put

$$
\theta_0=B-2A-j+br+u/2.
$$

The parameter ranges give $0<\theta_0<.6$ and $-.1<D_0<.4$.

The only possible lifts are therefore

$$
D_0=\theta_0
\quad\text{or}\quad
D_0=\theta_0-1/2.
$$

The upper bound on $D_0$ applied to the first lift gives $u/2<L_0/2-(b-g)r=L/2$. The lower bound applied to the second gives $u/2>L_0+j-H=P_*/2$. Thus the first lift is low, and the second would exceed the sheet-one cutoff.

Consequently the seam endpoint is low, on sheet zero, and

$$
X=Z_L(\theta_0).
$$

The three virtual parent states sum to zero by the same negative-carry identity as in Lemma 3. The second raw states also sum to zero because $t_s+t_h+\theta_0=1/2$. Since $X_0\le X$, equations (1) and (2) imply the signed obstruction of Lemma 2.

This completes the enlarged-row argument. $\square$

### Lemma 5 - negative angular carries are impossible

Suppose all earlier recorded phases agree. In particular, $r$ is common.

If

$$
u_1+u_3-2u_2=-1,
$$

then

$$
u_1+u_3<2U-1=L,\qquad u_2>1/2.
$$

The endpoint folds are low and the middle fold is high.

Using the congruence for $\theta_e$ and the AP relation, reduction modulo two gives

$$
e_1+e_3=1.
$$

Therefore the sum of effective states is at most

$$
a+a'+k(u_1+u_3)-a-a'-k(2u_2-1)=0.
$$

The raw states instead have sum

$$
2x_0+2c_0-\frac43=-2\kappa.
$$

The two low parent states and high parent state have sum $2$. Consequently the entire shear contribution in every remaining coordinate cancels:

$$
2\beta_{i+1}-2\kappa\beta_i=0.
$$

The remaining input sum is $1/2$ modulo one. Lemma 2 excludes the triple. $\square$

At the terminal row all recorded phases lie in $(.08,.12)$, so their defect lies in $(-.08,.08)$. Its only possible integer value is zero. This completes the carry classification for a triple at its first differing recorded phase.

## 3. A height with positive progression defect

This step is necessary because agreement of folded outputs does not imply agreement of physical inputs.

Fix a finite block length $s$. Partition its accepted region into finitely many affine pieces according to branch choices, integer wraps, and clipping choices.

Trim each piece to a compact subset, with arbitrarily small total loss of measure.

Write $K$ for the resulting accepted subset of $\mathbb T^s$, and

$$
q(x)=(q_1(x),\ldots,q_s(x))
$$

for the recorded phases.

On each piece,

$$
q(x)=Ax+t,
$$

where $A$ is triangular and its diagonal entries are signed powers of two.

### Synchronisation

For a torus AP with all earlier outputs equal, the current input tails remain in AP modulo one.

This follows inductively from the construction.

- Equal ordinary outputs have the same branch and state update.
- Equal enlarged outputs select the same interval.
- Equal seam outputs determine the same $r$.
- Equal angular outputs may have different sheets, but (2) and (3) use sheet-independent raw translations.
- The next forced row has a common threshold even when the caps differ.
- Equal forced-row outputs reset to the same ordinary state.

Thus, whenever the preceding outputs agree, the current affine linear row is identical across the triple.

Choose

$$
\psi(q)=(q+1/8)^2.
$$

For a recorded phase defect

$$
e=q_1+q_3-2q_2,
$$

one has

$$
\Delta\psi
=\frac{(q_1-q_3)^2}{2}
+2e(q_2+1/8)+\frac{e^2}{2}.
$$

At a synchronised prefix, $e$ is an integer in $\{-1,0,1\}$. The preceding lemmas exclude $-1$. Since $q_2+1/8>0$, the defect is nonnegative and vanishes precisely at equality of the three phases.

### Compactness argument

Fix three affine pieces and the physical integer wrap vector $v=x+z-2y$. The corresponding AP locus $S$ is compact.

Let $E_i\subseteq S$ be the subset on which the first $i$ recorded phases agree across the triple.

If $E_{i-1}\ne\varnothing$, synchronisation at one point of this set proves that the three affine linear rows at coordinate $i$ agree.

Hence the real defect at that coordinate is constant over the entire stratum $S$. It is the same nonnegative integer obtained at the synchronised point.

If $E_i$ is the first empty equality set, the sum of the first $i$ defects of $\psi$ has a strictly positive minimum on $S$.

There are only finitely many strata. The remaining defects are bounded. We can therefore choose one sufficiently small $\varepsilon>0$ such that

$$
F(x)=\sum_{i=1}^s\varepsilon^{i-1}\psi(q_i(x))
$$

has strictly positive defect on every stratum whose final equality set is empty.

On the remaining strata, every real phase defect vanishes identically, so

$$
\Delta F\ge
\frac{\varepsilon^{s-1}}2
\sum_{i=1}^s(q_i(x)-q_i(z))^2.
\tag{4}
$$

This proves the required uniform height property for each fixed block.

## 4. Exact volume certificate

For a function $P:I\to[0,1]$, define

$$
\begin{aligned}
\mathcal D(M,C;P)
={}&\int_M^{\min(C,M+1/2)}P(Z_L(t))\,dt\\
&+\int_{M+1/2}^{C}P(Z_H(t))\,dt,
\end{aligned}
$$

where an empty interval contributes zero.

The ordinary operator is

$$
(\mathcal TP)(p)=\mathcal D(m(p),C(p);P).
$$

Let

$$
\lambda=\frac{580733}{10^6}.
$$

The enlarged return operator is

$$
\begin{aligned}
\mathcal M_\lambda P={}&
\int_{-.014}^{.486}P(Z_L(q))\,dq\\
&+\int_{.526}^{.736}P(Z_H(q))\,dq\\
&+\frac1\lambda\int_{-.014}^{.006}
\int_{j-2gh'}^{H-2bh'}P(Z_L(t))\,dt\,dh'\\
&+\frac1{2\lambda^2}\int_{-.014}^{.026}
\left[
\int_0^L\sum_{e=0}^1\mathcal D(M,C(X_e);P)\,du\right.\\
&\hspace{37mm}\left.
+\int_L^U(1+\mathbf1_{u<P_*})(\mathcal TP)(Y)\,du
\right]dr.
\end{aligned}
\tag{5}
$$

Every consumption of one additional coordinate introduces one factor of $\lambda^{-1}$. Each angular sheet has Jacobian $1/2$.

The signed multiplications and translations push normalised Haar measure forward to itself. Conditional on the consumed phases, the unread tail therefore has the same uniform measure. This gives the recursion (5), including when a sheet is fixed.

### The rational spline

The certificate gives a positive, nondecreasing piecewise-linear function $P$ with 1,168 ordinary intervals.

Its knots are

$$
\left\{\frac i{1200}:-.55\le\frac i{1200}\le p_*\right\}
$$

augmented with

$$
p_*,\quad
J=\frac1{2(b-g)},\quad D=\frac1{2b},
\quad\frac{p_*-2/3}{b},
\quad\frac{2/3-p_*}{2b}.
$$

It uses ordinates with denominator $10^{13}$.

At the activation point, the spline jumps from its left limit to $1$, remaining $1$ thereafter.

A rounded integer iteration supplies the ordinates. Both checkers read the resulting witness and verify its inequalities by exact rational arithmetic.

### Ordinary inequality

Put

$$
\Phi(t)=\int_{-.55}^tP(v)\,dv.
$$

Define

$$
R(t)=
\begin{cases}
\Phi(2/3+bt)/2,&t<0,\\
[3\Phi(2/3)-\Phi(2/3-2bt)]/4,&0\le t\le D,\\
[3\Phi(2/3)-\Phi(-1/3)]/4,&t>D,
\end{cases}
$$

and

$$
W(t)=\Phi(2m(t)-1/3)/2.
$$

Then

$$
\mathcal TP=R-W.
$$

**Lemma 6 (switch-point invariance).** On a low angular sheet with state $X_e$ and common floor $M$, the exact row integral is $R(X_e)-\Phi(2M-1/3)/2$.

If $X_e<0$, then $M\ge m(X_e)>0$ and $C(X_e)<1/2<M+1/2$. Both switches are above the cap, so the row uses only $Z_L$.

If $X_e\ge0$, we have $X_0\ge-.30$ and $X_1\ge-.25$. On that range $m$ has minimum at $J$ and maximum $m(a)=.02445$, so $-.0295\le M\le.02445$.

On the closed strip between $1/2$ and $1/2+M$, the low argument is at least $2/3-.059>.607>p_*$ and the high argument at least $2/3-4(.02445)>.5688>p_*$. Both integrands are therefore $1$ over the portion of the strip inside the row. Moving the switch leaves the integral unchanged, including when the cap cuts the strip.

For an ordinary row the same argument uses $m(t)\le.044825$ and $2/3-4(.044825)>p_*$. Changing variables in the two integrals with switch $1/2$ gives $R(t)-W(t)$, with the common-floor term in Lemma 6 when the floor comes from both sheets.

Both verifiers check $2/3-4m(a)>p_*$ exactly. The primary check uses the floor bounds on the affine seam cells and evaluates the signed integral change at their vertices. The polygon check splits at the cap and the actual switch and tests equality of the actual and shifted integrals on each resulting row region.

As $P$ is nondecreasing, $\Phi$ is convex, including across the upward jump at $p_*$.

On negative intervals, $R$ and $W$ are convex. Bound $R$ from below by its midpoint tangent and $W$ from above by its chord.

Within each nonnegative interval cut at $J,D$, $R$ is concave and $W$ is convex. Endpoint verification suffices.

Subtracting the affine function $\lambda P$ preserves these bounds on each interval.

The smallest of the 2,336 endpoint margins is greater than $179388/10^{12}$, giving

$$
\boxed{\mathcal TP(p)-\lambda P(p)>10^{-7}
\qquad(-.55\le p<p_*).}
$$

### Folded integral

The low-fold switch points are

$$
d(r)=\frac{x_0+2br-a}{k-1},
$$

$$
T(r)=\frac{1/2+g(x_0+2br)-ba'}{bk-g}.
$$

The high switch point is

$$
w(r)=\frac{k-a-a'-(2c_r-1/3)}{2k-2}.
$$

Exact endpoint comparisons give throughout the seam

$$
0<d<T<L<1/2<w<P_*<U<3/4.
$$

At the first switch, $X_0$ changes from $a+ku$ to $X$.

At the second switch, the common floor changes from $m(X_0)$ to $m(X_1)$. Indeed,

$$
gX(r,T)=bX_1(T)-1/2,
\qquad X(r,T)<J<X_1(T)<D.
$$

On the high sheet, the clipped state changes from $Y_v$ to $k-a-a'-2ku$ at $w$.

These affine switches reduce the integral to successive one-dimensional primitives. The two integrations below use different subdivisions of the same domain.

The four contributions to (5), multiplied by $10^{12}$ and rounded downward, are

| Contribution | Integer lower bound after scaling |
|---|---:|
| Direct low | 376599337096 |
| Ordinary high | 162621814743 |
| Restricted | 3010488597 |
| Folded | 38502537571 |

Their sum establishes

$$
\boxed{\mathcal M_\lambda P-\lambda>10^{-6}.}
$$

The primary checker integrates in $u$ first. On the low fold it uses $\sum_e R(X_e)-2W(X_0)$ up to $T$ and $\sum_e R(X_e)-2W(X_1)$ thereafter. The high fold uses $2(R-W)(Y)$ up to the cutoff and $(R-W)(Y)$ thereafter. Each term reduces to an affine evaluation of the first or second primitive of $R$ or $W$.

The independent checker clips the actual rational domain in $(r,u)$ whenever an affine choice changes. These choices include the clipping state, common floor and cap. For each resulting row it integrates up to the actual switch and tests equality with the shifted-switch integral. Above the cutoff the high fold contributes with one sheet.

For an affine argument on a triangle of area $A_\triangle$, let $a_0\le a_1\le a_2$ be its values at the vertices. Its pushforward area density on $[a_0,a_1]$ is
$$
\frac{2A_\triangle(t-a_0)}{(a_1-a_0)(a_2-a_0)},
$$
and on $[a_1,a_2]$ it is $2A_\triangle(a_2-t)/((a_2-a_1)(a_2-a_0))$. This follows by taking parallel slices of the triangle.

A zero-length interval contributes nothing, and a constant argument contributes its value times area.

The checker integrates this linear density against the local quadratic $\Phi$ on each spline piece by using cumulative moments of $\Phi$ and $t\Phi$. It uses the corresponding moments of $P$ on the restricted polygon. The oracle checks 28 folded row polygons after splitting by sheet and state sign.

The four contributions, the separate low and high angular integrals, and the total enlarged surplus agree as exact fractions.

### Volume induction

Let $V_n(p)$ be the untrimmed acceptance volume with $n$ coordinates remaining.

For $n=1,2,3$ the terminal interval has length $.04$. The preceding rows are ordinary, so $V_n(p)\ge .04(.119675)^{n-1}$. The three base checks compare these exact rationals with $\lambda^n/5000$. Since $P\le1$, this gives

$$
V_n(p)\ge\frac1{5000}\lambda^nP(p).
$$

Assume the inequality for all smaller depths.

For a normal row, substituting the inductive lower bound into its exact volume recursion gives

$$
V_n(p)\ge\frac1{5000}\lambda^{n-1}(\mathcal TP)(p)
\ge\frac1{5000}\lambda^nP(p).
$$

For an enlarged row, the corresponding expression is

$$
V_n(p)\ge\frac1{5000}\lambda^{n-1}\mathcal M_\lambda P
\ge\frac1{5000}\lambda^n.
$$

Since $P=1$ on the enlarged regime, induction closes.

In particular,

$$
\boxed{V_s(1)\ge\lambda^s/5000.}
$$

The compact trimming used in Section 3 can retain at least half of this volume. Hence

$$
\mu=|K|\ge\lambda^s/10000.
\tag{6}
$$

## 5. Transfer to the integers

Fix a block length $s$ and use $m$ copies of $K$, with total dimension $d=sm$.

Choose an odd integer $Q$ satisfying $Q^d\ge N$.

For $0\le n<N$, define the physical input coordinates by

$$
x_i(n)=b_i+\frac{n}{Q^i}\pmod1,
\qquad 1\le i\le d.
$$

Averaging independently over the shifts $b_i$ yields a choice accepting at least

$$
N\mu^m
$$

integers.

Every integer AP maps to a physical torus AP.

### Separation across block boundaries

For distinct endpoints $n,n'$, let $i$ be the first index for which

$$
Q^i\nmid n-n'.
$$

Such an index exists because $0<|n-n'|<Q^d$.

All previous physical endpoint inputs agree. Deterministic processing therefore makes all their earlier choices identical.

At coordinate $i$, their recorded values differ modulo one by

$$
\pm2^a\frac{n-n'}{Q^i}
$$

for some nonnegative integer $a$.

Since $Q$ is odd, this has torus distance at least $1/Q$.

Equation (4) and the uniform positive defect on the other compact strata imply that some fixed $\gamma>0$ gives

$$
\Delta\sum_{\text{blocks}}F\ge\frac{\gamma}{Q^2}
$$

for every nonconstant accepted AP.

This handles carries across arbitrary block boundaries without requiring an independent digitwise AP assumption.

If a block height is bounded by $R$, partition the total height range into intervals of width

$$
\frac{\gamma}{3Q^2}.
$$

Three numbers in one interval have height defect strictly below $\gamma/Q^2$. Consequently each bin is AP-free.

The largest bin has size at least

$$
r_3(N)\ge
\frac{N\mu^m}{1+3RmQ^2/\gamma}.
\tag{7}
$$

### Optimisation

Let $n_0=\log_2N$ and

$$
\alpha_s=\frac1s\log_2(1/\mu).
$$

Taking $Q$ to be the least suitable odd integer, (7) yields

$$
\log_2\frac{N}{r_3(N)}
\le
\alpha_s d+\frac{2n_0}{d}
+O_s(\log n_0).
$$

Choose $d$ to be a multiple of $s$ nearest to

$$
\sqrt{\frac{2n_0}{\alpha_s}}.
$$

Then

$$
\log_2\frac{N}{r_3(N)}
\le
\sqrt{8\alpha_s}\sqrt{n_0}+o_s(\sqrt{n_0}).
$$

By (6),

$$
\alpha_s\le\log_2(1/\lambda)+\frac{\log_2 10000}{s}.
$$

First take the limit superior as $N\to\infty$ at fixed $s$. Then let $s\to\infty$. This proves

$$
\boxed{C\le\sqrt{8\log_2(1/\lambda)}.}
$$

In natural logarithms the corresponding coefficient is

$$
\boxed{C_{\rm nat}=\sqrt{8\ln(1/\lambda)}.}
$$

For $\lambda=1/2$, these formulas recover $\sqrt8$ and $2\sqrt{2\ln2}$, respectively.

## 6. Numerical enclosure

For the new rate an especially simple integer certificate is

$$
\boxed{
1000000^{42654}
<
2^{33443}580733^{42654}.
}
$$

Also,

$$
8\cdot33443\cdot10^{12}
<
2504481^2\cdot42654.
$$

Therefore

$$
8\log_2(1000000/580733)
<
8\frac{33443}{42654}
<
(2.504481)^2.
$$

The sharper enclosure uses

$$
z=\frac{x-1}{x+1}
$$

and the rational bounds

$$
2\sum_{j=0}^{19}\frac{z^{2j+1}}{2j+1}
<
\ln x
<
2\sum_{j=0}^{19}\frac{z^{2j+1}}{2j+1}
+\frac{2z^{41}}{41(1-z^2)}.
$$

The upper tail bound follows by comparison with a geometric series.

The exact checked enclosure is

$$
\boxed{
2.50448090869
<
\sqrt{8\log_2(1000000/580733)}
<
2.50448090870.
}
$$

The two endpoints enclose the limiting coefficient of this construction.

## 7. Exact replay and finite recursion

Each row of [CERTIFICATES.json](CERTIFICATES.json) gives the two knot locations, the two ordinates and the two endpoint margin bounds as reduced rational strings. The last ordinate is the left limit at $p_*$. The file also gives the exact four enlarged terms, the two angular integrals before multiplication by $1/(2\lambda^2)$ and the integer exponent witness.

[The primary verifier](verify_folded_seam.py) checks the ordinary tangent and chord inequalities and uses successive one-dimensional primitives for the enlarged integral. [The independent oracle](independent_oracle.py) checks the ordinary endpoints with the actual phase switch and checks the enlarged integral by polygon integration. Both use integers and exact fractions.

Two finite stress tests enumerate all proper progressions among accepted inputs using the height weight $1/256$. The weight for the general construction is chosen by the compactness argument in Section 3.

| Odd radix | Blocks of length four | Ambient size | Accepted inputs | Proper progressions checked | Positive defects |
|---:|---:|---:|---:|---:|---:|
| 19 | 1 | 130,321 | 1,290 | 9,030 | 9,030 |
| 7 | 2 | 5,764,801 | 572 | 62 | 62 |

The oracle also checks eight exact inputs with block size five. Each enters a seam at coordinate two with four coordinates remaining and with nonzero inherited state $M_{\mathrm{mem}}=17/30$. The check compares a literal vector update with a representation of each unread coordinate as $sW_i+t+\beta_i M_{\mathrm{mem}}$.

In the angular coordinate the inherited term is $\beta_1\kappa M_{\mathrm{mem}}=-3770243/135000000$. The seam tail inherits $\sigma\kappa^2M_{\mathrm{mem}}$, which is $875993/67500000$ in a low fold and $-875993/33750000$ in a high fold. The check covers both sheets in each branch and both acceptance at $.10$ and rejection at the terminal endpoint $.08$.
