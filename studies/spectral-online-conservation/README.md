# When does a helicoid shear preserve every zero?

The area element can stay fixed while a reciprocal pair of zeros leaves the unit circle and comes back. Even checking both ends of the deformation misses the pair.

Take the Jacobi site $J(t)=\left(\begin{smallmatrix}t&-1\\1&0\end{smallmatrix}\right)$ and multiply sites in the order written. Use the two words

$$
A=J(4)J(1/4)J(4)J(0),\qquad B=J(6)J(-1/2)J(-21/8).
$$

Write $H_s=\left(\begin{smallmatrix}1&0\\s&1\end{smallmatrix}\right)$. Changing the angular frame on the first arc gives $M_s=H_{-s}AH_sB$. In the rectified chart at $(R,\rho,y)=(4,2,2)$, the change in shear from pitch zero is $s=a^2/(16+a^2)$. The trace is

$$
T(s)=\tfrac14+16s(1-s).
$$

At zero pitch and in the limit $s\to1$ the trace is $1/4$. In between, **both roots of $z^2-Tz+1$ leave the circle exactly when $16<7a^2$ and $a^2<112$**. At the two edges they coincide at $+1$. At $a=4$ they are $4$ and $1/4$, which pull back to $4/5$ and $1/5$ under $z=\xi/(1-\xi)$.

[Aperture.lean](Aperture.lean) derives the seven sites by rescaling the six sites in [Window.lean](Window.lean). Conjugating both arcs by $\mathrm{diag}(r,1)$ replaces $s$ by $rs$ in the trace. Consequently *any* nonzero rational tilt can produce the same excursion if the arcs may vary. Conjugating the whole loop by one common frame, on the other hand, leaves its trace fixed.

## A finite test for every pitch

Take any two determinant-one matrices $A,B$ and write $b_A=A_{12}$, $b_B=B_{12}$. Direct multiplication gives

$$
T(s)=T_0+Ls-b_A b_Bs^2,\quad T_0=\operatorname{tr}(AB),\quad
L=b_A(B_{11}-B_{22})+(A_{22}-A_{11})b_B.
$$

Fix $R\ne0$ and $s=k a^2/(R^2+a^2)$. For each sign $e=\pm1$ form three coefficients

$$
\alpha=2+eT_0,\qquad \beta=2\alpha+eLk,\qquad
\gamma=\alpha+eLk-e b_A b_B k^2.
$$

**Every root stays on the circle for every finite pitch if and only if both triples pass**

$$
\alpha\ge0,\quad\gamma\ge0,\quad
\big(\beta\ge0\ \lor\ \beta^2\le4\alpha\gamma\big).
$$

The reason for the third test is visible on putting $u=R^2,v=a^2$. Multiplying $2+eT(s)$ by $(u+v)^2$ gives $\alpha u^2+\beta uv+\gamma v^2$. Once the endpoints pass, a negative mixed coefficient supplies the test direction $(2\gamma-\beta,2\alpha-\beta)$. The value there is $(\alpha+\gamma-\beta)(4\alpha\gamma-\beta^2)$. The proof also constructs a finite witness when the limiting endpoint is negative.

[Bands.every_pitch](Bands.lean) works over an ordered field admitting square roots of nonnegative elements. [Radical.rational_arcs](Radical.lean) tests the full rational projective quadrant, including $u=0$, entirely over $\mathbb Q$.

## What counts as a zero

The spectral variable is the Floquet multiplier $z$. The site parameters, for instance $t=E-V$, are fixed. A word of any length gives one quadratic in $z$. Products of quadratics correspond to a direct sum of loops.

For $z=(u+iv)/(u-iv)$, clearing the denominator gives $(2-T)u^2-(2+T)v^2$. The Bézoutian with the odd polynomial $X$ has diagonal entries $2+T,2-T$ in the basis $(1,X)$. Its positive semidefiniteness is equivalent to $T^2\le4$. The projective chart retains both endpoints. Under $z=\xi/(1-\xi)$, the preimage of $z=-1$ is $\xi=\infty$. Every finite preimage with $|z|=1$ has $\operatorname{Re}\xi=1/2$.

[Circle.lean](Circle.lean) doubles the complex coordinates to avoid division by two. For **each existing root**, membership in the circle is equivalent to the form test over an ordered commutative ring. For existence and exhaustive splitting, `HasRadicals` states the square-root hypothesis explicitly. The rational proof instead works in $\mathbb Q[\epsilon]/(\epsilon^2-(T^2-4))$. The two doubled factors have roots $T\pm\epsilon$. Conjugation reverses $\epsilon$ for nonpositive discriminant and fixes it otherwise. At zero discriminant the two factors coincide after killing the nilpotent coordinate.

[Census.lean](Census.lean) factors the actual product, registers one entry per linear factor and proves that the list exhausts its zeros. For $n$ blocks with traces $T_j$,

$$
N=2n,\qquad N_{\rm off}=2\,\#\{j:T_j^2>4\}.
$$

Thus a sound line count of at least $2n-1$ forces all $2n$ zeros onto the circle. The count retains repeated roots. A monic palindromic linear polynomial has only $-1$, so degree two is minimal for escape. The first failing integer traces are $\pm3$.

## Two Cayley rotations

For rotations by $(p+i)/(p-i)$ and $(q+i)/(q-i)$, put $r=pq\ge1$. The two gap numerators, after multiplying by $(p^2+1)(q^2+1)$, are $4((r-1)^2-rs^2)$ and $4((p+q)^2+rs^2)$. Only the first can turn negative. [PrimeBands.lean](PrimeBands.lean) proves

$$
\text{all roots on the circle}\iff rs^2\le(r-1)^2.
$$

At a common shear, the **smallest product** in a nonempty list of pairs decides the entire list. For every pitch the same test uses $k$ in place of $s$. These rotations explain when an endpoint test suffices. The argument uses $pq\ge1$ and applies in particular to prime labels.

## Which norm survives the limit?

The induced screw metric is $dR^2+(R^2+a^2)d\theta^2$. Its squared norm changes by exactly $a^2\dot\theta^2$. With $D=R^2+a^2$, the first form has determinant $D$. At angle zero the unnormalised normal is $(0,-a,R)$, and pairing it with the second derivatives gives the matrix with zero diagonal and mixed entry $-a$. The cleared Gauss identity is $KD^2=-a^2$, so $|K|\le a^2/R^4$ away from the axis.

In the rectified Pascal chart let $\rho=R-r_0\ne0$. The metric and connection are

$$
g_a=dR^2+\rho^2(dy+y\tau'_a\,dR)^2,\qquad
\tau'_a=1/\rho-R/D,\qquad \det g_a=\rho^2.
$$

Specify a fixed tangent vector by its zero-pitch orthonormal components $(x,w)$. Its angular coordinate velocity is $w/\rho-y\tau'_0 x$. Put $k=\rho y/R$ and $b=kx$. At pitch $a$ its components become $(x,w+ba^2/D)$. This is precisely the shear used in the transfer. For its squared norm $E_a$, [Helicoid.lean](Helicoid.lean) proves

$$
D^2(E_a-E_0)=a^2(2wbD+a^2b^2),\qquad
R^2|E_a-E_0|\le a^2(w^2+2b^2).
$$

The cross term can have either sign. For the consecutive Pascal–Fibonacci state $(F_{m+1},F_m)$, the addition law gives $E_0=F_{2m+1}$ exactly, with $F_0=0,F_1=1$.

## What the prime phases determine

Give each prime cell a unit phase $z_p$ and a radius $0<r_p<1$ satisfying $p^j r_p^2=1$ for a positive integer $j$. The discrete Kronecker translation acts by $z_p^n$. For a finite list, [Flow.lean](Flow.lean) proves

$$
\left|\prod_p(1-r_p z_p^n)\right|^2
=\left|\prod_p(z_p^n-r_p)\right|^2
\ge\prod_p(1-r_p)^2>0.
$$

Equality in the lower bound holds exactly when every $z_p^n=1$. The local excess is $r_p|1-z_p^n|^2$. At a general level the modulus need not identify the phases. At the minimum it identifies them all.

Sampling $m=p$ in the warped frame and rotating there preserves the sum of squared norms with weights $1-r_p^2$. At zero pitch this gives $\sum_p(1-r_p^2)F_{2p+1}$. `PrimeBands.weighted_defect` proves the same weighted sum of the exact defects at every time.

These are finite statements. The phase steps may be arbitrary unit elements. No density of a logarithmic orbit, infinite Euler product, or identification with an arithmetic zero divisor is assumed or deduced.

## Reproduce

Run `./check.sh` here with Lean 4.36.0 and Python 3. Set `JOBS=4` to run four kernel replays at a time. Build products and reports go into a fresh cache directory outside the source tree.

The nine modules use only `Init` and one another. All 100 named theorems have individual dependency reports. The only dependencies reported are subsets of `propext`, `Classical.choice` and `Quot.sound`. The script treats warnings as errors and runs both kernel replay modes for each module.

[verify.py](verify.py) expands the Cayley substitution on the full polynomial, counts real roots by Sturm division with successive derivative gcds and adds the multiplicity at infinity. It also reconstructs the metric tensor, computes the two fundamental forms and expands finite Euler products by subsets. The three isolated runs give identical output for 47,035 checks, including 19 negative controls.
