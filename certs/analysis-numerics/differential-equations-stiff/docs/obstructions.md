# Multistep stability and finite precision

## From backward differences to roots

Use $z=h\lambda$ and the characteristic equation
$\rho(\zeta)-z\sigma(\zeta)=0$. For the $k$-step backward differentiation
formula (BDF),

$$
\sigma(\zeta)=\zeta^k,\qquad
\rho(\zeta)=\zeta^k\sum_{j=1}^k\frac{(1-\zeta^{-1})^j}{j}.
$$

The records store coefficients in ascending powers. The verifier expands
this sum by the binomial theorem. It also computes the coefficients of
$\rho(e^w)-w\sigma(e^w)$ through degree $k+1$ by moments. The first nonzero
term is $-w^{k+1}/(k+1)$ for each of the four formulas below.

At $z=0$, zero-stability requires that all roots have modulus at most one
and that every unit root be simple. A-stability requires the root condition
throughout the closed left half-plane.

| Method | Factorization at zero | Zero-stable | A-stable |
| --- | --- | --- | --- |
| BDF1 | $\zeta-1$ | yes | yes |
| BDF2 | $(\zeta-1)(3\zeta-1)/2$ | yes | yes |
| BDF3 | $(\zeta-1)(11\zeta^2-7\zeta+2)/6$ | yes | no |
| BDF7 | exterior root isolated below | no | no |

For BDF1 and BDF2 put $u=1/\zeta=x+iy$. The real parts of
$\rho/\sigma$ are respectively

$$
1-x,\qquad (1-x)^2+\tfrac12(1-|u|^2).
$$

Both are positive for $|u|\le1$ except at $u=1$. This excludes exterior
roots and leaves only the simple unit root at $z=0$ for $\Re z\le0$.
The leading coefficient of $\rho-z\sigma$ cannot vanish in this half-plane.

The BDF3 quadratic has negative discriminant and conjugate roots of squared
modulus $2/11$. Nevertheless,

$$
\zeta=(9-15i)/17,\qquad
z=-1/36-205i/162
$$

satisfy $\rho(\zeta)=z\zeta^3$ with $|\zeta|^2=18/17$. This witnesses a
failure of A-stability in the open left half-plane.

## An explicit algebraic root of BDF7

Specify the root by its polynomial and a disk containing exactly one zero.
The center and radius are

$$
c=\frac{76805+1019329i}{10^6},\qquad r=10^{-6}.
$$

Write $\rho(c+t)=\sum_{j=0}^7 a_j t^j$. Horner composition in rational
real and imaginary parts gives the strict inequality

$$
r\max(|\Re a_1|,|\Im a_1|)
>
\sum_{j\ne1} (|\Re a_j|+|\Im a_j|)r^j.
$$

On $|t|=r$ the left side bounds $|a_1t|$ from below and the right side
bounds the remaining terms from above. By Rouché's theorem the translated
polynomial has the same zero count as $a_1t$ in this disk, namely one
counted with multiplicity. Its root satisfies
$|\zeta|\ge \Im\zeta>15927/15625>1$. The conjugate is also exterior.
The records retain both bounds as fractions. A separate test expands
$420\cdot10^{42}\rho(c+10^{-6}t)$ with integer binomial sums to check them.

## Dahlquist's second barrier

Consider any consistent real constant-coefficient linear multistep method
with coprime polynomials. Consistency gives $\rho(1)=0$, hence
$\sigma(1)\ne0$. Suppose the method is A-stable. For $\Re s>0$ define

$$
T(s)=\frac{1+s}{1-s},\qquad g(s)=\frac{\rho(T(s))}{\sigma(T(s))}.
$$

Since $|T(s)|>1$ wherever finite, any finite value of $g$ with nonpositive
real part would give a forbidden characteristic root. A pole of this
rational function anywhere in the open right half-plane, including $s=1$,
would also force values of negative real part nearby. Thus $g$ extends to
a holomorphic map of the open right half-plane into itself. Its values on
the positive real axis are positive real numbers.

For $0<t<x$, Schwarz–Pick in this half-plane gives

$$
\left|\frac{g(x)-g(t)}{g(x)+g(t)}\right|
\le \frac{x-t}{x+t}.
$$

Indeed, conjugate the map by the disk coordinates $(s-t)/(s+t)$ at the
source and $(s-g(t))/(s+g(t))$ at the target, then apply Schwarz's lemma
at zero. Cross multiplication gives $g(x)/x\le g(t)/t$. Sending $t$ to
zero yields $g(x)/x\le g'(0)$.

Order $p\ge3$ would imply
$\rho(e^w)/\sigma(e^w)=w+O(w^4)$. Substituting $w=\log T(s)$ would force

$$
g(s)=2s+0s^2+\tfrac23s^3+O(s^4).
$$

Consequently $g(x)/x>2=g'(0)$ for all sufficiently small positive $x$,
a contradiction. BDF2 attains the resulting upper bound of order two.
The verifier computes the three required Taylor coefficients by finite
rational sums. The analytic inequality is proved above.

## A stiff Newton correction in binary32

Take a symmetric Jacobian with orthogonal eigenvectors $(1,-1)$ and
$(1,1)$ of eigenvalues $-1$ and $-10^8$. The backward Euler Newton
matrix $I-hJ$ has diagonal $d=1+h(10^8+1)/2$ and off-diagonal
$u=h(10^8-1)/2$. Choose the residual $(b,-b)$ with $b=1+h$. The exact
solution is the slow mode $(1,-1)$ since $d-u=b$.

Round the exact matrix and residual entries once, then round each
multiplication, subtraction and division during Gaussian elimination.
The first diagonal is a largest first-column pivot in both examples.
With rounding implicit, compute $m=u/d$, $p=d-mu$ and $s=-b-mb$.
When $p\ne0$, back substitution gives $y=s/p$ and $x=(b-uy)/d$.

| $h$ | Rounded $d$ | Rounded $u$ | $p$ | $s$ | Result |
| --- | ---: | ---: | ---: | ---: | --- |
| $1$ | 50,000,000 | 50,000,000 | 0 | −4 | Inconsistent second row |
| $1/2$ | 25,000,002 | 25,000,000 | 4 | −3 | $(3/4,-3/4)$ |

At the larger step, binary32 spacing is four and the slow eigenvalue
two disappears when the entries round to the same value. At the smaller
step the computed slow amplitude $(x-y)/2$ is 25% too small. The
stiffness ratio describes the Jacobian. The Newton matrix has condition
number $(1+h10^8)/(1+h)$. These examples depend on the basis and the
rounding sequence. They make no claim that every system with this
stiffness ratio fails.

The emulator rounds rational values to the nearest multiple of the local
binary32 spacing, with ties to even. It rejects overflow and identifies
both signed zeros with rational zero. A separate test replays the two
solves by packing and unpacking binary32 values.
