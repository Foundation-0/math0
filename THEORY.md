# Certificate arguments

## Green identity and the pencil

For sites $i=1,\ldots,N$, take real $p_0,\ldots,p_N>0$, $w_i>0$ and
arbitrary real $q_i$. The executable certificates use rational inputs.
Write $W=\operatorname{diag}(w_i)$ and

$$
(Lu)_i=-p_i(u_{i+1}-u_i)+p_{i-1}(u_i-u_{i-1})+q_i u_i.
$$

With $B_i=p_i(u_i v_{i+1}-u_{i+1}v_i)$, expansion gives
$(Lu)_iv_i-u_i(Lv)_i=B_i-B_{i-1}$. Summation gives $B_N-B_0$ exactly.
If $u_0=\alpha u_1$ and $u_{N+1}=\beta u_N$ and $v$ obeys the same
conditions, both terms vanish. The tests use Dirichlet $(0,0)$, Neumann
$(1,1)$, Robin $(2/3,-1/4)$ and unrestricted traces. Besides individual
vector pairs, they check every independent alternating coefficient on a basis.

The resulting matrix $A$ has diagonal $d_i=p_{i-1}+p_i+q_i$, with
$p_0\alpha$ subtracted at the first site and $p_N\beta$ at the last.
Both corrections apply at $N=1$. The off-diagonals are $-p_i$.
Thus $A$ is symmetric and $W^{-1}A$ is self-adjoint in the $W$ inner product.
The eigenvalues of $Au=\lambda Wu$ are those of the real symmetric
$H=W^{-1/2}AW^{-1/2}$.

## Interlacing, counts and nodes

Expansion along the last row of each leading block of $A-xW$ gives

$$
D_0=1,\qquad D_1=d_1-xw_1,\qquad
D_j=(d_j-xw_j)D_{j-1}-p_{j-1}^2 D_{j-2}.
$$

If consecutive minors vanished, the recurrence would force $D_0=0$.
By the min–max principle, restricting $H$ to the first $N-1$ coordinates
weakly interlaces its spectrum. Equality would be a shared root, and any
repeated full eigenvalue would force equality. This proves simplicity and
strict interlacing, also for the other endpoint by reversal. Deleting the
middle of the three-site Dirichlet Laplacian instead leaves $2I$, sharing
the eigenvalue 2. The distinction also applies to the
[tridiagonal Sturm theorem](https://www.mathematik.uni-wuerzburg.de/fileadmin/10040700/paper/EV-BoundsP.pdf#page=4).

For a shift away from all roots of all minors, unpivoted $LDL^\top$ has
pivots $D_j/D_{j-1}$. Negative pivots count sign changes. Congruence with
$H-xI$ makes this the number of eigenvalues strictly below $x$.
At an internal zero, the neighbors have opposite signs by the recurrence.
Deleting that zero preserves the variation from either side. At a terminal
zero, strict interlacing gives the same number of strictly smaller eigenvalues
in the leading block and the full pencil. Deleting the last entry therefore
implements the strict count even at an eigenvalue.

[The inertia oracle](inertia.py) independently assembles the diagonal from
edge energies. It takes rational Schur complements on the lower triangle.
A zero pivot with nonzero neighbor $b$ gives a two-site block of determinant
$-b^2$, hence one negative and one positive direction. An isolated zero
contributes only to nullity. No small pivot is replaced by a tolerance.

For each pencil, $2N$ rational cuts give $2N-1$ consecutive open intervals.
Strict endpoint signs force alternating roots of $D_N,D_{N-1}$, exhausting
their degrees. The sign checks certify the brackets independently of how
bisection found them. In each full-root interval the leading block's count
is constant. At the enclosed root $\lambda_k$, normalize $u_1=1$. Then

$$
u_{j+1}=\frac{D_j(\lambda_k)}{p_1\cdots p_j},\qquad 1\le j<N.
$$

Positive denominators preserve signs. The prefix variation equals $k$,
so the eigenvector has $k$ changes after zero deletion. An interior zero
has opposite nonzero neighbors. For instance $(1,0,-1)$ has one node.

The binomial family uses $w_{i+1}=\binom{N-1}{i}$ and
$p_i=(N-i)w_i$ for $1\le i<N$. The vector at $2k$ has entry
$[t^k](1-t)^i(1+t)^{N-1-i}$ at site $i+1$. The verifier checks the
weighted residual and Gram matrix directly. For the Dirichlet Laplacian,
take $t=\exp(\pi\mathrm{i}/(N+1))$. The waves $t^{jm}-t^{-jm}$ obey
the Chebyshev recurrence at $2-t^m-t^{-m}$ for $m=1,\ldots,N$, in
increasing eigenvalue order. The code uses cyclic integer coefficients
modulo $t^{2N+2}-1$ for the recurrence and inner products. It cancels
geometric sums with factors nonzero at this primitive root. The residue of
$jm$ modulo $2N+2$ determines the exact sine sign.

### A second construction of the eigenvector polynomials

[The Krylov calculation](kernel.py) solves
$U_i(W^{-1}A)W^{-1}e_1=W^{-1}e_i$ by triangular substitution.
Each new power reaches one more site through a nonzero edge.
It checks $U_1=1$, $\deg U_i=i-1$ and $(A-xW)U(x)=e_N T(x)$.
Subtracting the two pairings at $x,y$ gives the coefficient identity

$$
(x-y)U(y)^\top WU(x)=U_N(x)T(y)-T(x)U_N(y).
$$

Every bivariate coefficient is checked. Distinct roots of $T$ give
weighted orthogonality. Differentiation in $x$ at $x=y=\lambda$ with
$T(\lambda)=0$ gives $-T'(\lambda)U_N(\lambda)=U^\top WU>0$.

### Two obstructions

With unit weights, Dirichlet ends, $p=(1,1,0,1,1)$ and $q=(0,1,1,0)$,
the two blocks have diagonal 2 and off-diagonal $-1$.
Writing $h=(x-1)(x-3)$ gives $D_3=(2-x)h$ and $D_4=h^2$.
Simplicity requires an irreducibility hypothesis. Nonzero interior
couplings suffice for the strict spectral result. Positivity also fixes
the sign convention for nodes.

At unit spacing the centered two-site stencil for $-u''+4u'$ with
Dirichlet ends gives $A=\left(\begin{smallmatrix}2&1\\-3&2\end{smallmatrix}\right)$.
Its skew pairing on $e_1,e_2$ is $-4$. The polynomial $x^2-4x+7$ has
discriminant $-12$. The vectors $(1,\pm\mathrm{i}\sqrt{3})$ belong to
$2\pm\mathrm{i}\sqrt{3}$ and their Hermitian cross product is $-2$.

## Series, ladders and addition

Set $s=-1$ for $J$ and $s=1$ for $I$. In order $n\ge0$ the coefficient
at degree $n+2k$ is $s^k/(2^{n+2k}k!(n+k)!)$. Independently, the
[generating series](https://dlmf.nist.gov/10.12#E1)
$\exp(x(t+s/t)/2)$ gives coefficients $c_{j,n}$ by

$$
2j c_{j,n}=c_{j-1,n-1}+s c_{j-1,n+1},\qquad c_{0,n}=[n=0].
$$

The verifier compares both constructions, including $F_{-n}=s^n F_n$.
It checks $(j^2-n^2)c_{j,n}=s c_{j-2,n}$ and the
[ordinary](https://dlmf.nist.gov/10.6) and [modified](https://dlmf.nist.gov/10.29)
ladders

$$
F_{n-1}-sF_{n+1}=2nF_n/x,\qquad
F_{n-1}+sF_{n+1}=2F_n',\qquad (x^n F_n)'=x^n F_{n-1}.
$$

Terms through degree 31 protect degree 30 after division or differentiation.
The generator on the unit circle yields Jacobi–Anger.
For [Neumann addition](https://dlmf.nist.gov/10.23), expand the left
side by the binomial theorem and compare all 1,496 nonzero coefficients
through total degree 30 with the product series on the right,

$$
J_0\!\left(\sqrt{(x-yt)(x-y/t)}\right)
=\sum_{m\in\mathbb Z}J_m(x)J_m(y)t^m .
$$

Only $2|m|\le30$ can contribute. Substitution $y=x,t=1$ gives
$J_0^2+2\sum_{m\ge1}J_m^2=1$, also checked by direct convolution.
For $z=1/x$, the Lommel polynomials start at $R_{-1,\nu}=0,R_{0,\nu}=1$
and satisfy $R_{m+1,\nu}=2(\nu+m)zR_{m,\nu}-R_{m-1,\nu}$.
A finite binomial formula is checked against this recurrence and against
$J_{\nu+m}=R_{m,\nu}J_\nu-R_{m-1,\nu+1}J_{\nu-1}$ for $\nu=1,\ldots,4$
and $m=0,\ldots,12$. Inputs extend through $30+m$ to check every power
from $-m$ through 30.

## Wronskians

Use $\mathcal W(f,g)=fg'-f'g$. At integer order the reflection sign
$J_{-n}=(-1)^n J_n$ makes
$J_{n+1}J_{-n}+J_nJ_{-n-1}=0$. A linearly independent solution is
$Y_n$. The [Laurent series](https://dlmf.nist.gov/10.8#E1) for
$S_n=\pi Y_n-2(\log(x/2)+\gamma)J_n$ has rational coefficients.
Keeping $S_n$ through degree $30-n$ and $J_n$ through $30+n$ covers
$x\mathcal W(J_n,S_n)+2J_n^2=2$ through degree 30.
The resulting normalization is $\mathcal W(J_n,Y_n)=2/(\pi x)$.

For nonintegral $\nu$, extract $(x/2)^{\pm\nu}/\Gamma(1\pm\nu)$ from
$J_{\pm\nu}$. Each remaining series in $x^2$ has rational coefficients
at rational orders. The constant of
$\Gamma(1+\nu)\Gamma(1-\nu)x\mathcal W(J_\nu,J_{-\nu})$ is $-2\nu$.
At degree $2k$, multiplication by $\prod_{j=1}^k(j^2-\nu^2)$ leaves a
polynomial of degree at most $k+1$. Each convolution term cancels $k$
linear factors and differentiation costs at most one degree in $\nu$.
The 18 distinct nonintegral orders therefore certify all these coefficients
for $0\le k\le16$ by interpolation. For the full solutions the ODE gives
$(x\mathcal W)'=0$. [Gamma reflection](https://dlmf.nist.gov/5.5#E3) yields
the [Wronskian](https://dlmf.nist.gov/10.5#E1)
$-2\sin(\pi\nu)/(\pi x)$.

For $\nu=m+1/2$ remove $\sqrt{2/(\pi x)}$ from both functions.
The [finite forms](https://dlmf.nist.gov/10.49) become
$P_m(z)\sin x+Q_m(z)\cos x$ and $(-1)^m(P_m(z)\cos x-Q_m(z)\sin x)$.
Use $d/dx=-z^2d/dz$ on the polynomials. For $0\le m\le12$ the
coefficients of $\sin^2 x,\sin x\cos x,\cos^2 x$ in the reduced Wronskian
are exactly $((-1)^{m+1},0,(-1)^{m+1})$. Restoring the common factor
gives $(-1)^{m+1}2/(\pi x)$ with no series cutoff.

## Forward instability at one

The alternating 24- and 25-term sums bracket each positive $J_n(1)$.
Both endpoints round to the same binary64 value. For the rounded seeds
$f_0,f_1$, the determinant $J_0 f_1-J_1 f_0$ lies strictly between
$-4\times10^{-17}$ and $-3\times10^{-17}$. Since
$J_0Y_1-J_1Y_0=-2/\pi$ [at one](https://dlmf.nist.gov/10.5#E2),
this proves a nonzero $Y$ component. Even exact propagation of the
rounded seeds gives $f_{25}<-10^{47}J_{25}(1)$.

The binary64 run rounds every multiplication and subtraction.
[Miller recurrence](https://dlmf.nist.gov/10.74#iv) starts at
$b_{51}=0,b_{50}=1$ and divides by $b_0+2\sum_{j=1}^{25}b_{2j}$,
using the generating function at $t=1$. Independent rational replay
rounds to nearest with ties to even. Checking relative error against
both bracket endpoints bounds it throughout the interval.

## Native integer domain

For the Dirichlet pencil at $x=a/b$, the kernel stores $b^kD_k(x)$.
The four Green trace choices are independent of the spectral shift.
The absolute sum of determinant products obeys the majorant
$C_k=14C_{k-1}+16C_{k-2}$ with $C_0=1,C_1=14$, hence
$C_k\le16^k\le2^{48}$. The Green bulk sum is bounded by $12\cdot2\cdot70\cdot7$.

At $z=a/b$, the spherical kernel stores $b^m(P,Q)$, $b^{m+1}(P',Q')$
and the reduced Wronskian times $b^{2m+1}$. Zero is a formal polynomial
argument. For $|a|\le8$, $1\le b\le16$, the absolute coefficient sum
is bounded by $R_0=1,R_1=24$ and
$R_{m+1}=8(2m+1)R_m+256R_{m-1}$. The differentiated sum costs at
most another factor $8m$. Thus $(40+16)R_5^2<2^{61}$ bounds the
Wronskian intermediates. SIMD uses signed widening products where
both operands fit 32 bits and limb products elsewhere.

The independent C reference expands disjoint edge transpositions and
uses block inertia, boundary fluxes and factorial polynomial coefficients.
Python uses pivoted Bareiss determinants and the differential ladder
$F_{m+1}=(m+1)F_m/x-F'_m$ for the reduced spherical solutions.
