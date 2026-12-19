# Forward spectra and counterexamples

## Which coefficient is a moment?

Use the massless forward convention $u=-s$ with a positive gap $B=M^2$
in the retained spectral measure. Light poles and low-energy cuts must
already have been removed if present. Assume a twice-subtracted relation
with no independent polynomial of degree two or higher. For the right
cut, define

$$
g_k=[s^k]A_R(s)=\int_B^\infty\frac{d\rho(\mu)}{\mu^{k+1}},
\qquad k\ge 2,\qquad d\rho\ge 0.
$$

At orders $2$ through $6$ use the dimensionless node $x=B/\mu$ and the
measure $d\nu$ obtained by pushing $\mu^{-3}d\rho$ forward to $x$. Then

$$
h_i=B^i g_{i+2}=\int x^i\,d\nu,
\qquad a_i=B^i[s^{i+2}]\big(A_R(s)+A_R(-s)\big)
=(1+(-1)^i)h_i.
$$

The odd Taylor coefficients of the full even amplitude vanish. Its even
coefficients determine only $h_0,h_2,h_4$ here. Supplying both vectors
tests the additional right-cut information. For $g_2>0$, the ratio
$Bg_3/g_2$ is a mean of $x$, and $B^2(g_2g_4-g_3^2)/g_2^2$ is its
variance. A pole at the gap attains the upper mean bound. Sending the
pole mass to infinity approaches the lower bound. The closed interval
includes $x=0$, which is a limit point of the physical support.

## Positive data

Every pole $R/(\mu-s)$ contributes $R\mu^{-3}(1,x,x^2,x^3,x^4)$.
The function `poles` in [spectra.py](positivity/spectra.py) uses
$(\mu,R)$ pairs, with $\mu$ already a squared mass. The physical
coefficient of $s^{i+2}$ from the right cut is recovered by dividing
$h_i$ by $B^i$.

| Case | Construction |
| --- | --- |
| `scalar` | Tree exchange with $B=\mu=4$, $R=8$. All five $h_i=1/8$, so $g_3/g_2=1/4$ and the variance vanishes. |
| `regge` | Four narrow resonances at $\mu=n$ for $n=1,2,3,4$ with spin $J=2(n-1)$ and angular weight $(2J+1)P_J(z)$, $z=\cos\theta$. At $z=1$ the weight is $2J+1$. |
| `veneziano` | The four massive pole weights derived below. Both finite towers have $B=1$ and nodes on the grid $j/12$. |
| `continuum` | $d\rho=d\mu$ for $\mu\ge 1$, so $d\nu=x\,dx$ and $h_i=1/(i+2)$. The determinant of the three by three Hankel matrix is $1/43200$. |
| `grid-facet` | $B=3/2$ and unit moment weight at each of $1/4,1/2,3/4,1$. The quartic with these roots gives a saturated facet. |
| `zero` | The zero measure. Coefficient ratios are undefined. |
| `infinity` | Unit mass at $x=0$ in the closure, approached by poles with $R=\mu^3$. No finite pole realizes this vector. |

### Spin content of the finite beta spectrum

Use unit slope. In the ordered Euler beta function
$\Gamma(-s)\Gamma(-t)/\Gamma(-s-t)$, the coefficient of $1/(n-s)$
at positive integer $n$ follows by the gamma recurrence,

$$
R_n(t)=\frac{1}{n!}\prod_{k=1}^n(t+k).
$$

Take these residues before the forward limit. This discards the massless
poles and regular terms. On the massless $s=n$ shell take
$t=n(z-1)/2$ and $u=n(-z-1)/2$. Expand the even combination
$R_n(t)+R_n(u)$ in four-dimensional Legendre partial waves.

| $n$ | $P_0$ | $P_2$ | $P_4$ |
| --- | --- | --- | --- |
| 1 | 1 | 0 | 0 |
| 2 | 1/3 | 2/3 | 0 |
| 3 | 1/4 | 3/4 | 0 |
| 4 | 7/45 | 34/63 | 32/105 |

The code multiplies out each polynomial and changes basis. Every row has
nonnegative entries and sums to $R_n(0)+R_n(-n)=1$. Thus the forward
weights give $h_i=\sum_{n=1}^4 n^{-3-i}$. The finite towers test the
pole contributions to a forward dispersion relation. Truncation does
not establish high-energy boundedness, full angular crossing or the
existence of a complete unitary scattering theory.

## Exact failures

Put $H=(h_{i+j})_{i,j=0}^2$, $S=(h_{i+j+1})_{i,j=0}^1$, and
$T=(h_{i+j+1}-h_{i+j+2})_{i,j=0}^1$. These are Gram matrices for
weights $1,x,x(1-x)$ on the support interval. Each negative example
has at least one obstruction.

| Case | Obstruction in unscaled rational input units |
| --- | --- |
| `bad-crossing-odd` | $a_1=1$ violates evenness. |
| `bad-crossing-even` | $a_4=1$ while $2h_4=2$. |
| `bad-leading` | $h_0=-1$. |
| `bad-gap` | $h_1=2>h_0=1$. The apparent pole has $x=2$. |
| `bad-slope` | $h_1=-1/2$. |
| `bad-hankel` | $h_0h_2-h_1^2=-512$. |
| `bad-hankel-four` | All order-two minors of $H$ are positive but $\det H=-150000$. |
| `bad-shift` | $H$ is positive definite but $\det S=-100$. |
| `bad-localizer` | Nodes $1/2,3/2$ with weights $99,1$ have decreasing moments and $H,S\succeq0$, yet $\det T=-297/16$. |
| `bad-grid` | The single node $1/3$ violates even the projected grid inequality from $(x^2-1/16)(x^2-1/4)$. |
| `bad-full-grid` | Adding a unit atom at $3/4$ passes every projected facet. The full quartic $\prod_{j=1}^4(x-j/4)$ still pairs to $-5/1296$. |

Both grid failures use $j/4$ for $j=0,\ldots,4$. Each measure is
admissible on the interval. Its failure excludes only the specified grid.

### A physical interpretation of the negative leading term

For an explicit classical example use $X=-(\partial\phi)^2/2$ with
mostly positive metric and $P(X)=X-\lambda X^2$, $\lambda>0$.
The four-point contact amplitude is
$-\lambda(s^2+t^2+u^2)/2$. At $\lambda=2$ its forward coefficient
$a_0=-2$ matches `bad-leading`. On a homogeneous timelike background
the quadratic fluctuation has time kinetic coefficient
$P_X+2XP_{XX}=1-6\lambda X$ and gradient coefficient
$P_X=1-2\lambda X$. For $0<\lambda X<1/6$ both are positive and
$c_s^2=(1-2\lambda X)/(1-6\lambda X)>1$. This is a low-energy
characteristic speed in the stated classical theory. A failed moment
test alone says which spectral assumptions cannot hold together.
It does not determine a microscopic signal front velocity.
