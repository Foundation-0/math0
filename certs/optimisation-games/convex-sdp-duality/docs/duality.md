# Optimality, a positive gap and a missing minimizer

Let $A_i$ and $C$ be symmetric. The inner product counts both copies of each
off-diagonal entry. The two problems are

$$
\begin{aligned}
p^*&=\inf_{X\succeq0}\{\langle C,X\rangle:\langle A_i,X\rangle=b_i\},\\
d^*&=\sup_y\{b^\top y:S=C-\textstyle\sum_i y_i A_i\succeq0\}.
\end{aligned}
$$

For feasible points the gap is $\langle X,S\rangle\ge0$. Equality certifies
both optima. The checker also requires every entry of $XS$ to vanish.
A positive gap requires separate arguments for the two optimal values.

[Elimination](../src/exact.py) constructs a unit lower triangular $L$ and
diagonal $D$ over the rationals. A zero pivot permits a zero residual
column only. Verification reconstructs every entry of a symmetric target
from the supplied factors and checks $d_i\ge0$. Indeed,

$$
z^\top LDL^\top z=\sum_i d_i ((L^\top z)_i)^2\ge0.
$$

The reusable function `src.sdp.verify_pair` takes a list of matrices
`a`, vectors `b,y`, matrices `c,x`, two factor pairs and two claimed
objective values. For example, this verifies a minimum eigenvalue problem.

```python
from src.exact import ldl
from src.sdp import verify_pair

a = [[[1, 0], [0, 1]]]
c = [[3, -1], [-1, 3]]
x = [[1, 1], [1, 1]]
s = [[1, -1], [-1, 1]]
verify_pair(a, [2], c, x, [2], ldl(x), ldl(s), 4, 4)
```

The three ordinary examples in the collection use the following data.

| Record | Constraints | Objective | Optimum |
| --- | --- | --- | --- |
| fixed-diagonal | $X_{11}=4$, $X_{22}=9$ | $-X_{12}$ | $-6$ |
| trace-projector | $\mathrm{tr}(X)=1$ | $v^\top Xv+\mathrm{tr}(X)/3$, $v=(1,2,-2)^\top$ | $1/3$ |
| rank-one | $u^\top Xu=1$, $u=(0,1,1)^\top$ | $X_{11}+2u^\top Xu/5$ | $2/5$ |

## A three-dimensional gap

Use one-based indices in the formulas. Minimize $X_{22}$ with
$X_{11}=0$, $X_{22}+2X_{13}=1$, and $X\succeq0$. A vanishing diagonal entry of
a PSD matrix forces the entire corresponding row to vanish, since
$X_{ij}^2\le X_{ii}X_{jj}$. Thus $X_{13}=0$ and every feasible point
costs one. The diagonal matrix with diagonal $(0,1,1)$ is feasible.

The dual maximizes $y_2$ with slack

$$
S=\begin{pmatrix}
-y_1&0&-y_2\\
0&1-y_2&0\\
-y_2&0&0
\end{pmatrix}\succeq0.
$$

The third row must vanish. Equivalently, the principal determinant at
indices $1,3$ is $-y_2^2$, so every feasible dual objective is zero.
The origin attains that value. Neither side has an interior point.
The checker verifies the forcing equations as identities in the problem
data, then checks the two feasible points. A positive gap between two feasible points alone does not prove a gap
between the optima.

## The same problem on its minimal face

The exposing vector $(1,0)$ gives $E_{11}=\mathcal A^*(1,0)\succeq0$
with $b^\top(1,0)=0$. Let $U=[e_2\ e_3]$. Every feasible matrix has
the form $X=UZU^\top$, $Z\succeq0$. Replacing each data matrix $T$
by $U^\top T U$ preserves its inner product on this face.
Zero padding lifts every feasible $Z$ back to a feasible $X$.

The reduced primal minimizes $Z_{11}$ subject to $Z_{11}=1$. Its strict
point $Z=I_2$ proves this face is minimal. The dual multiplier $(0,1)$
gives zero **compressed** slack and objective one. Its original slack is
indefinite. This is one step of facial reduction, a special case of the
approach underlying [extended SDP duals](https://arxiv.org/abs/2205.13596).
The original dual optimum remains zero.

## A two-dimensional infimum

Minimize $X_{11}$ with $X_{12}=1$. The affine matrix has both off-diagonal
entries $1/2$. The dual slack has diagonal $(1,0)$ and off-diagonal
$-y/2$, forcing $y=0$. This proves a lower bound of zero. The primal
has the strict point with diagonal $(2,2)$, while the dual cannot be
strictly feasible.

For each $k>0$,

$$
X(k)=\begin{pmatrix}1/k&1\\1&k\end{pmatrix}
=\begin{pmatrix}1&0\\k&1\end{pmatrix}
\begin{pmatrix}1/k&0\\0&0\end{pmatrix}
\begin{pmatrix}1&k\\0&1\end{pmatrix}.
$$

The record gives the coefficients of $k^{-1},1,k$. The checker compares
coefficients in $kX(k)=(1,k)^\top(1,k)$, in the constraint and in the
objective. Taking any integer $k>1/\varepsilon$ gives cost below
$\varepsilon$. At $X_{11}=0$, the determinant would be $-1$ for every
finite $X_{22}$. Hence the infimum is zero and unattained.

## Rounding failures

[The binary64 demonstration](../src/drift.py) uses elementary operations
with separate multiplies and additions. Fix a two-dimensional feasibility
problem to the symmetric matrix with upper triangle

$$
(a,b,c)=\left(10,11,\frac{12099999999999999}{10^{15}}\right).
$$

The exact determinant is $-10^{-14}$ and the second elimination pivot
is $-10^{-15}$. After binary64 conversion, evaluating
$c-(b/\sqrt a)^2$ gives $2^{-49}>0$. Ordinary Cholesky can therefore
complete. Subtracting the discriminant root from the trace in the
quadratic eigenvalue formula gives a smaller eigenvalue of zero.

For a separate trace-constrained problem set $u=(10^8+1,10^8)^\top$,
$v=(10^8,-10^8-1)^\top$, $X=uu^\top$, $C=S=vv^\top$ and $y=0$.
Fix the trace to $u^\top u$. Orthogonality gives $XS=0$ exactly.
Rounding the entries first and multiplying in binary64 yields
$-2^{54}I_2$ on the tested arithmetic. This is a large absolute residual
from products of order $10^{32}$. The examples concern these specific
formulas and evaluation order. Other algorithms may behave differently.
