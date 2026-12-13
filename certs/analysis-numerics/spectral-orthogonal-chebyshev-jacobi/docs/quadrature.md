# Quadrature in the algebra of the nodes

Count all nodes, including any prescribed endpoint, in $n$.
Take $B=(1-x)^a(1+x)^b$, $e=a+b$, $S=P_{n-e}^{(a,b)}$ and $D=BS$.
All four rules integrate **unweighted** polynomials on $[-1,1]$.
The weight $B$ selects the free nodes.

| Rule | $(a,b)$ | Minimum $n$ | Exact through | First obstruction |
|---|---|---:|---:|---|
| Gauss–Legendre | $(0,0)$ | 1 | $2n-1$ | $P_n^2$ |
| Left Radau | $(0,1)$ | 1 | $2n-2$ | $(1+x)S^2$ |
| Right Radau | $(1,0)$ | 1 | $2n-2$ | $(1-x)S^2$ |
| Lobatto | $(1,1)$ | 2 | $2n-3$ | $(1-x^2)S^2$ |

## Why the degree is sharp

$S$ has $n-e$ simple roots inside $(-1,1)$. Otherwise multiply $S$
by the product of the linear factors at just its interior sign changes.
The product has one sign and is nonzero almost everywhere. Its integral
against $B$ contradicts [orthogonality](certificates.md#gram-matrices)
because the multiplier has degree below $n-e$. Thus $D$ has $n$
distinct real roots including the prescribed endpoints.

At each root $t$, the cardinal polynomial is $D(x)/((x-t)D'(t))$.
Use its integral as the weight. This integrates any remainder of degree
below $n$ by interpolation. Divide $f=qD+r$ with $\deg f\le 2n-e-1$.
Then $\deg q<n-e$, or $q=0$ when all nodes are prescribed. Consequently

$$
\int_{-1}^1 qD\,dx=\int_{-1}^1 qSB\,dx=0.
$$

The values of $f$ and $r$ coincide at the nodes, so quadrature returns
$\int r=\int f$. This specialises to [Gaussian quadrature](https://dlmf.nist.gov/3.5.v)
when $e=0$. At degree $2n-e$, the polynomial $DS=BS^2$ vanishes at
every node but has positive integral. For Gauss this integral is exactly
$2/(2n+1)$. The code also checks the first missed monomial by dividing
the positive error by the leading coefficient of $DS$.

Every weight is positive. At an interior node $t$, the polynomial
$B(S/(x-t))^2$ is nonnegative and vanishes at all other nodes.
At an endpoint use $BS^2$ divided by the corresponding factor of $B$.
Both tests lie within the exact range and have strictly positive integrals.

## How the verifier resolves irrational nodes

[The implementation](../spectral/quadrature.py) constructs the polynomial

$$
W(t)\equiv \left(\int_{-1}^1\frac{D(x)-D(t)}{x-t}\,dx\right)
       (D'(t))^{-1}\pmod{D(t)} .
$$

The inverse exists by simplicity and is computed by the extended Euclidean
algorithm. At a root, $W$ is precisely its weight. Newton sums
$s_j=\sum_{D(t)=0}t^j$ give each quadrature value
$\sum_i W_i s_{i+k}$ for $x^k$ using rational arithmetic alone.
For all 1,024 moments through the indicated limits at $n\le16$, the
verifier compares this sum, the integral of the remainder and the exact
monomial integral. It checks division by reconstruction as well.

Eight small rules also have explicit triples $[u,v,c]$ denoting
node $u+v\sqrt{3}$ and weight $c$. The one-node Gauss rule uses
zero with weight 2. For two nodes, $P_2=(3x^2-1)/2$ gives irrational
roots $\pm\sqrt{3}/3$ and unit weights. The code checks the rational
and radical parts separately. Two-node left Radau uses $-1,1/3$ with
weights $1/2,3/2$ and right Radau reflects it. Two-node Lobatto uses
both endpoints with unit weights. No one-node rule can include both
distinct endpoints.
