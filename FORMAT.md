# Certificate format SC1

A file is a sequence of ASCII lines, each ending in LF. The first line is `SC1 N`, followed by exactly $N$ records with $1\le N\le256$. A line has at most 16,383 bytes before LF. Use one space between tokens. Blank lines, tabs, comments, trailing spaces and extra bytes are invalid. The first two tokens of each record are its type and a unique label matching `[a-z][a-z0-9_]{0,39}`. Labels have no mathematical effect.

A scalar is a reduced fraction such as `-2/3` or an integer such as `0` or `7`. No leading plus, negative zero, leading zeroes, decimal points or denominator 1. Denominators are positive. Input numerator magnitudes and denominators are at most $2^{127}-1$. Integer fields must be encoded as integers. Vectors list their entries in order. Matrices list full rows in sequence. No commas or brackets appear in the file.

The templates below show fields in order. Square brackets in a template mark a conditional group. The square matrix dimension $d=2n$ is one of 2, 4, 6 or 8. A polynomial `p` has all $d+1$ coefficients of $\det(xI-iJV)$ in **descending** order, including zeros. Boolean values are `0` and `1`.

## Canonical maps

```text
S label d S u v determinant pairing areas
```

`S` has size $d$, followed by two length-$d$ vectors. The pullback, Poisson tensor and determinant are recomputed. The same scalar `pairing` must equal $\omega(u,v)$, $\omega(Su,Sv)$ and $\omega(S^\top u,S^\top v)$. The last $n$ scalars are the squared projection areas divided by $\pi^2$, ordered by conjugate pair.

## Williamson spectrum

```text
W label d V p count lo1 hi1 ... loCount hiCount basis [S nu]
```

`V` is real symmetric positive definite. The ordered open intervals have nonnegative left endpoints, no roots on their endpoints, disjoint interiors and exactly one distinct positive root each. Their count exhausts the distinct positive roots. Multiplicities remain in `p`. A `basis` bit of 1 requires a size-$d$ symplectic matrix `S` and $n$ positive scalars `nu` in diagonal order, including multiplicity. The target is $\operatorname{diag}(\nu,\nu)$. Bit 0 makes only a spectral claim.

## Gaussian uncertainty

```text
Q label d V a b p count ok [ptPolynomial ptCount ptOk [w value]]
```

`V` must be real symmetric positive definite even in a certificate of unphysicality. The pair `0 0` makes no state preparation claim. Otherwise the integers $a>|b|$ require a two-mode squeezed vacuum with $\tanh r=b/a$. Its equal diagonal entries are $(a^2+b^2)/(2(a^2-b^2))$. The off-diagonal position correlation is $ab/(a^2-b^2)$ and the momentum correlation is its negative.

`count` is the number of distinct roots in $(0,1/2)$. `ok` is the Hermitian positive-semidefinite decision and must equal the indicator of zero roots. Exactly when $d=4$ and `ok` is 1, append the same evidence for the covariance reflected in $p_2$. If and only if `ptOk` is 0, supply four real/imaginary pairs for `w` followed by its strictly negative Hermitian quadratic value. A reflected failure proves entanglement for a physical input. A physicality failure carries no separability claim.

## Rational step maps

```text
F label method n K h T determinant trace positive D steps [z0 zN E0 EN]
```

Here $n$ counts modes. The size-$n$ matrix `K` is symmetric positive definite, $h>0$ and the kinetic mass is the identity. Both `T` and `D` have size $2n$. The determinant and trace describe `T`. The flag `positive` means the supplied invariant is positive definite. For Euler the flag is always 0 and `D` measures the growing physical energy.

| Method | Step | Matrix $D$ |
|---|---|---|
| 0 | Explicit Euler | $\operatorname{diag}(K,I)$ |
| 1 | Velocity Verlet | $\operatorname{diag}(K-h^2 K^2/4,I)$ |
| 2 | Implicit midpoint | $\operatorname{diag}(K,I)$ |
| 3 | Nine Verlet stages with weights $(1,1,1,1,-2,1,1,1,1)/6$ | $\operatorname{diag}(-T_{pq}/h,T_{qp}/h)$ |

If `steps` is zero the certificate ends with that field. Otherwise $1\le\text{steps}\le100000$. Supply nonzero initial vector `z0`, final vector `zN` and initial and final values of $z^\top Dz/2$. The verifier computes all intermediate states and energies.

## Cubic-field step maps

```text
Y label n h T D
```

The standard Yoshida case has $h>0$. Use $n=1$ for $K=[1]$ or $n=2$ for $K=\left(\begin{smallmatrix}2&1\\1&2\end{smallmatrix}\right)$. Each entry of each size-$2n$ matrix is **three consecutive scalars** $u,v,w$ representing $u+vc+wc^2$ where $c^3=2$ with $c$ real. The step and the invariant are checked in this field.

## Scope of acceptance

The Python entry point reads a bounded regular file or stdin via `verify -`. The C executable reads stdin. On success both emit one `OK type label` line per record, preserving order. Rejection produces diagnostics on stderr. A valid alternative record may describe a different problem. Use `sha256sum -c SHA256SUMS` to pin the distributed examples. Changing the declared record count and supplying an entirely new valid subcollection proves only that subcollection.

Python uses unbounded fractions for the algebra. During orbit replay it limits the common denominator and scaled integer state entries to 4,096 bits after reduction. C bounds each checked arithmetic intermediate to the same magnitude as its scalar inputs. It can reject a mathematically correct certificate for exceeding this range. A rejected file alone provides no physical or mathematical conclusion.
