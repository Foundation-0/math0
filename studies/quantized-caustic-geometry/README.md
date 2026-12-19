# How much precision survives a change of coordinates?

The plane $x+2y-z=8$ meets 201 closed unit cells with centres in $\{0,\ldots,8\}^3$. It cuts through 121 of them. Count a tangency as a change of sign and 80 extra cells enter the answer. Fix the rounding lattice and we still need to know where the point lies inside its cell.

The same distinction matters when we choose coordinates. We can rotate a normal onto an axis and narrow its slab as much as orthogonality allows. The very same rotation can widen another slab by the entire factor we just gained. We can also parameterise a positive definite matrix by a factor, so that every rounded factor gives a positive semidefinite matrix, and make the metric error larger in the process.

[The proofs](ANALYSIS.md) ask how far a set of admissible perturbations reaches in the direction that decides the question. At a multiple root even the scale of the answer changes, because the first nonzero power of the displacement can be the second, third or fourth.

**N0** marks classical identities, inequalities and their direct consequences. **N1** marks the particular extremal comparisons, bit and distortion calculations, counterexamples and finite certificates here. The labels make no priority claim. The proofs cover families. The generator and independent verifier check finite instances with integers and rational arithmetic.

## 1. Counting the cells

**N0.** A closed error box of radius $h$ can reach $a^\top x=c$ exactly when $|a^\top x-c|\le h\|a\|_1$. Its Euclidean half-width is $h\|a\|_1/\|a\|_2$. For a unique maximiser of affine functions, divide each competing gap by the corresponding difference of slopes in $\ell_1$ and take the minimum. A tie at this radius may involve several competitors.

**N1.** For $x+2y-z=M$ the first two count columns use $h=1/2$. The third counts lattice points in the dilated slab $|x+2y-z-M|\le M$ inside $[0,M]^3$. Its volume is $5M^3/6$. The last column gives the area of the plane inside the union of the unit cells, divided by $\sqrt6$.

| $M$ | Strict | Closed | Dilated | Normalised area |
|---:|---:|---:|---:|---:|
| 1 | 6 | 8 | 6 | 2 |
| 2 | 13 | 21 | 21 | 9/2 |
| 3 | 24 | 38 | 50 | 8 |
| 4 | 37 | 61 | 99 | 25/2 |
| 5 | 54 | 88 | 172 | 18 |
| 6 | 73 | 121 | 275 | 49/2 |
| 7 | 96 | 158 | 412 | 32 |
| 8 | 121 | 201 | 589 | 81/2 |

## 2. Turning the normal

**N0.** For orthogonal $Q$, the half-width in units of $h$ lies between $1$ and $\sqrt N$. Equality requires respectively one nonzero coordinate or equal absolute coordinates in $Q^\top a$.

**N1.** The normalised Walsh–Hadamard matrix in Sylvester order $H_N$ exchanges these extremes for the all-ones vector and the first coordinate vector. Insert independent uniform signs $D$ before $H_N$. Each entry below is $\mathbb E\|H_N D a\|_1/\sqrt N$. Multiplying back by $\sqrt N$ gives the actual mean, which can be irrational.

| $N$ | Signs enumerated | $e_1$ | All ones | $(2,1,\ldots,1)$ | $(2N,1,\ldots,1)$ |
|---:|---:|---:|---:|---:|---:|
| 2 | 4 | 1 | 1 | 2 | 4 |
| 4 | 16 | 1 | 3/2 | 9/4 | 8 |
| 8 | 256 | 1 | 35/16 | 175/64 | 16 |

The two middle families improve in expectation at all three sizes. The last family gets worse despite having every coordinate nonzero.

## 3. Splitting a root

**N0.** A transverse constant perturbation of an order $n$ root gives a Puiseux expansion with leading displacement of order $\varepsilon^{1/n}$. **N1.** For $u^n=\varepsilon=2^{-b}$ the displacement retains exactly $b/n$ absolute bits. A different leading coefficient can change that by a constant.

The first two numerical columns use $b=12$. The last two give open brackets for the **positive** root at $b=13$, with **both endpoints divided by 65536**. The second family keeps the mixed term. Every monomial case also comes from a perturbed Jordan block.

| $n$ | Bits retained | Bits lost | $u^n=\varepsilon$ | $u^n=\varepsilon(1+u)$ |
|---:|---:|---:|---:|---:|
| 1 | 12 | 0 | (7, 9) | (8, 9) |
| 2 | 6 | 6 | (724, 725) | (728, 729) |
| 3 | 4 | 8 | (3250, 3251) | (3304, 3305) |
| 4 | 3 | 9 | (6888, 6889) | (7067, 7068) |

## 4. Choosing where to round

**N0.** For a scalar chart $v=\Psi(u)$, the limiting ratio of worst output errors at equal half-steps is $|\Psi'(u)|$. **N1.** At a positive half-step $h$ the crossover can move. For the first two rows keep the box in the nonnegative half-line. In the third row $t$ is the logarithm of the positive coordinate.

| Chart | First-order equality | Equality at finite $h$ | Input rounding has larger worst error |
|---|---|---|---|
| $(1-y)/(1+y)$ | $\sqrt2-1$ | $(h+\sqrt{h^2+8})/2-1$ | Below the threshold |
| $r^2$ | $1/2$ | $(1-h)/2$ | Above the threshold |
| $\exp t$ | $0$ | $\log(h/(\exp h-1))$ | Above the threshold |

At $h=1/8$ all three charts switch the preferred domain between the differential and the finite calculation, respectively at the test points $7/16$, $15/32$ and $-1/32$. Feasibility is a separate question. Entrywise rounding can give a determinant of $-1$ where rounding a triangular factor gives determinant zero and a positive semidefinite product.

## Reproduce the certificate

Run from this directory with a standard Python 3.11 or later installation.

```sh
set -eu
sha256sum -c SHA256SUMS
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags generate.py | cmp - CERT.json
  python3 $flags verify.py
  python3 $flags test_mutations.py
done
```

[Generation](generate.py) uses grid counts, truncated simplex volumes, Walsh butterflies, determinant expansion, bisection and Taylor remainders. [Independent replay](verify.py) uses parity, projection, binomial sums, elimination, Sturm chains and positive series bounds. Neither imports the other. [Negative controls](test_mutations.py) exercise the verifier on disposable copies. The [certificate](CERT.json) has a unique byte encoding, including the terminal newline.

The compact rows use these fields in order.

- `support` gives the minimum, maximum and squared half-width in the mixed-normal example. `cells` gives $M$, the central count, strict and closed counts, the dilated count, its volume and the normalised area. `fan` gives two coordinates, the first contact radius and the possible tied index sets, encoded as strings of digits.
- `walsh` gives $N$, first coordinate, repeated tail coordinate, original norm in $\ell_1$, transform norm before normalisation with all signs positive and the rational mean in the table.
- `roots` gives $n,b$, the coefficient of $u$ in $1+s u$, the two bracket numerators and the characteristic coefficients in ascending order. The mixed example has no matrix attached.
- `charts.rational` gives chart, point and both ratios. `charts.exponential` gives the point and the floors of 1024 times each ratio. `rounding` records the two Cayley outputs, the two Gram determinants, the realised square-map loss ratio, both rounded endpoints enclosing $\exp(-1)$ and the fixed-lattice flip indicators.
