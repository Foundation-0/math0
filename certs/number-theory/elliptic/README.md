# Elliptic curve certificates

Over $\mathbb F_{157}$ the curve $y^2=x^3+1$ has 144 points.
A generator search can stop at order 12 and still be correct.
The two points $(5,35)$ and $(8,55)$ each have order 12,
and their cyclic subgroups intersect only at infinity.
Together they prove the group is $(\mathbb Z/12)^2$.

This is one of 350 finite-field computations in a
[514-row certificate](certificates/elliptic.cert). The same file
records the thirteen rational CM invariants, local reduction data,
three Mordell–Weil bases over $\mathbb Q$ and two-isogeny descents
for six triangle areas. Python and standalone C11 independently
reconstruct every row with integer and rational arithmetic.

[Why the results fit together](WHY_ANALYSIS.md) ·
[Verification details](VERIFICATION.md) · [MIT license](LICENSE)

## Reproduce

Use Python 3.10 or later, Make, a C11 compiler with `__int128`,
address and undefined behavior sanitizers, and `sha256sum`.
The test suite runs offline on Linux with no third-party libraries.

```sh
make check
```

To check just the published certificate with either reader, run

```sh
python3 -I -B run.py certificates/elliptic.cert
mkdir -p build
cc -std=c11 -O3 -Wall -Wextra -Werror csrc/elliptic_cert.c -o build/verify
build/verify certificates/elliptic.cert
```

With no arguments, either program emits the full transcript on
standard output. With paths, each prints one verdict per file and
exits unsuccessfully if any file fails. The readers certify a fixed
catalogue by recomputation. The file has no executable expressions,
and supplied fields never control the arithmetic.

## Results

| Computation | Certified result |
|---|---|
| [Finite groups](docs/finite.md) | All good pairs on eight curves for $5\le p\le199$. There are 209 cyclic and 141 noncyclic groups, 101 supersingular reductions and 42 signed CM norm identities. |
| [CM values](docs/cm.md) | All 13 rational singular moduli, with exact Weierstrass invariants and factorizations of $j$ and $j-1728$. Two rational enclosures isolate each integer. |
| [Local reduction](docs/reduction.md) | 50 records covering every Kodaira family, including split and nonsplit nodes, wild reduction, and a translated nonminimal example. Each reports the Tamagawa number and conductor exponent. |
| [Rational bases](docs/mordell.md) | Ranks 1, 2 and 3, each with a full basis verified by cubic descent, rigorous height bounds and a finite index check. |
| [Congruent numbers](docs/descent.md) | Areas 1, 2, 3 have rank zero and no rational right triangle. Areas 5, 6, 7 have rank one and explicit triangles. All 46 candidate squareclasses are decided. |

At good primes the character sum and the independent group-order
calculation agree. The anomalous cases $a_p=1$ are `11a1` at 5 and
`37a1` at 53 and 127. The integer inequality $a_p^2\le4p$ holds
throughout the grid.

### Equations and names

Cremona labels refer to particular equations in an isogeny class.
The Gaussian curve $y^2=x^3-x$ is `32a2`. Its neighbor `32a1` has
$y^2=x^3+4x$. The curve $y^2=x^3+1$ has conductor 36 and label
`36a1`. The conductor-27 curve `27a1` has $y^2+y=x^3-7$.
All four are included, along with `11a1` and the following three
prime-conductor models.

| Curve | Equation | Basis over $\mathbb Q$ |
|---|---|---|
| `37a1` | $y^2+y=x^3-x$ | $(0,0)$ |
| `389a1` | $y^2+y=x^3+x^2-2x$ | $(-1,1),(0,0)$ |
| `5077a1` | $y^2+y=x^3-7x+6$ | $(1,0),(2,0),(0,2)$ |

The upper ranks come from explicit principal-ideal relations in
three real cubic fields. The lower ranks use rational intervals for
the canonical height pairing. The resulting bound on coset
representatives reduces the last generation test to $-3\le x\le3$
with $x$ integral, plus the point at infinity.

The [proof notes](WHY_ANALYSIS.md) separate the classical inputs
from the computations and explain why neither analytic rank
estimates nor a conjectural local-to-global principle is required.
