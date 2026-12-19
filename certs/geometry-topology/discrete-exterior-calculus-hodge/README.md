# Exact discrete exterior calculus and Hodge decomposition

An edge flow on the triangulated annulus can have zero circulation around every triangle and circulation one around the hole. Its harmonic component has squared norm $1/2$ under unit weights. On either triangulated sphere, every closed edge flow is a gradient.

The certificates give the oriented simplices, rational potentials, harmonic bases and loop pairings behind these statements. Independent checkers reconstruct the operators from incidence data. All equalities use integers or reduced fractions, including the error measurements for the binary32 examples.

## Reproduce

~~~sh
make check
~~~

Use Python 3.10 or newer, Make, `sha256sum`, `cmp` and a C11 compiler with address and undefined-behaviour sanitizers. The Python code uses only the standard library. The check runs offline with `OMP_NUM_THREADS=1`.

- `make python` regenerates the data in `.build/`, compares every byte, then checks the certificates and mutations under `-I -B`, `-I -O -B` and `-I -B -W error`.
- `make sanitize` runs the native checks under ASan and UBSan. `make bench` verifies the release build and times each supported kernel.
- `make regenerate` replaces the three files in `data/` and updates `SHA256SUMS`. The ordinary check leaves all four files untouched.

## Decompose a flow

~~~python
from fractions import Fraction
from dec import Complex

mesh = Complex(4, faces=[(0, 1, 2)], extra_edges=[(2, 3), (0, 3)])
flow = [1, Fraction(1, 3), -2, 0, 1]
result = mesh.decompose(flow, weights=[1, 2, 1, 3, 4])
print(mesh.edges)                    # [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3)]
print(result["energies"][-1])        # 53824/7029
~~~

`mesh.edges` orders the coordinates of both vectors. Each edge points from the smaller vertex index to the larger. The order of a face gives its orientation. Entries must be integers or `Fraction` values, and each weight must be positive. Omitting `weights` selects the identity. The result includes `alpha`, `beta`, `gradient`, `coexact` and `h`. Energies follow the order total, gradient, coexact, harmonic.

## Complexes and Stokes pairings

| Complex | Vertices | Edges | Faces | Euler characteristic | Rational Betti numbers in degrees 0–2 |
|---|---:|---:|---:|---:|---|
| Hexagonal disk | 7 | 12 | 6 | 1 | (1, 0, 0) |
| Tetrahedron missing one face | 4 | 6 | 3 | 1 | (1, 0, 0) |
| Octahedral sphere | 6 | 12 | 8 | 2 | (1, 0, 1) |
| Icosahedral sphere | 12 | 30 | 20 | 2 | (1, 0, 1) |
| Annulus | 10 | 20 | 10 | 0 | (1, 1, 0) |
| Cycle graph | 7 | 7 | 0 | 0 | (1, 1, 0) |
| Periodic $3\times3$ torus | 9 | 27 | 18 | 0 | (1, 2, 1) |
| Disk with two holes | 24 | 51 | 26 | −1 | (1, 2, 0) |
| Figure-eight graph | 7 | 8 | 0 | −1 | (1, 2, 0) |
| Real projective plane | 6 | 15 | 10 | 1 | (1, 0, 0) |
| Solid tetrahedron | 4 | 6 | 4 | 1 | (1, 0, 0) |

[verify.py](verify.py) forms boundaries by alternating vertex deletion and coboundaries by directed differences and triangle circulation. It checks $\partial_1\partial_2=0$ and $d_1d_0=0$ entry by entry. Comparing $d_k$ with $\partial_{k+1}^{\mathsf T}$ checks all 5,398 basis pairings in degrees zero and one. Bilinearity gives Stokes' identity for arbitrary rational inputs,

$$
\langle d_k\omega,c\rangle=\langle\omega,\partial_{k+1}c\rangle.
$$

The checker also evaluates 22 explicit rational pairings, checks surface links and boundary circles, and compares the alternating sums of simplex counts and Betti numbers. The solid includes one oriented 3-simplex. Its boundary fills the tetrahedral sphere, $d_2d_1=0$ and $\beta_3=0$.

## Weighted Hodge certificates

Each complex has unit stars and a second set of positive rational diagonal stars. The symmetric matrices in degrees zero, one and two are

$$
\begin{aligned}
L_0 &= d_0^{\mathsf T}W_1d_0,\\
L_1 &= W_1d_0W_0^{-1}d_0^{\mathsf T}W_1 + d_1^{\mathsf T}W_2d_1,\\
L_2 &= d_1 W_1^{-1} d_1^{\mathsf T}.
\end{aligned}
$$

The last expression uses dual face coordinates. For the solid, add $W_2^{-1}d_2^{\mathsf T}d_2W_2^{-1}$ with $W_3=I$. The checker compares every matrix with its factored action on basis vectors. Integer row reduction after clearing denominators proves $\dim\ker L_k=\beta_k$.

[dec.py](dec.py) solves two consistent systems by rational elimination, setting free potential coordinates to zero.

$$
L_0\alpha=d_0^{\mathsf T}W_1\omega,\qquad
(d_1W_1^{-1}d_1^{\mathsf T})\beta=d_1\omega.
$$

Write $g=d_0\alpha$, $c=W_1^{-1}d_1^{\mathsf T}\beta$ and $h=\omega-g-c$. Nilpotency gives $d_1g=0$ and $d_0^{\mathsf T}W_1c=0$. The two systems then give $d_1h=d_0^{\mathsf T}W_1h=0$, hence $L_1h=0$. Moving each differential across the pairing shows that all three components are pairwise orthogonal in $W_1$. Their squared norms sum to the original energy. Positivity makes the components unique even when the potentials have gauge freedom.

[complexes.jsonl](data/complexes.jsonl) contains 54 decompositions. [basis.jsonl](data/basis.jsonl) supplies potential pairs for all 388 coordinate inputs across the 22 weighted spaces. [projectors.py](projectors.py) reconstructs the 66 projection matrices, checks the harmonic constraints on every column, verifies weighted symmetry and trace, and applies the matrices to all 54 flows. Linearity extends the column certificates to every rational input in each space.

## Obstructions

**Periods.** On the annulus, divide the signed change of pentagon index along an edge by five, lifting a wraparound step to $+1$ or $-1$. On the torus use the two lifted grid increments divided by three. The period matrices on the ring and on the horizontal and vertical grid loops are $[1]$ and $I_2$. A gradient telescopes to zero on any cycle. These closed forms therefore have no potential and retain positive harmonic energy under both stars. On the spheres, $\operatorname{im}d_0\subseteq\ker d_1$ and the dimensions agree.

**Integral torsion.** On the six-vertex projective plane, the edges incident to vertex zero form a spanning tree. The other ten edge coordinates identify the integral cycle lattice with $\mathbb Z^{10}$. The face boundary matrix in those coordinates has determinant of magnitude two. Its Smith factors are nine ones and a two. The full boundary has rank ten over $\mathbb Q$ and nine over $\mathbb F_2$.

The signed adjugate fills twice each fundamental cycle. An integral cycle therefore has a rational filling with denominator dividing two. For a rational cycle with common denominator $D$, the bound is $2D$. The loop $0\to1\to3\to0$ pairs oddly with a binary cocycle that vanishes on all boundaries. Its double bounds the integral face chain $(1,1,-1,-1,-1,-1,-1,1,1,1)$ in file order. This exhibits the generator of $H_1(\mathbb{R}P^2;\mathbb Z)=\mathbb Z/2$.

**Signed circumcentric stars.** The two triangles with base $(-1,0),(1,0)$ and apices $(0,\pm1/2)$ give a shared edge weight $-3/4$ and endpoint dual areas $-1/8$. The full signed construction gives $e_{01}^{\mathsf T}L_1e_{01}=-5$. If only the edge star changes sign and the outer stars stay positive, $L_1$ remains a sum of positive semidefinite forms. With $W_0=W_2=I$ the metric operator $W_1^{-1}L_1$ instead has an eigenvalue $-2/3$ and a probe with quadratic value $-200/27$.

**Binary32 drift.** On the unfilled cycle $0\to1\to2\to0$, let $W_1=\operatorname{diag}(\epsilon,1,\epsilon)$ and pin vertex zero. The reduced vertex Laplacian has diagonal $1+\epsilon$, off-diagonal $-1$ and condition number $(2+\epsilon)/\epsilon$. The table measures the rounded components exactly.

| $\epsilon$ | Input flow | Exact harmonic energy | Rounded residual energy | Rounded gradient–residual inner product |
|---|---|---:|---:|---:|
| $2^{-23}$ | (−5, 9, −4) | 0 | 1/262144 | −9/2097152 |
| $2^{-22}$ | (−5, 10, −4) | 1/8388609 | 5/4194304 | −1/524288 |

[exceptions_verify.py](exceptions_verify.py) reconstructs signed areas from circumcentres, decodes the binary32 words in [exceptions.jsonl](data/exceptions.jsonl) and replays elimination with rational round-to-nearest, ties-to-even. In both cases the energy discrepancy is twice the displayed inner product.

## Native verification and timing

The [C11 engine](native/) generates 8,192 integral flows on a seven-sector annulus, half with unit weights and half with weights $(2,3,2,1)$ on the two rings, spokes and diagonals. An independent calculation by sector supplies every expected output. Runtime feature checks select scalar, AVX2 and AVX-512F paths supported by the host. Each path must agree bit for bit on gradients, curls, weighted divergence, reconstruction, nilpotency, harmonic constraints, three inner products and four energies.

Each batch contains 64 flows. The [bounds](native/dec.h) keep all multiplicands in signed 32-bit range. SIMD widening products, differences and accumulations use signed 64-bit lanes. The absolute energy balance stays below $2^{60}$ even under input faults. AVX-512DQ is unnecessary. The native tests perturb inputs and incidence tables and flip one bit in every output word of a test batch per weight profile and engine.

The benchmark rotates engine order over seven rounds, each reusing one weighted batch 2,048 times. It reports median process CPU time per flow and the ratio to scalar time. Timings exclude generation and comparison. They measure the bounded integer verification kernels. Rational projection is performed separately in Python.

[Apache-2.0](LICENSE)
