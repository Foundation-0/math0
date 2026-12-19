# How the checks work

## Spatial certificates

The unit grids have shape (5) and (3, 3), with x varying fastest. A face of weight $a_e$ from $i$ to $j$ contributes $a_e(u_j-u_i)(v_j-v_i)$ to the bilinear form. The exterior node has index −1 and value zero. Dirichlet faces meet that node, Neumann boundaries omit the exterior flux, and periodic boundaries connect opposite sides. A two-site cycle has two parallel edges.

For constant diffusion, $a=1$ and $q=0$. The variable problem uses $q_i=(i+1)/8$ and $a_e=1+(i+1+r)/4$ on the forward face leaving site $i$ along zero-based axis $r$. The lower Dirichlet face starts at the exterior node. The producer builds rows directly. The verifier forms the incidence matrix $D$ and checks every entry of

$$
A = D^\mathsf{T} \operatorname{diag}(a) D + \operatorname{diag}(q).
$$

This proves the summation-by-parts identity for arbitrary vectors on the grid. The verifier also checks symmetry, a unit lower triangular $L$ and $A=L\operatorname{diag}(d)L^\mathsf{T}$. All pivots are positive for grounded problems. The pure Neumann and periodic operators have a final zero pivot and annihilate constants. Rank is exactly one less than the dimension.

### Spectral bounds

Let $r_i=\sum_{j\ne i}|A_{ij}|$. Gershgorin gives outer bounds $g_-=\min_i(A_{ii}-r_i)$ and $g_+=\max_i(A_{ii}+r_i)$. With $R(x)=x^\mathsf{T}Ax/(x^\mathsf{T}x)$ and $w$ the checkerboard vector, the two Rayleigh–Ritz enclosures are

$$
g_- \le \lambda_{\min} \le R(\mathbf 1), \qquad
R(w) \le \lambda_{\max} \le g_+ .
$$

The polynomial producer uses Faddeev–LeVerrier. The verifier evaluates $\det(tI-A)$ independently at $n+1$ integers to fix the degree-$n$ polynomial. Coefficients are stored in ascending order. The Sturm chain begins with the polynomial and its derivative, then takes negative remainders divided by the absolute leading coefficient. Zero terms are omitted when counting sign changes at a cut.

Every reported cell has endpoints $(2j-1)/8192$ and $(2j+1)/8192$. Since $8A$ and its principal submatrices are integral, any rational eigenvalue multiplied by eight must be an integer. Thus the cuts avoid roots and zero pivots of shifted leading minors. A drop of one in Sturm variations isolates one distinct root. The producer counts multiplicity using the signs of the Taylor coefficients of the real-rooted polynomial at each endpoint. The verifier independently counts negative pivots of $A-tI$ and takes the difference. Disjointness and total multiplicity $n$ rule out omissions.

### Positivity

For a nonsingular diffusion matrix the checker requires nonpositive off-diagonals and nonnegative row sums. It checks the claimed inverse $B$ by $AB=I$ and inspects every entry of $B$. All strictly positive row sums give the strict case. The two unshifted Dirichlet examples have zero sums on interior rows, and inverse positivity still holds.

On five Dirichlet sites, centered $-\Delta+6D_0$ has subdiagonal −4, diagonal 2 and superdiagonal 2. The cell Péclet number uses speed times spacing divided by diffusivity. A unit load at the rightmost site gives the alternating solution

$$
(1/42,-1/42,1/14,-5/42,11/42)^\mathsf{T}.
$$

The checker requires both a positive off-diagonal and a negative entry in a verified inverse.

## Stability and consistency

For periodic constant-coefficient stencils take $s$ equal to the mean of $\sin^2(\theta_j/2)$ across dimensions. The one-step gap $1-|g|^2$ or the leapfrog half-trace gap $1-m^2$ has degree at most two in $s$. The verifier infers the real and squared imaginary parts from exact stencil moments.

| Scheme | Real part or half-trace | Squared imaginary part |
| --- | --- | --- |
| Heat | $1-4d\nu s$ | 0 |
| Upwind | $1-2\lvert C\rvert s$ | $4C^2s(1-s)$ |
| Lax–Friedrichs | $1-2s$ | $4C^2s(1-s)$ |
| Leapfrog | $m=1-2C^2s$ | 0 |

A stable record factors the gap as $As(1-s)+Bs^2$ and supplies rational square decompositions $A=\sum a_j^2$, $B=\sum b_j^2$. For a weight $p/q$ the producer subtracts integer squares greedily from $pq$ and divides each root by $q$. Coefficient equality and the following identity certify the whole interval.

$$
s\sum_j [a_j(1-s)]^2+(1-s)\sum_j (a_js)^2+\sum_j (b_js)^2 \ge 0.
$$

Outside the threshold, each record gives a rational $s$ with negative gap. For leapfrog the characteristic equation is $z^2-2mz+1=0$. When $|m|>1$ the larger modulus is strictly greater than $|m|$. At $|m|=1$ a repeated root permits linear growth. The zero frequency always has this degeneracy. At $|C|=1$ the alternating frequency also has it. Initial velocity and the choice of energy space matter for estimates on the two-level state.

### Lax–Richtmyer bound

Take smooth periodic solutions with unit diffusivity or unit speed magnitude, exact initial samples, uniform spacing $h$, fixed nonzero ratio and final time $T\le1$. Assume sup norms at most one for $u_{tt}$ and for each pure fourth spatial derivative in heat flow or the second spatial derivative in transport. These are hypotheses on the continuum solution.

For a stable one-step stencil $P$, the moments enforce consistency and the absolute row sum is one. Thus $P$ contracts the sup norm. If the per-unit-time truncation error is bounded by $\tau$, iteration of $e^{n+1}=Pe^n+\Delta t\,r^n$ gives $\|e^n\|_\infty\le n\Delta t\,\tau$. The records store the exponent and constant of the resulting bound.

| Scheme | Time step | Upper bound on the global error |
| --- | --- | --- |
| Heat | $\nu h^2$ | $(\nu/2+d/12)h^2$ |
| Upwind | $\lvert C\rvert h$ | $(\lvert C\rvert+1)h/2$ |
| Lax–Friedrichs | $\lvert C\rvert h$ | $(\lvert C\rvert+1/\lvert C\rvert)h/2$ |

Taylor remainders give a time contribution $\Delta t/2$. Space adds $dh^2/12$ for centered heat differences and $(w_-+w_+)h^2/(2\Delta t)$ for the left and right transport coefficients. These estimates use the stability-to-convergence direction. There is no such claim for leapfrog, nonperiodic closures or inexact initial samples.

### Fourier–Galerkin heat equation

On a period of $2\pi$, retain the modes $-4\le k\le4$. In an orthonormal basis the squared norm is the sum of the squared coefficient moduli. Forward Euler multiplies each by $g_k=1-\Delta t\,k^2$, hence the sharp cutoff $\Delta t\le2/4^2$. The implicit midpoint rule for this linear system is Crank–Nicolson. Its multiplier $b_k$ satisfies $2(b_k-1)=-\Delta t\,k^2(1+b_k)$. The identity $1-b_k^2=\Delta t\,k^2(1+b_k)^2/2$ proves contraction. This calculation addresses time stepping in the retained subspace only.

## Energy and drift

The three-site Hamiltonian has diagonal 2 and adjacent entries −1. Python produces the Cayley map by solving a real block system for complex data with $\Delta t=1/2$. The verifier checks Hermiticity, the residual $U-I=i\Delta t H(I+U)/2$, the Gram matrix and $U^*U=I$. The initial vector is $(1,i,(1-i)/2)$. The producer powers the map by squaring. The verifier advances integer numerators with a common denominator and checks each of 128 norms. The forged control adds $1/1000$ to the real part of $U_{00}$. Only the corrected matrix can satisfy the required Cayley residual, and the supplied perturbed matrix must fail isometry.

Velocity Verlet applies a half kick, a drift and a half kick. For symmetric stiffness $K$ and step $h$, its quadratic invariant is

$$
\frac12 \left(p^\mathsf{T}p+q^\mathsf{T}(K-h^2K^2/4)q\right).
$$

The verifier checks positivity of the metric $G$ by strict diagonal dominance and verifies $M^\mathsf{T}GM=G$ and $M^\mathsf{T}JM=J$, where $J$ is the canonical symplectic form in position–momentum order. The physical energy generally varies. At $h=1/2$ forward Euler for the unit oscillator scales both forms by $5/4$ per step.

The floating-point examples specify operation order in `src/spectral/drift.py` and store hexadecimal values. For the grounded path, order the sites center, left, right. The edge weights are 3 and 12, and only the right site has reaction $2^{-49}$. A constant test vector and the first coordinate vector give $\kappa_2(A)\ge45\cdot2^{49}$. Elimination gives the last exact pivot $2^{-49}$ and the rounded pivot $-2^{-51}$. For the scalar Cayley factor $(3+4i)/5$, integer powering independently checks the squared numerator norm $25^{65536}$.

## File formats and independent checks

The JSON Lines file uses sorted keys, ASCII, no insignificant whitespace and one LF per record. Rational strings are reduced with positive denominator and omit a denominator of one. Complex values are real–imaginary pairs. The Python loader checks exact fields, types, case parameters, unique keys and complete catalogue order. It rejects lines longer than 16,384 bytes. The regression suite separately checks byte-for-byte regeneration.

To inspect the bounded data sent to C, run

```sh
make build/proof
python3 -I -B tools/certify.py --wire | build/proof
```

The bridge flattens fields without doing proof arithmetic. Each line begins with one tag and uses single spaces between canonical rational or integer tokens. Matrices are row-major, booleans are 0 or 1, and every line ends in LF.

| Tag | Fields in order | Native checks |
| --- | --- | --- |
| S | n, class, matrix, row sums, pivots unless class 4, inverse unless class 3 | Sign conditions, symmetry for classes 1–3, leading determinants by subset expansion, pivot products, inverse identity |
| T | scheme, ratio, verdict, three ascending gap coefficients, two weights | Exact polynomial equality at 0, 1/2 and 1, sufficient for quadratics, and weight signs |
| C | n, unitary verdict, step, Hamiltonian, map, Gram matrix | Hermiticity, complex residual and isometry or their failure |
| M | n, Euler flag, step, stiffness, map, metric | Explicit block formulas, positive metric, energy and symplectic identities or Euler scale |
| F | cutoff, step, explicit verdict, explicit gains, implicit gains | Both modal equations, explicit stability and implicit contraction |

Spatial classes 1–4 mean strict, weak, singular and violation. Scheme numbers 1–5 mean 1D heat, 2D heat, upwind, Lax–Friedrichs and leapfrog. The native limit is nine rows, four mechanical coordinates or Fourier cutoff 128. Signed numerator magnitudes and positive denominators must fit in 63 bits, including intermediates. The checker rejects overflow even when further cancellation could give a small result. Python checks problem identity, complete coverage, face assembly, Sturm isolation, individual rational squares, convergence constants, endpoints and rounding examples. The C format contains only the listed algebraic claims.

## Native stencil conventions

Let $u$ be the center, $S$ the sum of four axial neighbors, $D$ the diagonal sum and $\Delta_5=S-4u$. Rows increase southward. The stencil library uses the sign of $\Delta$ for the Laplacians. The spatial certificates use $-\Delta$.

| Operation | Exact value |
| --- | --- |
| `laplace5` | $\Delta_5$ |
| `laplace9` | $(4S+D-20u)/6$ |
| `helmholtz` | $3u/2-\Delta_5$ |
| `heat` | $u+\Delta_5/8$ |
| `advdiff` | $u+\Delta_5/8-(u_E-u_W)/16+(u_S-u_N)/16$ |

The largest sum of absolute numerator coefficients is 40. Every partial sum therefore has magnitude at most $40\cdot2^{31}$ for signed 32-bit inputs. The vector paths widen in blocks of four or eight output cells, with scalar edges and tails. Runtime dispatch chooses the widest supported path. The Python oracle extends the grid with ghost cells and evaluates directional differences, including the mixed fourth difference for the nine-point rule. A rollout multiplies denominators exactly without rounding at intermediate steps.

The mutation test compiles five control stencils and 120 single-literal variants in one scalar library. Each of 25 center or axial weights is zeroed, negated, doubled and tripled. Each of five denominators is increased by one through four. A successful call must disagree with the rational oracle to count as a kill. For every JSON record the corruption test alters twelve field values and tries four schema or encoding faults. It checks distinctness across the suite. The native corruption test additionally changes the final token of every bounded proof.
