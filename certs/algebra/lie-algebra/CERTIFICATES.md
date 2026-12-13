# Reading the certificates

[lie.cert](corpus/lie.cert) is an ASCII stream. Each line has one tag and a fixed sequence of fields separated by single spaces. Lines end in LF, including the final line. Decimal integers use a minus sign only for negative values and have no leading zeros. Indices start at one except for the tensor unit. Matrices are flattened by rows. The C reader caps the file at 256 KiB, checks every delimiter and rejects any trailing bytes.

The first row is `LIE 1`. The last row is `END 111 4063`. Both count toward the record total. The theorem count assigns one group to each of the following opening tags. Supporting rows belong to the group whose calculation they describe.

| Opening tag | Count | Claim |
| --- | ---: | --- |
| PAIR | 2 | Dihedral order and crystallographic status |
| TYPE | 31 | Cartan determinant, inertia and inverse or obstruction |
| SYSTEM | 9 | Root and coroot systems, highest root and Killing form |
| TRIALITY | 1 | D4 diagram group |
| KISSING | 1 | Dimension-eight kissing bound attained |
| BRAID | 9 | Weyl relations, Coxeter order and spectrum, longest word |
| DIM | 33 | Highest weight, dimension and quadratic Casimir |
| TABLE | 20 | Complete irreducible character |
| TENSOR | 5 | Irreducible decomposition |

## Pair and Cartan conventions

A `PAIR m x y integral` row has a symmetric rank-two Cartan matrix with off-diagonal entry
$z=x+y\varphi$, where $\varphi=(1+\sqrt5)/2$. Both simple roots have squared length two. The two cases have $z=-1$ and $z=-\varphi$. In either case the Gram determinant $4-z^2$ is positive. Python multiplies reflections over the ring with $\varphi^2=1+\varphi$. C uses the trace $z^2-2$ and determinant one of their product to reduce each power by Cayley–Hamilton. The exact orders are 3 and 5. Irrationality of $\varphi$ makes $y=0$ equivalent to integrality. The flag for the I₂(5) pair is therefore zero. Its presence certifies rejection.

For $A_{ij}=\langle\alpha_j,\alpha_i^\vee\rangle$, simple-root columns $v$ have Dynkin labels $Av$. B ends in a short root and C in a long root. The first two F4 nodes are long and the first G2 node is short. D branches at node $n-2$. The finite E chain is $1,3,4,5,\ldots,n$ with 2 attached to 4. The affine E8 chain in file order is $1,2,3,4,5,6,7,9$ with 8 attached to 6. E10 prepends a node and increments those indices.

Each `TYPE name rank detA` gives the diagram and determinant. The next rows are `CARTAN`, `SCALE` for the diagonal of the primitive positive symmetrizer $D$, and `MINORS` for the leading determinants of $G=DA$. Python propagates the edge ratios and computes an exact rational LDLᵀ factorization. C supplies the scale from the diagram and uses fraction-free Bareiss elimination. Both check symmetry and the signs of the leading minors. Dividing the last minor by $\prod d_i$ gives $\det A$.

* The determinants for A, B, C and D are $n+1,2,2,4$. For G2, F4, E6, E7 and E8 they are $1,1,3,2,1$.
* For finite type, `ADJ` gives $B$ satisfying $AB=(\det A)I$. Python obtains it by rational elimination. C verifies the product. Thus $B/\det A$ expands fundamental weights in simple roots. The determinant is a common denominator. For example D4 has determinant four and reduced common denominator two.
* Each affine `NULL` row gives primitive positive marks in the kernel. Positive proper leading minors and a zero last pivot give nullity one.
* The E10 `PIVOT` row stores the numerator and denominator of the negative final pivot. The ten `DELETIONS` entries are determinants after deleting each matching row and column. Checking all preceding pivots in each deletion gives positive semidefiniteness. Only deleting the first node gives a singular matrix.

## Root geometry and Weyl action

`SYSTEM count h dual` starts a list of `ROOT` records sorted by simple coordinates. Each stores $v$, $q=v^T Gv$ and the simple-coroot coefficients $2d_i v_i/q$. Python closes the simple roots under reflection. C verifies the presence of the basis and a strict positive-height descent for every nonsimple positive root. Both check closure under simple reflections and integrality and reflection closure for all ordered pairs. Primitivity gives reducedness because collinear primitive lattice vectors differ only by sign.

`HIGHEST` gives the coordinatewise maximum $\theta$, itself a root. Its height is $h-1$. Write $L=\max_i d_i$. Long roots have squared length two for the normalized metric $G/L$. The highest coroot has height $h^\vee-1$. In the simple-coroot basis the `KILLING` matrix satisfies

$$
K_{ij}=\sum_{v\in\Phi}(Av)_i(Av)_j
=2h^\vee L A_{ij}/d_j.
$$

For D4 the central node is distinguished by degree. Each permutation of the three leaves preserves the Cartan matrix and the whole root set. For E8, integrality and determinant one identify the lattice with its dual. Its even positive form has no nonzero vector shorter than the roots.

The `KISSING` calculation uses the spherical addition theorem, which makes the normalized zonal kernels $P_k$ positive semidefinite on the unit sphere in eight dimensions. The recurrence starts with $P_0=1,P_1=t$ and uses
$(k+6)P_{k+1}=(2k+6)tP_k-kP_{k-1}$. Both implementations check the expansion of

$$
f(t)=80(t+1)(2t+1)^2t^2(2t-1)
$$

in that basis with coefficients $(6,48,150,312,399,360,165)$. For a kissing configuration of size $M$, distinct unit directions have inner product at most $1/2$. The factors make $f$ nonpositive on $[-1,1/2]$. Hence $6M^2\le\sum_{i,j} f(x_i\cdot x_j)\le M f(1)=1440M$. The 240 normalized E8 roots meet the separation condition and attain the bound.

`BRAID` lists the exact orders of $s_i s_j$, with ones on the diagonal. `COXETER` gives $c=s_1\cdots s_r$ on column vectors. Both verifiers test every power from 1 through $h$. The coefficients of $\det(xI-c)$ in `POLY` start with the constant term. `EXPONENTS` includes repetitions. Python uses Newton identities and cyclotomic division. C expands the determinant by subsets of columns and obtains the eigenvalue multiplicities by Fourier inversion using integer sums over primitive roots of unity.

To form `WORD`, start at the identity and right multiply by the first simple reflection whose current simple image is positive. The final element inverts every positive root. The inversion count equals the word length, proving minimality and identifying the longest element. `OPPOSITION` records the node permutation induced by $-w_0$.

## Weight calculations

Each `DIM` row stores the dimension, the highest Dynkin labels and the reduced numerator and denominator of $C(\lambda)=(\lambda,\lambda+2\rho)$. The weight metric is $D A^{-1}/L$ and $\rho$ has all labels one. Writing $v$ for a positive root, its factor in the Weyl dimension formula is

$$
\frac{(\lambda+\rho)^T Dv}{\rho^T Dv}.
$$

Python forms the entire integer numerator and denominator. C cancels their gcd after each factor. Both require exact divisibility and a positive answer. Every nonzero dominant label vector dominates a fundamental vector componentwise, and each factor is nondecreasing. Checking all eight fundamental dimensions therefore proves the E8 minimum. Where dimensions alone are ambiguous, the labels determine the choice. G2 uses $2\omega_2$ for 77 and E6 uses $\omega_3$ for 351.

A `TABLE index count` refers to the corresponding one-based `DIM` row within its type. Each `WEIGHT` lists Dynkin labels in lexicographic order followed by multiplicity. Python generates the support by moving down each simple string from a positive pairing through its reflected endpoint. These steps are forced by the rank-one string theorem. Every weight below the highest admits a simple raising step, so induction from the top of its string proves coverage. C checks the highest weight, root cone, string intervals and reflected weights directly on the sorted list. Both require Weyl invariance and the Weyl dimension sum.

With $m(\lambda)=1$, the remaining weights satisfy

$$
[C(\lambda)-C(\mu)]m(\mu)
=2\sum_{\alpha>0}\sum_{k\ge1}(\mu+k\alpha,\alpha)m(\mu+k\alpha).
$$

The norm bound $\|\mu+k\alpha\|^2\le\|\lambda\|^2$ gives an exact finite summation interval. Both check positive Casimir differences and exact positive integral solutions. C scales away the denominators by $L\det A$. In each adjoint character the nonzero weights are precisely the roots, once each.

`TENSOR left right count` is followed by pairs of module index and coefficient. Index zero denotes the unit. For each weight of the left factor, add the right highest weight and $\rho$, reflect to the dominant chamber, discard singular points, and subtract $\rho$. The weight multiplicity contributes with the parity sign of the reflections. This is the Brauer–Klimyk form of the Weyl character identity. The result must also satisfy both the dimension sum and

$$
\sum_j a_j\dim(V_j)C(\lambda_j)
=\dim(V)\dim(W)\big(C(\lambda_V)+C(\lambda_W)\big).
$$

For E8 the five `DOMINANT` rows give the weight index, the coefficient in the direct character convolution, and the multiplicities in the five summands. The first column names a weight by its highest-weight module. The last five columns sum to the second.

| Weight | Product | 1 | 248 | 3875 | 27000 | 30380 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 304 | 1 | 8 | 35 | 120 | 140 |
| ω₈ | 72 | 0 | 1 | 7 | 29 | 35 |
| ω₁ | 14 | 0 | 0 | 1 | 6 | 7 |
| 2ω₈ | 1 | 0 | 0 | 0 | 1 | 0 |
| ω₇ | 2 | 0 | 0 | 0 | 1 | 1 |

The direct product determines the complete dominant support. Nonnegative summand multiplicities force their supports to lie within it. For dominant $\mu$, every shifted weight $\mu+k\alpha$ in the recursion has strictly larger norm. Reflecting such weights into the closed chamber allows a triangular calculation of all five columns. Weyl invariance extends equality to the full character.

## Implementation boundaries

The underlying structure theorems for root systems, Weyl groups and highest-weight representations, and positivity of the spherical kernels, are mathematical inputs. The programs check the finite calculations that use them. They share the file format and conventions and have separate verification sources.

In C, variable-size mathematical intermediates use checked signed 128-bit operations. Exact division uses positive denominators. Fixed arrays use the catalog limits of rank ten, 240 roots and at most 3,875 weight rows per table. Bounded coordinate and index operations use native integers. For example root coordinates are capped at eight in absolute value, so the absolute root height is at most 80. SHA-256 uses its prescribed unsigned modular arithmetic.

The mutation set is in [tests/cases.py](tests/cases.py). Input edits include a missing root, a changed Cartan bond, an I₂(5) pair marked integral, bad tensor coefficients and a change that transfers 240 units of multiplicity from the E8 root orbit to zero while preserving both dimension and reflection symmetry. Source edits operate on temporary copies. A stronger or incorrect predicate must reject a known good witness. A weakened guard must accept its designated invalid witness. The baseline programs must give the opposite verdicts.
