# Structured products

An ordered product uses independent inputs. Each term has one linear form in each input and one vector of output coefficients. For a quadratic map the forms read the same array of commuting scalars. The coefficient of a mixed monomial therefore combines both orders of its variables. A quadratic product count bounds the number of scalar multiplications in this model. It does not establish the same bound for the associated ordered bilinear tensor.

All entries use row-major order. Triangular and symmetric inputs use the packed upper triangle. Skew inputs use only the strict upper triangle, with a negative sign below it. The square and Gram outputs are packed upper, the causal output packed lower, and the skew product output full.

## Three ternary quadratic constructions

For an arbitrary matrix $A$, first compute the squares of its diagonal entries and the products $A_{ij}A_{ji}$ for $i<j$. These supply the diagonal of $A^2$. Each upper edge $ij$ receives one product $A_{ij} L_{ij}$ where $L_{ij}$ starts at $A_{ii}+A_{jj}$.

For $i<j<k$, put $x=A_{ij}$, $y=A_{ik}$, $z=A_{jk}$ and $Z=A_{kj}$. Use the shared quantity

$$P=(x+Z)(y+z)-zZ.$$

Its second product is already available. The contributions to entries $ij,ik,jk$ are respectively $P-x(y+z)$, $P-y(x+Z)$ and $A_{ji}y$. They equal $yZ,xz,A_{ji}y$. Absorb the two subtractions into the corresponding linear forms $L$. The resulting count is $n+2\binom n2+2\binom n3$.

If $A$ is symmetric, let $s=(-1)^i$ using zero-based indices. Replace $P$ by

$$P_s=(x+z)(sy+z)-z^2.$$

The contributions to $ij,ik,jk$ are $sP_s-x(y+sz)$, $P_s-sy(x+z)$ and $sP_s-z(y+sx)$. They equal $yz,xz,xy$. The third subtraction also fits in an edge form. The alternating sign keeps the coefficient of $z^2$ on output $jk$ in $\{-1,0,1\}$ as $i$ varies. All other corrections at a fixed edge involve distinct variables or distinct precomputed squares. This gives $n+2\binom n2+\binom n3=\binom{n+2}3$ products.

For $AA^t$, group adjacent columns $x,y$. Compute $p_i=x_i(x_i-y_i)$ and $q_i=y_i(x_i+y_i)$ for every row. A diagonal entry receives $p_i+q_i$. For $i<j$ the identity

$$(x_i-y_j)(x_i-y_i+x_j+y_j)-p_i+q_j=x_ix_j+y_iy_j$$

takes one additional product. An unpaired column uses its upper outer product. The total is $\lfloor n/2\rfloor(2n+\binom n2)+(n\bmod 2)\binom{n+1}2$.

## Ordered products

For two triangular matrices of order six, the upper right $3\times3$ output block has middle indices $0,\ldots,5$. The endpoints cost six products in total. On the four internal indices, permute the modes of the length-29 $\langle3,3,4\rangle$ decomposition and reverse one outer index. The structural zeros now correspond to $V_{2,0}$ and $W_{2,3}$ in its original factors. Each is the sole support of two forms, and the four affected products are distinct. The two triangular diagonal blocks each take ten products. The resulting count is $6+25+20=51$.

A causal score block keeps $(QK^t)_{ji}$ only for $i\le j$. Its tensor is a mode permutation of the upper-triangular by general product. Indeed the latter has terms indexed by $(i,j),(j,k),(i,k)$, which become $(j,k),(i,k),(j,i)$ after cycling and transposing the triangular index. At order six the diagonal score blocks split into four length-17 calls, and the lower left block takes one permuted length-42 call. For the skew product of order six, the leading order-five product takes 48 terms. New pairs of incident edges use 65 further terms, sharing diagonal contributions.

The real-coordinate complex and quaternion products use the tensor product with Gauss's three products and the [Howell and Lafon eight products](https://arxiv.org/pdf/2101.01025#page=25), respectively. Components vary fastest, in order $1,i$ or $1,i,j,k$ with $ij=k$. Quaternion recombination uses halves. These constructions use the ordinary ternary matrix products of lengths 7, 23 and 49. No minimality over the reals is claimed.

## Pinned data and sparsification

[Structured data](https://github.com/khoruzhii/flip-cpd/tree/9eeb17f487f14103d7128cf290ae61535d8983b1/data/schemes_paper) by Khoruzhii, Gelß and Pokutta accompany their [paper](https://arxiv.org/abs/2511.10786). The snapshot retrieved at 2026-12-29T21:04:18Z has commit `9eeb17f487f14103d7128cf290ae61535d8983b1`. The six source equations and their license are in `sources/structured/`. The table compares only the specific selected files. These local reductions carry no record designation.

| Product | Terms | Source nonzeros | Final nonzeros | Final alphabet |
|---|---:|---:|---:|---|
| Causal 3 | 17 | 82 | 66 | Ternary |
| Causal 4 | 34 | 304 | 212 | Ternary |
| Causal 5 | 63 | 790 | 459 | Ternary |
| Triangular 5 | 32 | 218 | 146 | Ternary |
| Skew 4 | 20 | 295 | 266 | Dyadic |
| Skew 5 | 48 | 500 | 410 | Ternary |

The file `structured_moves.json` records the selected changes in replay order. A basis move $[a,i,j,s]$ applies a transvection with sign $s$ on index $a$. For skew products the same move applies a congruence on the left input, its inverse dual on the right input and conjugation on the output. For each flip $[a,i,j,c,d]$ the two factors on axis $a$ obey $cF_i+dF_j=0$. On the cyclically next axis, add $c$ times factor $j$ to factor $i$. On the last axis, add $d$ times factor $i$ to factor $j$. The new cross terms cancel. The skew order-four decomposition also shifts factors of two between modes within individual terms.
