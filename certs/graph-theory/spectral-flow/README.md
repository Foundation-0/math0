# spectral-flow-certs

The seven-vertex torus has every possible edge. A random walk on it therefore
has the same transport curvature and spectral gap as a walk on $K_7$. Yet
each torus edge belongs to two faces, whereas filling every triangle of
$K_7$ gives five. The [torus](certs/torus.cert) has Forman curvature $-2$
and two independent harmonic one-forms. The [filled graph](certs/k7.cert)
has Forman curvature $7$.

This repository gives independently checkable finite witnesses for those
calculations and 34 more examples. Python constructs the certificates over
the rationals. A standalone C11 program checks them using integer arithmetic
with `__int128`. Neither implementation needs a numerical eigensolver, an
optimisation library or a network connection.

## Run the two verifiers

Use Python 3.10 or newer. The C build needs a C11 compiler with signed
128-bit integers and checked arithmetic builtins. From the repository root
run either verifier on the same files.

```sh
python3 -I -B verify.py certs/torus.cert certs/rp2.cert
mkdir -p build
cc -std=c11 -O3 -Wall -Wextra -Werror csrc/spectral_flow_cert.c -o build/spectral_flow_cert
build/spectral_flow_cert certs/torus.cert certs/rp2.cert
```

```text
surface 7 21 14 -2 5/6 7/6 2/3 7/6 7/6 0 1 2 1 1 2 1
surface 6 15 10 0 4/5 6/5 3/5 6/5 6/5 1 1 0 0 1 1 1
```

Graph rows give the kind, vertex, edge and triangle counts, minimum Forman,
minimum ordinary Ollivier, minimum Lin–Lu–Yau, conductance and two gap
endpoints. Surface rows append $\chi$, then the three Betti numbers over
$\mathbb Q$ and over $\mathbb F_2$. A `cells` row gives the dimensions of
three consecutive chain groups. Both programs accept `-` for standard input
and exit with status 1 for rejected evidence.

```sh
python3 -I -B verify.py
python3 -I -B verify.py --generate build/regenerated
build/spectral_flow_cert build/regenerated/*.cert
sha256sum -c SHA256SUMS
make check
make bench
```

The complete tests use Make, Linux, the address and undefined behaviour
sanitiser runtimes and `sha256sum`. The [format](FORMAT.md) specifies the
input limits and proof obligations. The [derivations](WHY_ANALYSIS.md)
explain the conventions, sharpness results and limitations.

## What the witnesses establish

All five triangulations are closed and connected. The verifiers reconstruct
the oriented boundaries, check nilpotency, and verify the three orthogonal
projectors and the full Laplacian in each degree. Each angle defect is
measured in turns for equilateral triangles.

| Surface | Vertices, edges, faces | $\beta_{\mathbb Q}$ | $\beta_{\mathbb F_2}$ | $\chi$ | Defect per vertex | Forman |
|---|---|---|---|---:|---:|---:|
| [Tetrahedron](certs/tetra.cert) | 4, 6, 4 | 1, 0, 1 | 1, 0, 1 | 2 | 1/2 | 4 |
| [Octahedron](certs/octa.cert) | 6, 12, 8 | 1, 0, 1 | 1, 0, 1 | 2 | 1/3 | 2 |
| [Icosahedron](certs/icosa.cert) | 12, 30, 20 | 1, 0, 1 | 1, 0, 1 | 2 | 1/6 | 0 |
| [Torus](certs/torus.cert) | 7, 21, 14 | 1, 2, 1 | 1, 2, 1 | 0 | 0 | −2 |
| [Projective plane](certs/rp2.cert) | 6, 15, 10 | 1, 0, 0 | 1, 1, 1 | 1 | 1/6 | 0 |

The last three rows of the projective-plane file give an integral cycle
$z$, a chain $b$ with $\partial b=2z$, and a binary cocycle pairing to
one with $z$. Together they certify an integral class of order two.

For each of 526 edges across 33 graphs the file contains two optimal
couplings and dual potentials. Write $\kappa_p=1-W_1$ for walks with
idleness $p$. The potential in the half-lazy problem also proves
$\kappa_{\rm LLY}=2\kappa_{1/2}$. **The choice of walk matters.**
Ordinary curvature vanishes on every cube. The scaled value gives equality
in the gap bound on both cubes and complete graphs.

| Graphs | $\min F$ | $\min\kappa_0$ | $\min\kappa_{\rm LLY}$ | $h$ | $\lambda_1$ or isolating interval |
|---|---:|---:|---:|---:|---:|
| $K_n$, $3\le n\le8$ | $n$ | $(n-2)/(n-1)$ | $n/(n-1)$ | $\lceil n/2\rceil/(n-1)$ | $n/(n-1)$ |
| $Q_d$, $1\le d\le4$ | $4-2d$ | $0$ | $2/d$ | $1/d$ | $2/d$ |
| [Cycle of length 16](certs/c16.cert) | 0 | 0 | 0 | 1/8 | [77/1024, 39/512] |
| [Double star](certs/double_star.cert) | −4 | −1 | −1 | 1/7 | 1/4 |
| [Petersen](certs/petersen.cert) | −2 | −1/3 | 0 | 1/3 | 2/3 |
| [Heawood](certs/heawood.cert) | −2 | −2/3 | −2/3 | 1/3 | [541/1024, 271/512] |
| [Three heptagons](certs/heptagons.cert) | −2 | −2/3 | −2/3 | 3/17 | [71/512, 143/1024] |
| [Two 8-cliques with a bridge](certs/barbell8.cert) | −12 | −3/2 | −3/2 | 1/57 | [29/1024, 15/512] |

The graph metric uses unit edges. Surface files use their listed triangles.
The other named graph examples fill all triangular cliques. The heptagons
form a finite patch of the regular $\{7,3\}$ tiling with free boundary.
Three additional files verify the weighted Bochner decomposition on a
[square](certs/square.cert), its [weighted version](certs/weighted_square.cert)
and the [faces of a solid tetrahedron](certs/weighted_solid.cert).
Nonsquare weights use exact sums of radicals with rational coefficients.

The cut searches examine 328,731 nonempty subsets, of which 189,708 have
volume at most half the total. Sturm counts at the actual rational bounds
verify $h^2/2\le\lambda_1\le 2h$ and
$\lambda_1\ge\min_e\kappa_{\rm LLY}(e)$ on every example. Cycles attain the
quadratic order of the lower estimate. Cubes attain equality in the upper
estimate. The barbell gap is the smaller root of an explicit quadratic.

## How to check the checks

| Command | Evidence |
|---|---|
| `make replay` | Four isolated Python modes, both C builds, family identities, orientation changes and three byte-for-byte regenerations in fresh directories |
| `make exhaustive` | All 771 connected labelled simple graphs with 2–5 vertices and 8,588 independent dual searches |
| `make mutations` | 323 distinct mathematical corruptions, additional invalid inputs and three valid alternate encodings or proofs |
| `make source-mutations` | 152 paired source mutations at 38 arithmetic sites in temporary copies, each tested on unchanged evidence |
| `make bench` | Median elapsed time of five fresh processes per implementation, reading the same files and comparing every result row |

Mutation tests require clean mathematical rejections. A crash, timeout,
sanitiser message or unexpected exception fails the test. The source tests
also check the complete unmodified catalogue under neutral multipliers.
The counts refer to the enumerated mutations, with no claim of complete
fault coverage.

The checkers certify the incidences in a file. A filename alone gives no
assurance of provenance. `make replay` reconstructs the named examples
from their definitions, and the manifest binds the published bytes.
All mathematical results are classical **N0**. The combined certificate
format and tests are an **N1 engineering candidate** with no priority claim.

[MIT licence](LICENSE)
