# tropical-certs

Exact rational certificates for cycle means, tropical determinants, Newton
subdivisions and planar ReLU networks. Python constructs witnesses. A separate
C11 program checks the same records using overflow-checked `__int128` arithmetic.
Neither implementation uses floating-point tolerances or an optimization library.

A certificate contains the instance and its proof. A verifier checks their
mathematical consistency. To bind a proof to a particular problem, also compare
its instance prefix with the intended input.

## Run

Use Python 3.10 or newer, Make and a C11 compiler with signed `__int128` and
checked arithmetic builtins. The verification suite uses Linux, address and
undefined-behavior sanitizers, and `sha256sum`. No package installation is needed.

```sh
make
printf '%s\n' 'GRAPH max 2 2 0 1 3 1 0 1' | python3 -I -B cert.py prove
printf '%s\n' 'ASSIGN 2 3 1 0 2' | python3 -I -B cert.py prove | build/tropical_cert
python3 -I -O -B cert.py verify < examples/mixed.cert
cat examples/*.cert | build/tropical_cert --batch
make check
make replay
make bench
```

The first graph has a cycle of weight 4 and length 2. The potential
$(1,0)$ makes both edge inequalities tight at $\lambda=2$. Repeating the
cycle makes the max-plus star diverge. The assignment has value 5,
runner-up value 1 and gap 4.

Each verifier prints `OK` or `REJECT` and exits with status 0 or 1.
The default accepts exactly one complete record. In `--batch` mode each line
gets its own verdict and any rejection makes the process exit unsuccessfully.
See [the format](FORMAT.md) for all four instance grammars, bounds and
witness fields.

## Python API

```python
from fractions import Fraction as Q
from tropical import encode, prove, verify
from tropical.opt import assignment, spectral, verify_bound
from tropical.geometry import newton, relu

edges = [(0, 1, Q(1, 3)), (1, 0, Q(2, 3))]
verify_bound(2, edges, "max", Q(1, 2), [0, 1], [0, Q(1, 6)])
verify(encode(spectral(2, edges, "min")))
verify(encode(assignment([[3, 1], [0, 2]])))
verify(encode(newton([(0, 0, 0), (1, 0, 0), (0, 1, Q(1, 2))])))
verify(encode(relu([(1, 0, 0, 1), (-1, 0, 0, -1)])))
proof = prove("ASSIGN 2 3 1 0 2\n")
```

The constructors take integers and `Fraction` values and return token lists.
`prove` takes the exact prefix on one line and returns a checked proof.
`verify` raises `ValueError` on malformed or false evidence. `verify_bound` checks
just the finite cycle and potential in $O(n+|E|)$ time, one inequality per edge.
It never calls the optimizer.

## Reproducible examples

| Included proof | Certified result |
| --- | --- |
| [Zero mean](examples/period-six.cert) | Five critical arcs, periods 2 and 3, cyclicity 6. The tight bridge $1\to2$ is transient. $A^*_{05}=23/14$. |
| [Min-plus](examples/shortest.cert) | Minimum mean $1/6$, shortest distance $d_{21}=61/42$. |
| [Positive](examples/positive.cert) and [negative](examples/negative.cert) | The cycle $(0,1,2)$ has mean $19/18$ or $-19/18$ under sign reversal. Each refutes a finite star in the indicated convention. |
| [Unique](examples/unique.cert) | Permutation $(1,0,2)$ attains $83/12$. The identity is second at $27/4$, giving gap $1/6$. |
| [Singular](examples/singular.cert) | Changing $M_{01}$ from $8/3$ to $5/2$ makes the same two permutations tie at $27/4$. |
| [Grid](examples/grid.cert) | Eight unimodular triangles give eight dual vertices and eight bounded dual edges. |
| [Cayley lift](examples/mixed.cert) | Three unit tetrahedra, one mixed edge pair and a three-vertex dual path. |
| [Coarse](examples/coarse.cert) and [index six](examples/index-six.cert) | A four-way tie with an unmarked interior exponent, and a triangle of normalized area 6. |
| [Tangents](examples/tangents.cert) and [coincident lines](examples/coincident.cert) | The same per-unit parameter norms give **37 versus 2** maximal open affine regions. |
| [Cancellation](examples/canceled.cert) | $\max(0,x)-\max(0,-x)=x$ has one region, even though the activation pattern changes. |

### Equal norms, different arrangements

For $k=0,\ldots,7$, let $w_k=2$ for even $k$ and $-1$ for odd $k$.
Every bias is $-1$. Take the input normal

$$
p(t)=\left(\frac{1-t^2}{1+t^2},\frac{2t}{1+t^2}\right).
$$

Use $t=k$ in one network and $t=0$ throughout the other. Every normal
has squared length 1. Both flattened parameter vectors have squared norm
$8+8+4(4+1)=36$. The first family consists of eight distinct tangents to
the unit circle. No two are parallel, since the normals are distinct and
none are antipodal. At a point $(x,y)$, the tangent equation
$(-x-1)t^2+2yt+(x-1)=0$ has at most two roots. Thus the line arrangement
attains $1+8+\binom82=37$. In the second network the output is
$4\max(0,x-1)$, with a single bend. Both proofs list a strict rational
interior point and the affine formula for each region.

## Scope and checks

* Graphs may be disconnected. The extremal cycle mean is the spectral
  radius in the chosen convention. A potential is a subeigenvector.
  Equality in every row need not hold on a reducible graph.
* Assignment matrices are finite and square. The second score is over
  permutations distinct from the selected one, allowing ties.
* Newton supports span dimension 2 or 3. The dual graph records bounded
  edges between vertices. A two-color Cayley lift encodes mixed planar
  cells. Region counting covers scalar sums of planar hinges.
* Python computes with arbitrary-precision rationals. The interchange format
  bounds individual fields. C rejects any unrepresentable intermediate
  even if the final answer would fit. Parity measurements concern the tested
  corpus within the shared arithmetic domain.
* `make check` checks the manifest, runs exhaustive and seeded small-instance
  oracles in four isolated interpreter modes, compares both C builds and
  exercises real implementation and data mutations. `make replay` rebuilds
  in three different temporary directories from manifest files alone.
  `make bench` measures complete verification batches, including startup and I/O.
  See [verification details](VERIFICATION.md).

[Why the proofs work](WHY_ANALYSIS.md) explains the mathematical connections,
their limits and the distinction between classical results and the software
contribution. Released under the [MIT license](LICENSE).
