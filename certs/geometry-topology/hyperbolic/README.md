# hyperbolic-certs

A ten-node Coxeter diagram with three arms of lengths 1, 2 and 6 has a
negative final Gram pivot of $-1/84$. Delete the tip of its longest arm and
the pivot is exactly zero. That zero puts a vertex at infinity and still
leaves a finite-volume simplex in hyperbolic nine-space.

This repository reconstructs the simplex census from the angle labels,
checks integral reflection chambers in dimensions 2–9, and verifies the
two-tetrahedron gluing of the figure-eight knot complement. Python and C11
read the same [133 records](data/catalog.txt). Each computes the arithmetic,
diagram classes, reflection words and cusp equations independently.
All geometric decisions use integers and rational tuples.

## Run locally

Use Python 3.10 or later and a C11 compiler with signed `__int128` and
checked arithmetic builtins. The full test command also uses Make,
address and undefined-behaviour sanitizers, and `sha256sum` on Linux.
No package installation, network connection or accelerator is needed.

```sh
make
python3 -I -B run.py < data/catalog.txt
build/hyperbolic_cert < data/catalog.txt
python3 -I -B run.py --generate | cmp - data/catalog.txt
make check
python3 -I -B tests/benchmark.py
```

To compile the native verifier alone, keep the local headers beside the
source. There is one translation unit and no extra library to link.

```sh
cc -std=c11 -O3 -Wall -Wextra -Werror csrc/hyperbolic_cert.c -o /tmp/hyperbolic_cert
/tmp/hyperbolic_cert < data/catalog.txt
```

Each of the following [individual claims](FORMAT.md) should print `1`.
The first two have the same rank and differ in a single order. They
give spherical and affine Gram matrices. The last two check a cusped
simplex with three ideal vertices and the compact $(2,3,7)$ triangle.

```sh
python3 -I -B run.py --batch <<'END'
G 3 3 0 0 2 3 5
G 3 2 0 1 2 3 6
S 3 2 1 0 2 7 0 0 0
T 2 3 7 1
END
build/hyperbolic_cert --batch < data/controls.txt
```

## Results

| Hyperbolic dimension | Compact | Cusped, finite volume |
|---:|---:|---:|
| 2 | 24 | 20 |
| 3 | 9 | 23 |
| 4 | 5 | 9 |
| 5 | 0 | 12 |
| 6 | 0 | 3 |
| 7 | 0 | 4 |
| 8 | 0 | 4 |
| 9 | 0 | 3 |
| 10 | 0 | 0 |
| **Total in the alphabet** | **38** | **78** |

The totals count unlabelled diagrams on orders $2,3,4,5,6,\infty$.
There are infinitely many hyperbolic triangle groups. The angle-sum
test covers them all. In higher dimensions the three-node deletion test
excludes every larger order, so the table from dimension 3 onwards is
unrestricted. The [simplex proof](SIMPLEX.md) includes the argument for
arbitrarily high ranks, beyond the last enumerated row. The sharp
dimension bounds are 4 for compact simplices and 9 for finite volume.

* The 116 simplex diagrams have 521 vertex links, of which 136 are
  affine. The 1,098 pairs of simple reflections have orders
  $2,3,4,5,6,\infty$ with multiplicities $626,284,79,43,39,27$.
  The three nine-dimensional representatives have one, two and three
  ideal vertices respectively when sorted by cusp count.
* The [Vinberg calculation](VINBERG.md) certifies eight closed chambers
  for $I_{n,1}$, with 43 finite vertices, 9 ideal vertices and 164
  reflection pairs. Removing the last wall in each dimension gives an
  explicit open patch at infinity. These are infinite-volume examples
  for the punctured wall lists. They do not decide reflectivity at 20.
* The [figure-eight calculation](IDEAL.md) checks the face identifications,
  two degree-six edge cycles of winding one and all five generating
  cusp loops for two shapes $(1+\sqrt{-3})/2$. The translation lattice
  is $\mathbb Z+2\sqrt{-3}\,\mathbb Z$. An incomplete pair over
  $\mathbb Q(\sqrt{-7})$ closes both edges but dilates a cusp loop by 2.
  The classical bundle description identifies the underlying manifold.

[Why the bounds differ](WHY_ANALYSIS.md) explains the scope of the
certificates, the larger general-polytope bounds and the novelty labels.
The mathematics is classical. The contribution here is the reproducible
verification and the tests separating local equations from global closure.

## Reproduction and falsification

`make check` rebuilds missing executables, regenerates the catalogue and
[115 controls](data/controls.txt), and compares replay bytes in fresh
directories under four isolated Python modes. It reverses the node order,
transports each ideal-vertex mask and reverses the record order. The C
verifiers independently exhaust the diagram classes and reproduce the
same vertex and parent counts. Removing required evidence fails.

The gate requires rejection of **588 distinct invalid records** in
[27 categories](tests/cases.py) and a changed verdict for **135 separate
source mutations** in [both implementations](tests/source.py). Each
source edit has a discriminating record. Guard removals must wrongly
accept a negative control. Computation faults must reject a positive
one. Compilation failures, crashes and sanitizer diagnostics fail the
suite. These are measured results for the specified mutation sets only.

`tests/benchmark.py` times the entire catalogue check, including startup
and enumeration, over three interleaved runs per executable. Timing stays
outside the deterministic transcript. [MIT licence](LICENSE).
