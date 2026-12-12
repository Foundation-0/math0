# Spectral graph and expander certificates

This repository certifies the spectra, mixing bounds and minimum conductance
of 22 finite regular graphs. The certificate arithmetic uses integers and
rational numbers. Floating point appears only in the drift experiments and
benchmark timings.

[Results by graph](RESULTS.md) · [Proofs](PROOFS.md) · [Native kernels](native/README.md) · [Orthogonality loss](DRIFT.md)

## Reproduce

Run on Linux with Python 3.10 or later, Make, `sha256sum`, `cmp` and a C11
compiler with x86 target attributes and address and undefined behavior
sanitizers. Python uses only the standard library.

```sh
make check
```

This command sets `OMP_NUM_THREADS=1`, checks [SHA256SUMS](SHA256SUMS),
regenerates the fixtures for comparison and runs the Python checks with
`-I -B`, `-I -O -B` and `-I -B -W error`. It builds and tests the release
and sanitized C executables and prints a single-thread benchmark. Dispatch
uses scalar code plus each supported AVX2 and AVX-512F implementation.
The output lists the engines actually tested.

| Target | Action |
| --- | --- |
| `make python` | Check the stored data, mathematical certificates and Python mutations |
| `make native` | Compare dense and CSR kernels with an independent edge traversal |
| `make sanitize` | Repeat native verification under ASan and UBSan |
| `make bench` | Report median timings and speedups over scalar |
| `make regenerate` | Replace data, results table and checksums |
| `make clean` | Remove build products |

## Results

* **18 graphs satisfy the Ramanujan bound.** Four have integer vectors
  perpendicular to the trivial modes whose Rayleigh quotients violate it.
* **22 minimum cuts** satisfy both Cheeger–Buser inequalities. Six use
  structural proofs and 16 use exhaustive searches up to complementation.
* **Every subset pair** satisfies the mixing inequality by a centered
  operator certificate. The checker also evaluates 3,655,294 extremal
  discrepancies, 11 equalities and four violations of the tighter Ramanujan
  envelope. For orders up to 17 the extremal search covers all pairs.
* **176 even moments** and 176 shifted moments verify the finite walk
  inequalities behind the Alon–Boppana lower bound.
* **132 lazy steps** satisfy rational squared-distance bounds. On a separate
  graph with second eigenvalue 14, both binary32 and binary64 iterations
  yield a Rayleigh quotient above 15.999 after 460 products. Exact deflation
  recovers 14.

| Obstruction | Degree | Rayleigh quotient | Squared quotient | Bound |
| --- | ---: | ---: | ---: | ---: |
| Two disjoint copies of $K_5$ | 4 | 4 | 16 | 12 |
| Two copies of $K_6$ joined by an edge switch | 5 | 13/3 | 169/9 | 16 |
| Circulant on 48 vertices with steps ±1 and ±2 | 4 | 7/2 | 49/4 | 12 |
| Hypercube $Q_7$ | 7 | 5 | 25 | 24 |

For a connected bipartite graph the Ramanujan test excludes both $d$ and
$-d$. The mixing norm retains $-d$. The nontrivial radius of $Q_d$ is
$d-2$ for $d\ge2$, so $Q_4,Q_5,Q_6$ pass and the first failure is $Q_7$.
A disconnected graph retains any extra copy of $d$.

## Independent checks

[generate.py](generate.py) constructs the graphs and computes characteristic
polynomials by walk counts and Newton's identities. [verify.py](verify.py)
shares no code with the generator. It checks every edge, recomputes each
determinant by bordering principal minors, verifies moments by sums of
squares and certifies algebraic comparisons with integer Sturm signs.
It checks 791 polynomial cases and rejects 150 graph and fixture mutations.
[drift.py](drift.py) checks both floating-point trajectories against
integer rounding and rejects 24 mutations.

Each line of [graphs.jsonl](data/graphs.jsonl) contains a graph name,
zero-based sorted adjacency rows, descending monic coefficients, the
traces at powers 2 through 16 in steps of two, a minimizing cut, an
optional obstruction vector, optional mixing pairs and the scaled lazy
states from time 0 through 6. Empty arrays mark absent witnesses.
[drift.jsonl](data/drift.jsonl) stores final dyadic states and quotients.

The C verifier consumes [kernels.txt](data/kernels.txt). With all three
engines enabled it compares 1,609,074 signed 64-bit values byte for byte
and rejects 104 injected faults and malformed inputs. Timings depend on
the machine and current load.

Licensed under [Apache-2.0](LICENSE).
