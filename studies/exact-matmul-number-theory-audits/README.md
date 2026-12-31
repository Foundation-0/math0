# Exact matrix schemes and number-theory audits

This study records independent finite checks and source inspections. The exact numerical results are not runtime benchmarks, formal Lean proof replays, or new proofs of GRH or Collatz convergence.

- **Exact finite verification:** 1,245 matrix multiplication schemes satisfy the Brent identities; 25 selected schemes also pass a separate rational contraction and 60 altered inputs are rejected by both. The 29 eligible Pareto schemes and aggregate statistics are in [matmul_summary.json](matmul_summary.json). The exponent ranking uses floating-point logarithms; tensor identities, growth and dominance comparisons are exact.
- **Exact finite verification:** the rational Collatz probe brackets logarithms with rigorous series tails and identifies the row-2 and next intermediate fractions. It does not verify the rotating-cut grid, the lower-range computation, or the existence of a cycle.
- **Exact finite verification:** a separate integer program verifies the published K64 starter produces 63 perfect matchings, 2,016 distinct edges and 1,953 Hamiltonian unions. This is a check of the finite construction, not a Lean replay or independent verification of the automorphism claims.
- **Source-inspected; full Lean replay OPEN:** the selected GRH frame and Bessel-shell definitions and the Collatz implication have been read at the cited snapshots. Neither the full dependency closure nor the claimed formal proofs were locally built. Practical matrix runtime and stability are **OPEN**.

[Details, proof, sources and scope](REPORT.md) · [Verification receipt](VERIFICATION.md)

## Reproduce

The Collatz and K64 verifiers use the Python standard library:

```sh
python3 -I -B collatz_probe.py
python3 -I -B verify_k64.py
```

Run from this directory. Matrix verification requires Python 3, NumPy and SciPy. Obtain the externally published corpus (CC BY 4.0) without including it in this repository:

```sh
git clone https://github.com/aviv-stack/matmul-explicit-schemes.git corpus
git -C corpus checkout 8fdaf94097014a4a09d933d3b27cc5d7c6c72627
MATMUL_CORPUS="$PWD/corpus" python3 -I -B verify_matmul.py --workers 4 --output result.json
```

The source snapshot has 1,245 `r*/*.json` files. Its expected SHA-256 fingerprint is `4ed3afccd39142894770badb91f63ee2ca558412f73d68488b0e5f36901e0b28`: sort the relative POSIX paths lexicographically, and for each feed the UTF-8 path, a NUL byte, and the 32 raw bytes of its content SHA-256 into a cumulative SHA-256. Check the fingerprint before treating a reproduction as the same corpus. The verifier does not download data and emits a checkpoint before the independent checks; only the final JSON with `reference_checks_complete: true` certifies completion. A full run may take substantial CPU time and memory. `--limit 60` is only a partial sample, not a full-corpus result.

For mode parity repeat with `-I -O -B` and `-I -B -W error`, using separate output names, then compare SHA-256 hashes. The output includes the complete set of per-scheme records; the committed summary contains only the frontier and compact aggregate evidence. The verifier sets its temporary directory to its own directory for worker processes.

- **Exact finite verification:** [Budnitz adjacency Schur complement](budnitz/README.md): five rational examples and the Haynsworth inertia identity; unchanged Laplacian Kron semantics fail for the example.
- **Exact and symbolic verification:** [DAZE mathematical audit](daze/README.md): implication counterexample, distinct moment laws and transforms, and catenoid curvature. Private source audit, Lean replay and operator closure are **OPEN**.

Run `python3 -I -B budnitz/test_budnitz_inertia_exact.py` and `python3 -I -B daze/verify_w17d_daze_12_19.py` from this directory. The latter requires SymPy and mpmath.
