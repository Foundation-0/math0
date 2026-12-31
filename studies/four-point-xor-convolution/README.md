# Four-point XOR convolution in eight products and nineteen additions

For a four-vector of weights `b`, the matrix with entries `B[k,i] = b[k XOR i]` has four free parameters. Its product with `a` is the four-point XOR convolution. The circuit here works over every commutative ring, including the integers and the field of two elements.

**Eight products are necessary over both of those rings. At eight products, nineteen additions or subtractions are necessary and sufficient** when the circuit forms the two sets of input combinations separately, multiplies pairs, then combines the products linearly. Wires, copies and signs are free. The result concerns this structured matrix, with no claim for a general matrix product.

The [proof and scope](FINDINGS.md) explain why the lower bound survives reduction modulo two. The [measurement report](REPORT.md) compares five implementations and gives the packing and quantisation results.

## Reproduce the results

Run these commands from the directory containing this file.

```sh
sha256sum -c SHA256SUMS
./verify.sh --fast
./verify.sh
```

The fast run regenerates the search results, factors, ternary schedules and rational certificates, and compares them byte for byte. The full run also builds the proof and replays it from a fresh environment. Use `./verify.sh --bench` to repeat the full run with timings. Each run creates a temporary directory here and removes it on exit.

Use Linux, Bash, a C++20 compiler with 128-bit integer support, Python 3.10 or newer and the standard library. The full check uses Lean 4.37.1, Lake, a user systemd session with memory controls, and the checker installed under `$HOME/.local/bin`. The proof imports only `Init`. No external theorem library or accelerator is needed.

## Inspect the evidence

| File | Contents |
|---|---|
| [U](certificates/U.txt), [V](certificates/V.txt), [W](certificates/W.txt) | Signed integer factors, each with four rows and eight columns in product order |
| [Astra.lean](lean/Astra.lean) | Evaluator, gate counts, identity for all inputs, Walsh identity, fixed-factor lower bound and rational axis inequality |
| [Exact search](src/exact.cpp) | Rank exclusion, enumeration of all minimum-rank schemes, addition costs and integer lift |
| [Flip walk](src/flip.cpp) | Reproducible independent search from a nine-product circuit |
| [Integer oracle](src/oracle_int.py) and [rational oracle](src/oracle_fraction.py) | Independent expansions of the 64 tensor entries |
| [Bridge](src/bridge.py) | Comparison of the Lean instructions, factor entries and binary masks |
| [Linear search](src/linear.cpp) and [weight schedules](certificates/ternary.json) | Exact small linear circuits for fixed ternary weights |
| [Rational bounds](certificates/duals.json) | Polynomial coefficients, codewords, covering intervals and denominators |
| [Run logs](logs/) | Counts, timings, proof dependencies and negative controls |

The verification script disables accelerator visibility. The search and benchmark each run on one CPU thread. The proof runner uses a single Lean worker under a 345 MiB memory limit. It compares private copies of the installed `Init` data with the originals before replay so the operating system can reclaim the mapped file pages within that limit.
