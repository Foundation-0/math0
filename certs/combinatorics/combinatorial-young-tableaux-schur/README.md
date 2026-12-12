# Young tableaux and Schur certificates

This repository checks the hook-length formula, permutation RSK, Greene's theorem, Kostka support and the Jacobi–Trudi identity on explicit finite domains. Python uses arbitrary-precision integers for every identity. A C11 engine checks batches of diagrams and fillings with scalar, AVX2 and AVX-512F implementations.

## Run the checks

```sh
make check
```

Use Linux, Python 3.10 or later with the standard library, GNU Make, `sha256sum`, `cmp` and a C11 compiler with target attributes, AddressSanitizer and UndefinedBehaviorSanitizer. The rounding examples assume IEEE binary64 with round-to-nearest. The checks run offline with `OMP_NUM_THREADS=1`.

The build verifies the manifest and compares every JSONL byte with a fresh computation. It compares the output of three isolated Python runs, including optimization and warnings as errors. It also runs native exhaustive tests, fault injections, sanitizer builds and benchmarks. A failed check stops the build.

| Command | Purpose |
| --- | --- |
| `python3 -I -B verify.py` | Replay the integer certificates and Python mutation tests |
| `make python` | Run all three modes and compare each supported native backend with Python |
| `make native sanitize` | Run the independent C tests in optimized and sanitized builds |
| `make bench` | Measure median CPU time per case and speedup over scalar |
| `make regenerate` | Rewrite the six datasets and `SHA256SUMS` |
| `make clean` | Remove compiled files and captured output |

## Coverage

| File under `data/` | Domain | Checked result |
| --- | --- | --- |
| `hooks.jsonl` | All 271 partitions of sizes 1–12 | Hook quotients, 189,079 distinct standard fillings, branching counts and conjugate dimensions agree |
| `totals.jsonl` | Each size 1–12 | The squared dimensions sum to the factorial and the dimensions sum to the involution count |
| `rsk.jsonl` | All 5,913 permutations of sizes 1–7 | Full pair image, inverse, inversion symmetry, 351 diagonal pairs, LIS, LDS and 80,638 Greene maxima |
| `kostka.jsonl` | All 209 ordered pairs of partitions of equal size through 6 | 117 positive counts with witnesses and 92 zeros with deficient prefixes |
| `schur.jsonl` | 44 shapes through size 7 at 72 integer points each | 3,168 Bareiss determinants agree with sums of 186,329 tableau monomials |
| `binary64.jsonl` | Six shapes of sizes 23–172 | Three fractional answers, one wrong integral answer and two overflow cases |

At size six, `(3,3)` cannot realize content `(4,1,1)` because the first row has room for only three ones. In the reverse direction the first two rows hold five boxes and would need six. Both Kostka numbers vanish.

The [proofs and certificate conventions](PROOFS.md) describe the independent counting algorithms, the bit masks for optimal subsequences, the constructive dominance argument and the scope of the polynomial checks.

## Native verification

[The batch interface](native/check.h) packs position `p` of case `i` at `p * count + i`. At runtime the engine checks CPU support and runs every available backend. The baseline build requires no vector instruction set. Scalar code handles incomplete vectors.

* Dominance checks signed 64-bit prefixes, equal totals and partition order. Negative parts and overflowing prefixes fail.
* The hook kernel checks the conjugate diagram and a signed 64-bit product for 1–20 cells. This bound keeps every product at most `20!`.
* Both label widths check positive entries, weak rows and strict columns. Standard mode additionally requires the labels to be a permutation of `1..n`.

The independent native sweep covers 2,713 hook products through size 20, 12,647 ordered dominance pairs through size 12, 84,503 permutation fillings and 10,227 three-letter fillings per width. Python also sends each backend the hook and Kostka records, both tableaux from each RSK pair and all positive Kostka witnesses.

Each benchmark reports the median of seven samples of 64 calls on 4,093 cases. The diagram batches use size 12. The filling batches use shape `(5,4,2,1)` with every fourth final cell corrupted. Speedups depend on the host and workload.

## License

[Apache License 2.0](LICENSE)
