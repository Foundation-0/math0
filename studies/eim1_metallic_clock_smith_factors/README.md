# Greedy metallic clock

The greedy metallic clock multiplies a point in $[0,1)$ by $\beta$ and keeps the fractional part, where $\beta^2=m\beta+1$ and $m$ is a positive integer. This bundle gives a self-contained derivation of the periodic domain on the quadratic denominator lattice and a unique purely periodic representative per residue class. It identifies the greedy fixed set with the already established torus return kernel. It includes two exact Python verifiers for readers who want to replay the counts.

There are $q^2$ periodic points in $q^{-1}\mathbb Z[\beta]\cap[0,1)$. The points that return after $n$ steps number $\gcd(q,\delta_1)\gcd(q,\delta_2)$, where $\delta_1,\delta_2$ are the two diagonal entries obtained by Smith reduction of the return matrix. [Manuscript](MANUSCRIPT.md). The two Smith factors and torus grid count are reused from [golden-return-grids, Theorem 1](https://github.com/Foundation-0/math0/blob/3f7be5a3eba6655e9cc560b4da05e2cf33c0263f/studies/golden-return-grids/FINDINGS.md), [its greedy-return report](https://github.com/Foundation-0/math0/blob/3f7be5a3eba6655e9cc560b4da05e2cf33c0263f/studies/golden-return-grids/REPORT.md), and the [Lean rational period law](https://github.com/Foundation-0/math0/blob/3f7be5a3eba6655e9cc560b4da05e2cf33c0263f/studies/eim1-exact-certificates/lean/Eim1Cert/PeriodLaw.lean). The rational period law is likewise prior work; the extension relative to those repository studies is the full quadratic lattice and unique periodic representatives. No external priority for the natural-extension domain or Smith factors is claimed.

## Replay

Run from the bundle directory with Python 3.10 or newer on a POSIX platform; the runner checks both. It refuses a root path with any symlinked component, so unpack the bundle in a real directory instead of reaching it through a symlinked home or temp path.

The default mode checks the files and writes its result to standard output. The sealed receipt records the SHA-256 of that output.

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --check
sha256sum -c SHA256SUMS.txt
```

The runner replays under isolated Python, isolated optimized Python, and isolated Python with warnings treated as errors. It requires identical output and empty stderr across those modes. To refresh the certificate, receipt, and manifest after editing the sources, run the same command with `--write`.

Exit codes: 0 for a pass, 2 for a mathematical or bundle rejection, 3 for a certificate rejection, 4 for an environment refusal such as an old Python or a refused path, and 1 for any other failure, including an uncaught exception.

| File | Contents |
|:--|:--|
| `verify_eim1_smith.py` | Direct orbit iteration, explicit inverse checks, and the Smith count formula |
| `independent_oracle.py` | Separate quadratic order, shear enumeration, cycle lengths, and integer matrix reduction |
| `mutate_eim1_smith.py` | Paired source changes, certificate changes, and exception controls |
| `verify_bundle.py` | File inventory, binary manifest, exact arithmetic scan, and replay checks |
| `CERTIFICATES.json` | Cycle histograms and return counts by parameter |
| `BUNDLE_RECEIPT.json` | Check totals, file inventory, and replay digest |
| `SHA256SUMS.txt` | Byte digests for the eight other files |

The `eim1` prefix in `verify_eim1_smith.py` and `mutate_eim1_smith.py` is the label of the study series this bundle belongs to. It appears only in those two public file names.

The exact arithmetic scan is a lint over the Python sources. It rejects float and complex literals, true division, powers without a literal nonnegative integer exponent, inexact numeric names, dynamic evaluation calls such as `eval` and `getattr`, and dunder attribute access. The `exec` and `compile` calls that the mutation runner needs to load mutated sources are the one exception.

The source mutation tests replay the mathematical checks on a smaller parameter grid before either program reads a certificate. A mutation counts as rejected only when the program names a failed mathematical check.

The sealed receipt lists the check names that rejected the mutants. The exception controls run inside the same replay and require the runner to classify each injected exception as a crash.
