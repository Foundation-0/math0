# High-rank elliptic curves and the limits of a BSD bound

The [report](DUJELLA_BSD_STRESS_TEST.md) gives two independence checks for 18 rational points on ICARM curve 5641. Its witness regulator rounds to every published digit. The same points and their conjugate differences give rank at least 36 with trivial torsion over the field obtained by adjoining the square root of −3.

The real period and height matrix have rational enclosures. At rank 18, taking absolute values term by term in the central Mellin integral already exceeds the allowance for the odd-square test on the first term. The calculation leaves the full lattice index, exact rank, leading coefficient and order of Sha open for this curve.

The record audit covers all 26 quadratic torsion types. Public point data support three rank-ten lower bounds with full 3-torsion and a separate rank-34 lower bound with root number −1. Exact 2-isogeny descents establish rational base ranks 22 and 10. The four higher quadratic bounds remain conditional.

The harvest lacks numerical definitions for three field labels and matching point lists for the Adzaga and Helm records.

## Files

- [Primary verifier](verify_dujella_bsd.py) computes rigorous integer and rational bounds.

- [Independent verifier](independent_crosscheck.py) uses separate arithmetic, a numerical height series and exact matrix tests.

- [Additional witnesses](EXTRA_WITNESSES.json) contains transformed public numerical data and checkable local and primality certificates.

- [Verification receipt](VERIFICATION_RECEIPT.json) contains all pair sums and differences, the Gram matrix, local tests, source fingerprints and rejection results.

- [SquareGate.lean](SquareGate.lean) proves the strict odd-square implication and endpoint identity.

- [Findings](FINDINGS.md) lists claims and ways to falsify them.

- [Bundled inputs](data/) holds the nine source files both verifiers read.

## Reproduce

Use Python 3.11 or newer with the standard library. The tested interpreter was Python 3.14.8. No package installation, GPU or network connection is needed. Both scripts run in a single process. The distributed receipt pins the exact source files. All nine inputs are bundled under `data/` so the study runs standalone:

|Directory|Files|
|---|---|
|data/dujella|icarm_curve_5641.html, torsquad_parsed.json, torsquad.html, tors.html, rankhist.html|
|data/whypeel_1_4|WHY_PEEL_PAPERS_1_4.md|
|data/whypeel_5_8|WHY_PEEL_PAPERS_5_8.md|
|data/dec25_tex|Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026.tex and The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026.tex|

From this directory run the following Bash commands. A successful comparison prints no differences.

```bash
set -eu
export CUDA_VISIBLE_DEVICES=""
sha256sum -c SHA256SUMS
out=$(mktemp -d)
for file in verify_dujella_bsd.py independent_crosscheck.py
do
  for flags in "-I -B" "-I -O -B" "-I -B -W error"
  do
    python3 $flags "$file" > "$out/result.json" 2> "$out/errors"
    test ! -s "$out/errors"
    cmp VERIFICATION_RECEIPT.json "$out/result.json"
  done
done
```

All six runs emitted identical bytes, empty standard error and 13 rejected controls per run. The receipt SHA-256 is `be0f38a5ed426ec74aa5ca0c01aa015605cd4a84593aa5f06d8776a4f107c1ea`. The manifest covers all package files except itself.

For optional kernel replay use Lean 4.37.1. This checks the arithmetic implication only.

```bash
export LEAN_NUM_THREADS=2
out=$(mktemp -d)
lean -o "$out/SquareGate.olean" SquareGate.lean
LEAN_PATH="$out" leanchecker --fresh -v SquareGate
```

The report credits the original researchers and ICARM, supported by NSF Grant DMS 2425401.
