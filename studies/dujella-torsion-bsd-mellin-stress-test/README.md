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

- [Bundled numerical extraction](data/) holds torsquad_parsed.json; [data source pins](DATA_SOURCES.json) identify the four external HTML inputs by URL and hash. [Paper source pins](PAPER_SOURCES.json) record the two external TeX files without redistributing them.

## Reproduce

Use Python 3.11 or newer with the standard library. The tested interpreter was Python 3.14.8. No package installation or GPU is needed. Obtain the four exact source HTML files privately from the pinned source URLs before the replay (the currently hosted versions may differ). No network is used by the verifiers. Both scripts run in a single process. The receipt pins all five numerical inputs; only the parsed numerical extraction is distributed. The four source pages must be supplied locally via DUJELLA_SOURCE_DIR; the arithmetic replays offline with these bytes. The optional paper-label test is not part of the arithmetic receipt.

|Directory|Files|
|---|---|
|data/dujella|torsquad_parsed.json|
|DUJELLA_SOURCE_DIR (local, not tracked)|icarm_curve_5641.html, torsquad.html, tors.html, rankhist.html|


Paper 3 and Paper 6 are pinned by URL and SHA-256 in PAPER_SOURCES.json (OpenAI, December 25 2026 release commit 5fb5af031f96140e0879663415a68e2969072960). If you have obtained those papers directly and saved them with the filenames in that manifest, run `python3 -I -B check_paper_sources.py LOCAL_TEX_DIRECTORY`. The optional test checks hashes and label presence only. The companion [Math0 #369 audit](https://github.com/Foundation-0/math0/pull/369) is referenced rather than copied; no claim of byte-identical versions. Source HTML is locally supplied, with ICARM and Dujella attribution and per-file source hashes.

From this directory run the following Bash commands. A successful comparison prints no differences.

```bash
set -eu
export CUDA_VISIBLE_DEVICES=""
export DUJELLA_SOURCE_DIR=/path/to/private/source-files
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

All six original runs emitted identical arithmetic output and 13 rejected controls per run; the updated receipt separates external paper pins from actual numerical inputs. The manifest covers all package files except itself. The original commit contains deleted source copies; use squash merge only to avoid importing those historical blobs into main.

For optional kernel replay use Lean 4.37.1. This checks the arithmetic implication only.

```bash
export LEAN_NUM_THREADS=2
out=$(mktemp -d)
lean -o "$out/SquareGate.olean" SquareGate.lean
LEAN_PATH="$out" leanchecker --fresh -v SquareGate
```

The report credits the original researchers and ICARM, supported by NSF Grant DMS 2425401.
