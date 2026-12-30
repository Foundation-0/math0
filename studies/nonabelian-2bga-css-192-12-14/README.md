# Exact verification of a non-Abelian [[192,12,14]] CSS code

The two-block group algebra construction over `SmallGroup(96,17)` uses
`a = {0,1,15}` and `b = {0,20,85}`. It gives 192 physical qubits, 12
logical qubits and distance 14. Each check matrix has 96 rows of weight 6
and 192 columns of weight 3. The ratio `kd²/n = 49/4` exceeds the Gross
code value of 12.

The parameter point was already listed on the public qLDPC challenge board
when this study was prepared. The contribution is a reproducible verification
of this realization, including an independent distance search and Lean
certificates for the supplied matrices.

## What is checked

| Claim | Evidence |
| --- | --- |
| Group and construction | Python reconstructs the Cayley table from the GAP-numbered generators, checks the group laws and compares the rebuilt checks with the engine file. |
| CSS orthogonality and weights | Lean and Python both check the two matrices. |
| Ranks and dimension | Lean exhibits 90 independent echelon rows on each side, verifies both span inclusions and proves both kernel inclusions. Python computes both ranks as 90, giving `k = 192 − 90 − 90 = 12`. |
| Logical independence | Lean proves that every nonempty combination of the twelve logicals on either side lies outside the corresponding check row space. Each family belongs to the opposite kernel. |
| Distance | Lean verifies weight-14 X and Z logicals. Python checks the witnesses and excludes logicals of weight at most 13 on both sides by exhaustive cluster enumeration. |

The Lean results include `k ≥ 12` and `d ≤ 14`. The exhaustive lower bound
`d ≥ 14` is a Python result. [REPORT.md](REPORT.md) describes the proof,
the checks on the data, the axiom audit and the measured replay costs.

## Reproduce the checks

From the study directory, use Python 3 with the standard library and run
all three modes. Each should emit the same JSON with `ALL CHECKS PASSED`
and `floats_used` set to `false`.

```sh
set -e
sha256sum -c SHA256SUMS
python3 -I -B verify_2bga_css_codes.py
python3 -I -O -B verify_2bga_css_codes.py
python3 -I -B -W error verify_2bga_css_codes.py
```

The Lean package pins Lean 4.37.1 and uses only modules from `Init`.
The following Linux commands use the shared lock, print the certificate
axiom audit during the build and measure each fresh replay in a separate
process. They assume the Lean checker is available at the indicated path.

```sh
set -e
cd lean
lock="$HOME/.cache/aletheia-pools/lean.lock"
mkdir -p "$(dirname "$lock")"
export LEAN_NUM_THREADS=1
flock "$lock" lake build
for src in *.lean; do
  flock "$lock" python3 -I -B - "$HOME/.local/bin/leanchecker" "${src%.lean}" <<'PY'
import resource, subprocess, sys, time
checker, module = sys.argv[1:]
start = time.monotonic()
rc = subprocess.call(["lake", "env", checker, "--fresh", module])
rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
print(f"{module} rc={rc} {time.monotonic() - start:.2f} s {rss} KiB")
sys.exit(rc)
PY
done
```

`SHA256SUMS` covers the study files, including Lean sources, configuration,
manifest and toolchain pin. It excludes itself and the local `lean/.lake/`
build cache.

## Data and partial census

- `css_data/lit/` contains the group data, code files and recorded engine
  results. The verifier also checks the Gross [[144,12,12]] code and a
  [[192,16,12]] code over `SmallGroup(96,12)` as calibrations.

- `css_data/shortlist/` contains the top 20 candidates. The verifier
  recomputes their distances using `scripts/pydist.py`.

- `census_summary.json` records 289 of 525 planned groups, 45,646
  construction pairs screened and 28,990 exact distances. The best census
  value of `kd²/n` was `72/7` for [[168,12,12]]. No recorded sub-200 census
  code with `k ≥ 12` reached distance 13. The verifier rechecks the shortlist
  only. The remaining groups could yield better codes.
