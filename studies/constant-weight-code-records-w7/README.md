# Seven lower bounds for binary codes of weight seven

These files give coding theorists explicit codes of lengths 37 through 43. Each word has seven ones. Every two words differ in at least eight positions. The [findings](FINDINGS.md) give the sizes. The [report](REPORT.md) explains the search and the quantization experiment.

## Check the files

Each line of `data/codeN.txt` is one binary word of length N. The rightmost digit is coordinate zero. The seed in `data/seeds` uses hexadecimal with the same convention. All commands below start in the package directory.

```bash
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 LEAN_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
sha256sum -c SHA256SUMS
bash scripts/verify.sh
python3 -I -B -W error scripts/prior.py
```

The two Python checks use only the standard library. Each counts every unordered pair in three interpreter modes and compares its histogram with `data/distances.txt`. The script regenerates the Lean declarations in memory and compares them with the checked source. It also tests both verifiers on six kinds of damaged input.

The prior comparison works offline. Adding `--live` to `prior.py` fetches the public page and checks the seven linked entries. A changed page hash prints a notice. A missing or changed lower bound stops the check.

## Check the proof

Use Lean 4.37.1 and the matching checker. The following commands build a temporary copy so the package stays clean.

```bash
(
  set -eu
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  cp -R lean "$tmp/"
  cd "$tmp/lean"
  lean --version
  lake build
  lake env "$HOME/.local/bin/leanchecker" --fresh Records
)
```

The single module imports `Init`. Each theorem names a specific function from word indices to binary vectors. The proof includes an actual pair at distance eight. The build prints the axiom dependencies of all seven theorems.

## Replay the construction

```bash
bash scripts/replay.sh --explore
```

The script compiles C++20 with `-O3 -march=native`. It reconstructs the words from the public seed in a temporary directory and compares the seven files byte for byte. The optional exploration also checks the cyclic search and the changes in length against `data/neighbours.csv`.

## Repeat the numerical experiment

Only the following commands need NumPy. The reference run used Python 3.13.18 and NumPy 2.5.5. Compare the output with `data/distortion.csv` and `data/control.csv`. Floating point libraries can differ in the last digits.

```bash
python3 -I -B -W error scripts/quantize.py
python3 -I -B -W error scripts/control.py
```
