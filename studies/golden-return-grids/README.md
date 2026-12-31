# Two readings of a periodic point

Can two consecutive readings of $23x+31y$ identify a point on the torus? For the map $(x,y)\mapsto(x+y,x)$, the answer depends on the return time. This package gives the exact count, the closest indistinguishable pair and proofs for a family of integer matrices.

All coordinates and readings are taken modulo one. A return at time $n$ includes points whose least period divides $n$. Each possible pair of readings on this set represents exactly

$$
5^{[4\mid n]}\,229^{[114\mid n]}
$$

points, where a true condition contributes exponent one. At time 4 all five points give the same readings. At time 24 there are 103,680 points and 20,736 distinct pairs of readings.

[Findings](FINDINGS.md) derives the formula and the shortest distances. The [verification report](REPORT.md) separates the formal results from the arguments about real numbers. The [proof](lean/Golden.lean) uses only `Init`.

## Reproduce the checks

From this directory, check the source hashes and build with Lean 4.37.1. The build prints the axiom dependencies of all 93 theorems.

```sh
set -eu
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 LEAN_NUM_THREADS=1
sha256sum -c SHA256SUMS
(
  cd lean
  lake build --wfail
  LEAN_PATH="$PWD/.lake/build/lib/lean" "$HOME/.local/bin/leanchecker" --fresh -v Golden
)
```

The two Python programs use the standard library. Each writes 3,844 rows to standard output. This loop checks the same digest in all three modes without keeping the rows.

```bash
set -euo pipefail
digest=8da16d9c5bbd994e262ed70d5bab9e17650192b24ae53476fc0a4462ab490a91
for file in oracles/matrix.py oracles/quadratic.py; do
  for flags in '-I -B' '-I -O -B' '-I -B -W error'; do
    python3 $flags "$file" | sha256sum -c <(printf '%s  -\n' "$digest")
  done
done
```

The shell example for the oracles uses Bash. The proof checker replays the imported library as well as the project. Its memory use depends on how the host accounts for shared library pages.
