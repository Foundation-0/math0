# Skew majority and signed Tribonacci

These Lean proofs show when two sign rules repeat. A graph can take time to settle into a cycle of 8 or 16 steps. The signed recurrence repeats from the start for every odd order of at least 3.

## Why an eight-step spin cycle can take sixteen steps

Give each vertex of a finite, non-empty graph a spin of +1 or -1. The weights satisfy `B[i,j] = -B[j,i]`. Every row of `B` must give a non-zero sum against every spin vector. Both proofs work over a linearly ordered commutative ring, such as the integers.

Update all spins at once to the signs of `B x`. Reverse the sign of an edge weight if both new spins are negative. Once the energy stops increasing, each vertex repeats `+ + - + + - - -` from some point in that pattern.

Two vertices whose starting points differ by two steps in either direction are negative together just once per cycle. An edge between them changes sign after eight steps and returns after sixteen. All other pairs are negative together an even number of times. So `Skew.universal` gives least period 16 if any non-zero edge joins vertices two steps apart, and 8 otherwise.

Skew symmetry matters. The matrix with first row `(0, 2, -1)` and successive rows shifted one place to the right has no ties. It fixes the state with all spins positive (`Skew.directedFixed`).

## Why the initial history returns

For odd `d >= 3`, take the alternating sum of the last `d` values, starting with the newest. Keep the sum if the newest value is positive and negate it otherwise, including at zero. Drop the oldest value and append the result.

Set `n = d + 1`. Prepending the alternating sum to the history in chronological order gives a list with alternating sum zero. If all entries are positive, the list rotates. Otherwise the cyclic equations `z[i] = a[i] - 2 max(z[i-1], 0)` determine unique coordinates for the list `a`. Each step rotates their absolute values (`Signed.magnitudeRotation`).

There are at most `n * 2^n` choices of rotation and signs. Since each step is reversible, a repeated history gives a return to the initial one. `Signed.periodic` proves the same upper bound on the least period.

At order 3, writing the newest value first, `(-1, -1, -1)` has least period 9. Changing the newest value to zero gives `(0, -1, -1)` of least period 16. In the second case the linear maps along the cycle compose to a matrix different from the identity (`Signed.wall`).

## Reproduce the checks

Run from this directory with Lean 4.37.1 and Python 3.10 or later. The proof imports only `Init`. The verifier uses the Python standard library.

```sh
sha256sum -c SHA256SUMS.txt
python3 -I -B verify_skew_tribonacci.py
python3 -I -O -B verify_skew_tribonacci.py
python3 -I -B -W error verify_skew_tribonacci.py
```

Build and replay directly (the guard is not needed):

```sh
export LEAN_PATH="$(mktemp -d)"
module=SkewMajoritySignedTribonacci
lean -DwarningAsError=true -o "$LEAN_PATH/$module.olean" "$module.lean"
leanchecker --fresh "$module"
```

Alternatively, if the local resource guard is available, set `GUARD` to its path and run the following. The guard is not included in this repository.

```sh
export LEAN_PATH="$(mktemp -d)"
module=SkewMajoritySignedTribonacci
guarded_lean() {
  ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1 python3 -I -B "$GUARD" --pool lean --exec -- "$@"
}
guarded_lean lean -DwarningAsError=true -o "$LEAN_PATH/$module.olean" "$module.lean"
guarded_lean leanchecker --fresh "$module"
```
