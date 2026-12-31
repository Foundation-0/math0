# How small can the square be?

Given counts of labelled cells, this proof gives the smallest square in which each row and column contains at most one distinct label. Empty cells can go anywhere. The test sharpens the grid construction in the entropy argument of Paper 7.

For counts $n_1,\ldots,n_k$ the minimum side is

$$
s_{\min}=\left\lceil\frac{\sum_i\lceil 2\sqrt{n_i}\rceil}{2}\right\rceil.
$$

For example, two labels with two cells each fit on side three. Reserving a separate square for each would require side four.

```text
A A .
. . B
. . B
```

The [findings](FINDINGS.md) give the sharp probability threshold and the first case where adding digits helps. The [report](REPORT.md) gives the proof, source lines and scope. The universal theorem is `BlockSquare.fits_iff` in the [Lean source](lean/BlockSquare.lean).

## Verification

Run `./replay.sh` from the unpacked directory. It needs Bash, GNU coreutils and findutils, Python 3.10 or newer, Lean 4.37.1 with Lake, and the matching `leanchecker` at `$HOME/.local/bin/leanchecker`. The project imports only `Init` and has no package dependencies.

The script checks the inventory, compares six Python runs byte for byte against a saved result and builds in a temporary directory. It verifies the axiom output for all 84 named theorems and runs a fresh kernel replay. The final inventory check covers every shipped file except the checksum list itself.
