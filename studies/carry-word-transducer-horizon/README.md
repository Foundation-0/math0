# The carry-word horizon

This Lean study proves how many steps every non-constant binary word needs to reach a common cycle under the carry-word map. At 131 bits, all such words reach the cycle within 135 steps. The word representing 2 first reaches it on step 135.

## The map

Rotate the n-bit word x one bit to the right to obtain r. In the following formula, `^` denotes a power and `xor` acts on corresponding bits.

```text
c = floor((x xor r xor (x + r + 1)) / 2)
F(n, x) = (x + (r xor c)) mod 2^n
```

Keep the overflow bit of `x + r + 1` until after the division by two. The theorem `arithmetic_step` proves that a scan with three states gives the same result. The scan reads bits from least to most significant. Its middle state always emits a one. The other states copy the bit being read.

## First entry into the cycle

The words 0 and `2^n - 1` stay fixed. For every width `n >= 3`, the theorem `exact_horizon` gives the least time H(n) by which all other words have reached the cycle. It is the larger of the two first entry times below.

| Starting value | Steps to first entry |
| --- | --- |
| `2^(n-1) - 1` | `2 * floor(n / 2)` |
| `2` | `n - 3 + floor(log2(n - 3))` |

At width 3, Lean takes the integer logarithm of zero to be zero, so H(3) is 2. The theorem `crossover` shows that 2 takes longer at odd widths from 11 onwards and at every width from 19 onwards.

## Reproduce the checks

Run these commands from this directory with Lean 4.37.1 and Python 3.9 or later. The Lean file imports only `Init`. The following plain commands do not require a resource guard.

```bash
set -eu
sha256sum -c SHA256SUMS.txt
ISODIR=$(mktemp -d /tmp/lean_carry_iso.XXXXXX)
trap 'rm -rf "$ISODIR"' EXIT
lean -DwarningAsError=true -o "$ISODIR/CarryWordTransducerHorizon.olean" CarryWordTransducerHorizon.lean
LEAN_PATH="$ISODIR" leanchecker --fresh CarryWordTransducerHorizon
python3 -I -B verify_carry_horizon.py > "$ISODIR/default"
python3 -I -O -B verify_carry_horizon.py > "$ISODIR/optimised"
python3 -I -B -W error verify_carry_horizon.py > "$ISODIR/warnings"
cmp "$ISODIR/default" "$ISODIR/optimised"
cmp "$ISODIR/default" "$ISODIR/warnings"
cat "$ISODIR/default"
```

A local `host_resource_guard.py`, if available, can optionally wrap the two Lean commands. It is not included in the repository and is not required for the direct replay.

The verifier checks every word at widths 3 to 16. It follows both starting values at 144 widths up to 4099 bits. It also uses a binary decision diagram to track sets of words at widths 3, 11 and 19. The optional `--obdd` flag extends this last check to selected widths up to 131 bits.
