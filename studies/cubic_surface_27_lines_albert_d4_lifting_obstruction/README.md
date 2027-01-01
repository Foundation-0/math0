# The 27 lines, the Albert cubic, and a Weyl lifting obstruction

This study follows the 27 lines of a smooth cubic surface into the 45 terms of the split Albert norm. It gives exact certificates for why the six simple Weyl reflections admit signed involutions individually but cannot act together by signed permutations preserving the cubic norm.

The **primary verifier** builds the Picard lattice and the cubic from Zorn matrices. The **independent oracle** verifies the same results from a Schläfli double six and a Cayley–Dickson multiplication table. The engines share mathematical conventions and certificate labels. They import no code from one another.

| Test | Result |
| --- | --- |
| Incidence and skew graphs | 135 meeting pairs, 216 skew pairs, 45 tritangents |
| Line configurations and Weyl group | 72 sixes, 36 double sixes, 72 roots, group orders 51,840 and 25,920 |
| Cubic correspondence | 45 tritangents map bijectively to the 45 signed monomials |
| Norm group and three stabilizers | Lie dimensions 78, 52, 61, 52 for the whole group, the identity, a rank-one diagonal vector, and a rank-two diagonal vector |
| Simple reflection relations | Rank 156 versus 157 in 162 sign bits |
| Unique minimal inconsistent diagram | Nodes `(1, 2, 3, 5)` of type $D_4$, with a 16-equation XOR certificate |
| Even subgroup | Rank 129 versus 130, with a 21-equation XOR certificate |

The $D_4$ obstruction also rules out complex monomial lifts preserving the norm on those four generators. The even-subgroup result concerns signed lifts. [The manuscript](MANUSCRIPT.md) gives the equations, the torus argument, and the classical references.

## Replay

From the bundle directory, run the following with a POSIX system and Python 3.10 or later. The temporary directory may be any existing writable directory outside the bundle. On a system with `/dev/shm`, use these commands.

```sh
PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -B verify_bundle.py --root . --check
PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -O -B verify_bundle.py --root . --check
PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm python3 -I -B -W error verify_bundle.py --root . --check
```

A pass writes one stable JSON line to stdout. The check verifies the manifest, replays both exact engines in ordinary and optimized mode, and runs live fault and crash controls. It can run from a read-only copy. The exit statuses are `10 MATH-REJECT`, `11 CERT-REJECT`, `12 GUARD-REJECT`, and `13 TIMEOUT`.

To inspect an engine on its own, run it with `--root .`. Both engines accept `--math` for a replay without certificate input and `--emit` to print the certificate they independently reconstruct or directly verify.

## Files

- [Manuscript](MANUSCRIPT.md) contains the proof and the row labels for both contradictions.

- [Primary verifier](verify_cubic_albert_d4.py) and [independent oracle](independent_oracle.py) compute the mathematical results and each check [the exact certificate](CERTIFICATES.json).

- [Mutation suite](mutate_cubic_albert_d4.py) runs paired source faults, damaged certificates, and authenticated runtime crashes at both stages.

- [Bundle verifier](verify_bundle.py) runs the full replay. Use `--seal` in place of `--check` to measure a fresh run and refresh the two seal files.

- [Runtime receipt](BUNDLE_RECEIPT.json) records counts and elapsed integer nanoseconds from the seal run. [The SHA-256 manifest](SHA256SUMS.txt) binds the other eight files. Replays compare the counts and validate the form of the stored timing data.
