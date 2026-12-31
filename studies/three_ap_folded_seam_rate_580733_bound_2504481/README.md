# A folded-seam bound for three-term progression-free sets

This study gives an exact computer-assisted lower bound for the size $r_3(N)$ of a largest subset of $\{1,\ldots,N\}$ with no nonconstant three-term arithmetic progression. For the least $C$ in $r_3(N)\ge N\,2^{-(C+o(1))\sqrt{\log_2 N}}$, the bound is $C<2.504481$. The scope is the three-term problem. Four-term progressions and Erdős problem 142 remain outside the claim.

The rate is $580733/1000000$, up by $93/10^6$ from $3629/6250$ in the prior folded-seam construction. The certified bound decreases from $2.5049$ by $0.000419$. The certificate uses 1,168 ordinary intervals, about 3.02 times fewer than the earlier 3,525. [Manuscript](MANUSCRIPT.md)

## Replay

Run from the bundle directory on Linux with Python 3.10 or later.

```sh
sha256sum -c SHA256SUMS.txt
python3 -I -B verify_bundle.py --root . --check
python3 -I -O -B verify_bundle.py --root . --check
python3 -I -B -W error verify_bundle.py --root . --check
```

The bundle runner checks eight file hashes, the receipt and both mathematical verifiers. It replays paired mutations in standard and optimised modes and tests process-group cleanup with a descendant that ignores SIGTERM. It can run from a read-only directory. The primary verifier's `--emit` option regenerates the certificate on standard output.

## Certificate and checks

- [Certificate](CERTIFICATES.json) gives the exact spline and interval margins, four enlarged contributions, three base volumes and the exponent witness.

- [Primary verifier](verify_folded_seam.py) integrates successive spline primitives and checks finite carry exclusion over two odd-radix grids.

- [Independent oracle](independent_oracle.py) integrates the folded rows over rational polygons, checks all ordinary margins and replays the seam with nonzero inherited state in five-coordinate blocks.

- [Mutation harness](mutate_folded_seam.py) pairs each mathematical edit with the original check and tests that an arbitrary crash receives no credit.

- [Bundle receipt](BUNDLE_RECEIPT.json) records the replay outputs and counts. [Hash manifest](SHA256SUMS.txt)
