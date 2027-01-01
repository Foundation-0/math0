# Bordered group cores for BH(15, 12) and BH(17, 12)

A Butson matrix $BH(N,12)$ has entries among the twelfth roots of unity. This study excludes bordered group cores over every group of order 14 or 16 at $N=15$ and $N=17$. A bordered group core fills the block inside a border of ones by reading a single row of roots of unity through the group law.

The abelian exclusions at matrix orders 15 and 17 were already established in [Math0 #491, bordered abelian-core search](https://github.com/Foundation-0/math0/blob/40a10548c18cd642cb32278be8815a2fcca40434/studies/butson-bh12-abelian-cores/README.md). They are replicated here; the increment relative to that study is coverage of the dihedral group of order 14 and the nine nonabelian isomorphism classes of order 16. Neither study rules out all Butson matrices of these orders. Global priority is not asserted.

The result concerns matrices with that form only; the general existence of $BH(15,12)$ and $BH(17,12)$ is untouched. See [the proof](MANUSCRIPT.md).

The **primary verifier** ([source](verify_butson_nonabelian.py)) packs the four integer coefficients of a cyclotomic number into one integer. The **independent oracle** ([source](independent_oracle.py)) computes with four separate coefficients. Each reconstructs the search and the group census from scratch, shares no code or helper modules with the other, and checks the same certificate.

| Matrix order | Abelian half | Ordered halves | Automorphisms squaring to the identity | Candidate pairs | Hits |
| ---: | :--- | ---: | ---: | ---: | ---: |
| 7 | $C_3$ | 78 | 2 | 4 | 4 |
| 15 | $C_7$ | 282,240 | 2 | 0 | 0 |
| 17 | $C_8$ | 2,657,032 | 4 | 624 | 0 |
| 17 | $C_4 \times C_2$ | 2,657,032 | 6 | 832 | 0 |
| 17 | $C_2^3$ | 2,657,032 | 22 | 2,688 | 0 |

Both engines check all 14 isomorphism classes of order 16, both classes of order 14, and a full $7\times7$ Butson matrix. A hit is a candidate pair with a choice of action and coset representative square that passes every coefficient check.

## Replay

Run from the bundle directory with a writable temporary directory outside it.

```sh
export PYTHONDONTWRITEBYTECODE=1 TMPDIR=/dev/shm
python3 -I -B verify_bundle.py --root . --check
python3 -I -O -B verify_bundle.py --root . --check
python3 -I -B -W error verify_bundle.py --root . --check
```

Tested on Python 3.14 under Linux. The source scanner requires Python 3.10 or later, because it inspects `match` statement syntax nodes. The commands use /dev/shm, which is Linux-specific, and a symlinked temporary directory is rejected by design.

The bundle verifier checks the eight file digests, replays both engines in standard and optimised modes, and runs the paired mutation suite. It also tests altered certificates, runtime crashes at both stages, and the input guards. Exit codes 10, 11, 12 and 13 designate mathematical rejection, certificate rejection, guard rejection and timeout, respectively.

The [certificate](CERTIFICATES.json) records half compositions, actions and fixed points, group coverage and the witness. The [runtime receipt](BUNDLE_RECEIPT.json) records measured nanoseconds and the counts observed during sealing. The [manifest](SHA256SUMS.txt) binds the eight other files. To regenerate the receipt and manifest after editing the bundle, use `--seal` in place of `--check`.
