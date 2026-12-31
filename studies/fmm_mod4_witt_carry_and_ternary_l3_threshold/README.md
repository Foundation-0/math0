# Witt carry and mod-four tensor lifts

This study proves all-length mod-four liftability for binary two-by-two matrix multiplication and gives explicit dual obstructions for the supplied 47- and 96-product AlphaTensor schemes. It also proves $13\le L_3^*\le32$ for ternary zero-target cancellations.

| Result | Verified scope |
|---|---|
| Two-by-two multiplication | 671,469 representatives in the detector cover and all 36 unordered seven-product schemes |
| Larger multiplication schemes | Both fail fixed-target, full mode-gauge and independent coefficient sign tests. Both lift with free standard terms. |
| Three-by-three flips | The Laderman vertex and a complete 384-vertex component lift modulo four. |
| Ternary cancellations | Eight exhaustive pair-space rows, including 55,050 rank-eight systems. Two modes bounded by 3 and 4 suffice for liftability at every length. |
| Binary order seven | A minimum of 28 for free orbits. With fixed terms and all three spans moving, the same minimum uses the earlier binary length-15 exclusion identified in the proof. |

The manuscript gives the proofs, the scope of each enumeration and the raw factor tables. The certificate contains exact integer carries and dual masks. The receipt records the measured seal run.

```sh
sha256sum -c SHA256SUMS.txt
TMPDIR=/dev/shm PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --root . --check
```

The bundle runs on Linux with Python 3.11 or newer and uses the standard library. For a standalone mathematical replay, run `python3 -I -B verify_witt_fmm_bridge.py` or `python3 -I -B independent_oracle.py` from the bundle directory. Use `--seal` in place of `--check` to regenerate the certificate, receipt and manifest after editing.
