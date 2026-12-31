# Strong edge colouring in double covers of complete bipartite graphs

A double cover of $K_{p,q}$ has strong chromatic index $pq$ exactly when its normalized binary sign matrix has rank at most one. At higher rank, each edge-disjoint diagonal triple saves one colour, though the resulting bound need not be tight. The examples include a $K_{5,5}$ cover with six packed triples and a verified 19-colour construction.

The [manuscript](MANUSCRIPT.md) gives the proofs, the parity test for a witness, and the explicit packings. The exhaustive verification covers 597 normalized matrices, including all 512 of size $4\times4$, and eight structured examples. The two verifiers use integer arithmetic and distinct algorithms for rank, induced matchings, packing, and colouring validation.

## Reproduce the verification

Run with Python 3.10 or later from this directory.

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --check
sha256sum -c SHA256SUMS.txt
```

The default check is read-only. It checks the flat file inventory and binary manifest, scans every Python source for inexact arithmetic, then replays the mathematical checks and mutation audit in isolated, optimized, and warnings-as-errors modes. The three replays must produce identical bytes.

Use `--root DIRECTORY` to select a bundle directory. The root and its path components must be regular directories, and the temporary-directory environment must point outside the bundle.

## Files

| File | Purpose |
| --- | --- |
| `verify_ore_strong.py` | Gaussian elimination, parity witnesses, explicit colourings, direct adjacency checks |
| `independent_oracle.py` | Row-span enumeration, line graph square, clique search, independent packing and certificate checks |
| `mutate_ore_strong.py` | Paired source mutations, certificate mutations, injected exception controls |
| `verify_bundle.py` | Inventory, exactness scan, mode parity, receipt and manifest |
| `CERTIFICATES.json` | Matrices, ranks, packing witnesses and colour tables |
| `BUNDLE_RECEIPT.json` | Replay counts and the rejection reason for each mutation |
| `SHA256SUMS.txt` | SHA-256 digests of the other eight files |

The certificate orders lift colours by row, column, and left sheet, with the sheet varying fastest. Each exhaustive record gives a maximum diagonal packing. Each structured record gives the packing used for its specified bound. The matching maximum is recorded at rank at most one.

`python3 -I -B verify_bundle.py --write` recomputes and seals the generated files. The primary verifier also has a standalone `--write` for refreshing the certificate during development. Use the master runner to reseal the receipt and manifest after that refresh.
