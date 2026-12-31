# Exact fast matrix multiplication over the rationals

This study ships 43 explicit formulas for rectangular matrix multiplication. Each one multiplies two matrices with fewer scalar products than the best published formula for its shape, and each is stored as sparse exact coefficients over the rationals or the integers. `verify_fmm.py` checks every file exhaustively with the Python standard library on one CPU.

The largest saving is the format <9,13,16>, where the published best is 1,167 products. Two certificates beat it: 1,143 products over the rationals and 1,164 over the integers.

## Certificates for <9,13,16>

| File | Coefficients | Products | Shared additions | Published best | Saved |
|---|---|---:|---:|---:|---:|
| `schemes/9x13x16_r1143.json.gz` | 0, ±1, ±1/2 | 1,143 | 8,059 | 1,167 | 24 |
| `schemes/9x13x16_r1164.json.gz` | 0, ±1 | 1,164 | 6,305 | 1,167 | 3 |

The published best is the Lille table entry for [9x13x16](https://fmm.univ-lille.fr/9x13x16.html). Shared additions count scalar additions after common sums in the input forms are computed once and reused; the schedules that achieve these counts are in `circuits/`.

## All 43 certificates across 32 formats

One row per file in `schemes/`. The published best is the prior bound for that field in `results/bounds.csv`, and saved is the difference. Seventeen files improve the rational bound and 27 improve the integer bound; the ternary file for <7,11,16> improves both, so 44 field improvements come from 43 distinct files across 32 formats.

| File | Format | Field | Products | Published best | Saved |
|---|---|---|---:|---:|---:|
| `10x13x16_r1296.json.gz` | 10×13×16 | rational | 1,296 | 1309 | 13 |
| `10x13x16_r1315.json.gz` | 10×13×16 | integer | 1,315 | 1320 | 5 |
| `10x16x16_r1558.json.gz` | 10×16×16 | rational | 1,558 | 1560 | 2 |
| `11x11x16_r1211.json.gz` | 11×11×16 | rational | 1,211 | 1224 | 13 |
| `11x11x16_r1222.json.gz` | 11×11×16 | integer | 1,222 | 1230 | 8 |
| `11x12x13_r1089.json.gz` | 11×12×13 | integer | 1,089 | 1102 | 13 |
| `11x13x13_r1194.json.gz` | 11×13×13 | rational | 1,194 | 1195 | 1 |
| `11x13x13_r1198.json.gz` | 11×13×13 | integer | 1,198 | 1200 | 2 |
| `11x13x14_r1286.json.gz` | 11×13×14 | integer | 1,286 | 1292 | 6 |
| `11x13x15_r1351.json.gz` | 11×13×15 | integer | 1,351 | 1362 | 11 |
| `11x13x16_r1415.json.gz` | 11×13×16 | rational | 1,415 | 1441 | 26 |
| `11x13x16_r1426.json.gz` | 11×13×16 | integer | 1,426 | 1441 | 15 |
| `11x14x16_r1531.json.gz` | 11×14×16 | integer | 1,531 | 1540 | 9 |
| `11x15x15_r1543.json.gz` | 11×15×15 | integer | 1,543 | 1547 | 4 |
| `11x16x16_r1698.json.gz` | 11×16×16 | rational | 1,698 | 1714 | 16 |
| `11x16x16_r1721.json.gz` | 11×16×16 | integer | 1,721 | 1740 | 19 |
| `12x13x13_r1278.json.gz` | 12×13×13 | integer | 1,278 | 1298 | 20 |
| `12x13x16_r1500.json.gz` | 12×13×16 | rational | 1,500 | 1509 | 9 |
| `12x13x16_r1512.json.gz` | 12×13×16 | integer | 1,512 | 1516 | 4 |
| `12x14x16_r1615.json.gz` | 12×14×16 | rational | 1,615 | 1616 | 1 |
| `12x14x16_r1628.json.gz` | 12×14×16 | integer | 1,628 | 1641 | 13 |
| `12x15x16_r1724.json.gz` | 12×15×16 | rational | 1,724 | 1725 | 1 |
| `13x13x13_r1405.json.gz` | 13×13×13 | integer | 1,405 | 1426 | 21 |
| `13x13x14_r1507.json.gz` | 13×13×14 | integer | 1,507 | 1511 | 4 |
| `13x13x15_r1584.json.gz` | 13×13×15 | integer | 1,584 | 1591 | 7 |
| `13x13x16_r1669.json.gz` | 13×13×16 | rational | 1,669 | 1693 | 24 |
| `13x13x16_r1674.json.gz` | 13×13×16 | integer | 1,674 | 1709 | 35 |
| `13x14x16_r1791.json.gz` | 13×14×16 | rational | 1,791 | 1796 | 5 |
| `13x14x16_r1797.json.gz` | 13×14×16 | integer | 1,797 | 1805 | 8 |
| `14x14x16_r1931.json.gz` | 14×14×16 | integer | 1,931 | 1939 | 8 |
| `14x15x16_r2027.json.gz` | 14×15×16 | integer | 2,027 | 2030 | 3 |
| `6x13x13_r672.json.gz` | 6×13×13 | rational | 672 | 678 | 6 |
| `6x13x13_r678.json.gz` | 6×13×13 | integer | 678 | 682 | 4 |
| `7x11x16_r816.json.gz` | 7×11×16 | rational and integer (ternary) | 816 | 818 | 2 |
| `7x16x16_r1149.json.gz` | 7×16×16 | integer | 1,149 | 1158 | 9 |
| `8x11x11_r645.json.gz` | 8×11×11 | integer | 645 | 646 | 1 |
| `9x10x16_r914.json.gz` | 9×10×16 | rational | 914 | 916 | 2 |
| `9x11x16_r981.json.gz` | 9×11×16 | rational | 981 | 987 | 6 |
| `9x13x13_r984.json.gz` | 9×13×13 | integer | 984 | 986 | 2 |
| `9x13x15_r1098.json.gz` | 9×13×15 | rational | 1,098 | 1099 | 1 |
| `9x13x16_r1143.json.gz` | 9×13×16 | rational | 1,143 | 1167 | 24 |
| `9x13x16_r1164.json.gz` | 9×13×16 | integer | 1,164 | 1167 | 3 |
| `9x14x16_r1251.json.gz` | 9×14×16 | integer | 1,251 | 1256 | 5 |

Six rational files (9x10x16, 9x11x16, 9x13x15, 9x13x16, 10x13x16, 11x13x16) use a CRT-assisted construction: a 40-product formula over the ring Q[x,y]/(x^2-1, y^2-1), evaluated at four sign pairs.

One more file, `schemes/13x16x16_r1999.json.gz`, is a control. A later public formula for that format uses 1,984 products, so this certificate is valid but not an improvement; it is excluded from every count above.

## Verification

Run these commands from this directory:

```sh
export CUDA_VISIBLE_DEVICES=""
python3 -I -B verify_fmm.py
python3 -I -O -B verify_fmm.py
python3 -I -B -W error verify_fmm.py
```

All three runs print byte-identical output, ending with:

```text
PASS sha256=44 schemes=44 exhaustive_entries=228417504 packed_checks=44 corruptions_rejected_by_both=660
```

Each file is checked twice by independent exact methods. The first clears denominators and compares every entry of the multiplication tensor with the identity: 228,417,504 entries across the 44 files. The second packs one axis into powers of two and proves each residual digit vanishes.

Every file also faces 15 algebraic corruptions, such as a removed product, a flipped sign or a dropped denominator, and both methods reject all 660 of 660. No probabilistic test and no bare assertion is used.

`sha256sum -c SHA256SUMS` checks every file in this directory, and `schemes/SHA256SUMS` pins the certificates.

## Prior-art audit

Published baselines were fetched on 29 December 2026 from the Lille tables and seven public catalogues. `literature/pins.json` records each source URL with its SHA-256 digest, and `literature/observations.csv`, `literature/ranks.csv` and `literature/search_receipt.json` keep the per-source minima and the search coverage.

Recursive composition was recomputed independently: every split of one axis and every Kronecker product of smaller formats through dimension 16 was costed, and none of the 43 winning counts is reachable that way. `results/bounds.csv` is the per-format ledger over Q, Z, F2 and C.

## Files

| Path | Contents |
|---|---|
| `verify_fmm.py` | Standalone exhaustive verifier, standard library only. |
| `construct.py` | The script that built the certificates from pinned seed formulas. The seed archive is not included, so this file documents the construction rather than rerunning it. |
| `schemes/` | The 44 certificate files and their `SHA256SUMS`. |
| `circuits/` | Shared-addition schedules for the two <9,13,16> certificates. |
| `results/bounds.csv` | Per-format ledger of published, closed and new bounds. |
| `literature/` | Pinned prior-art receipts. |
| `SHA256SUMS` | Digests of every file in this directory. |

## Scope

These are constructive upper bounds on scalar product counts. No matching lower bound is claimed, no priority over simultaneous unpublished work is asserted, and no hardware speedup is measured.
