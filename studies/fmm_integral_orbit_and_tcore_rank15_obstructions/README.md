# Exact tensor obstructions in 4 × 4 matrix multiplication

This study gives two bounds for a fixed matrix multiplication formula and its remainder tensor. The manuscript includes the full numerical data and the proofs. Two Python programs independently recompute the complete numerical certificates from the manuscript tables.

| Result | Scope |
|---|---|
| At most 12 simultaneously integral terms in a mixed set | The rational change-of-basis orbit of the displayed 48-term formula. A mixed set uses labels from both the original integral and fractional terms. |
| Tensor rank at least 15 | The 8 × 8 × 8 remainder core over $\mathbb F_2$ and $\mathbb Z$, and its 16 × 16 × 16 ambient remainder. The short proof excludes rank 14. |

The trace tests admit eight mixed label sets of size 12. Attainment by a rational change of basis remains unresolved here. The core proof reaches the lower bound 15 through elementary checks on binary contractions. A separate rank-17 search lies outside this replay.

## Replay

Run from the bundle directory with Python 3.10 or newer. The programs use the standard library. Scratch files are created outside the bundle.

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --check
sha256sum -c SHA256SUMS.txt
```

The bundle check compares the independently derived results, runs 14 paired source changes (28 mutants) and tests 14 altered certificates against both programs. It also checks 24 deliberate crashes and 68 path, manifest and source-code cases. Both programs use integer arithmetic. The source scanner checks all four Python entrypoints.

Each command below emits the computed mathematics without reading the stored certificate. Add `--part I` or `--part II` to restrict a replay.

```sh
python3 -I -B verify_fmm_obstructions.py --pure-math
python3 -I -B independent_oracle.py --pure-math
```

| File | Contents |
|---|---|
| [MANUSCRIPT.md](MANUSCRIPT.md) | Definitions, proofs, numerical tables and source attribution |
| [verify_fmm_obstructions.py](verify_fmm_obstructions.py) | Dense integer trace products, subset branching and packed binary elimination |
| [independent_oracle.py](independent_oracle.py) | Sparse trace sums, subset enumeration and affine binary systems |
| [mutate_fmm_obstructions.py](mutate_fmm_obstructions.py) | Paired mathematical changes, certificate changes and crash controls |
| [verify_bundle.py](verify_bundle.py) | Manifest, receipt, source scan and live guard checks |
| [CERTIFICATES.json](CERTIFICATES.json) | Computed trace counts, subset profiles and binary factor filters |
| [BUNDLE_RECEIPT.json](BUNDLE_RECEIPT.json) | Replay counts and expected standard output digest |
| [SHA256SUMS.txt](SHA256SUMS.txt) | SHA-256 digests of the other eight files |
