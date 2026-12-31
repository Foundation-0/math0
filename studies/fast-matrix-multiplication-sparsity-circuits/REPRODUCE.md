# Checking the certificates

## Offline verification

Run [check_release.sh](check_release.sh) at the release root to verify the checksums, compare three byte-identical receipts and compile the proof. Only the standard library is needed for the isolated arithmetic checks. Each run of [run_r4_all.py](run_r4_all.py) reads the manifest, the pinned extracts and the certificate files. Its output should match `R4.txt` byte for byte.

For one scheme, pass a path such as `results/schemes/short_2x6x8.json` to `verify_fmm_schemes_exact.py`. Without arguments it checks all scheme files. The independent verifier imports no generating or search modules. The proof source uses version 4.37.1. A manifest protects against accidental changes given a trusted copy of the digest list.

## File conventions

* Every file in `results/schemes` includes dimensions, domain, number of terms, support, height, circuit costs, dense factors and three ordered linear circuits. `rank` records the exhibited length. The domains F2 and F3 use canonical binary and balanced ternary representatives. ZT denotes integer equality using ternary factors. Q accepts reduced fractions written as strings. Height is the maximum absolute numerator or positive denominator among individual reduced coefficients.
* Each term is an array of left, right and output vectors in row-major order. The output order is that of the product, including for imported decompositions whose third factor was originally stored transposed. For a direct sum the coordinates of the second problem follow those of the first in all three modes. See [structured products](STRUCTURED.md) for packed conventions.
* Wire numbers begin at zero. The first two stages read the respective inputs and output the forms listed in the terms. The last stage reads one scalar product per term and reconstructs the result. A gate `[a,i,b,j]` appends $a x_i + b x_j$ to the wire list. An output `[a,i]` reads $a x_i$. The key `g` gives gates and `o` gives outputs. Free operations are copying, zero and signs. The field `scales` counts edges whose coefficient has magnitude other than zero or one. The two input encoders are costed separately even on quadratic problems.
* The verifier clears a common denominator per mode, expands all terms, subtracts the independent target and checks every residual. The mutation tests cache evaluated output coefficients to check single-entry edits efficiently. They also exercise whole records and directly rerun tensor expansion on damaged inputs. A sign reversal in characteristic two has no effect and is excluded.
* The inventory distinguishes `sparse_` support candidates, `cse_` imported addition programs, `short_` shorter programs, `q_` rational results, `prior_` support baselines and `walk_` field-search outputs. A baseline's locally synthesized circuit need not be the published addition program. Read [the comparison list](results/improvements.csv) for the specific metric on each N1 claim.

## Search replay

The optional `replay.py` downloads the pinned inputs into `.work/`, checks source hashes and rebuilds the search outputs in place. Use a fresh copy with about 5 GB of free space and a C++17 compiler. This step is unnecessary for offline verification. It can overwrite generated files. Search tie breaking can depend on the implementation of the standard random distributions. The distributed certificates are independent of machine speed and search reproducibility.

The recorded search ran 140 and 1,900 restarts per primary starting file, followed by 1,400 restarts per distinct public seed cost. The `source` key of each improved ternary scheme ends in its integer seed. The [field search](search/README.md) records separate per-walk budgets, and [the circuit search](cse_search/exchange.py) pins each input program by content digest. The signed support search uses annealing for acceptance. The certificate checks use exact arithmetic throughout.

To refresh the read-only lower-bound extract from the original file, pass its path as the sole argument to `references.py` after fetching the pinned inputs. This regenerates the comparison extracts in the release directory. It reads only the complex ordinary-rank rows for the 35 formats from the supplied table. The archived digest identifies the source used here.
