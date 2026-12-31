# Rectangular quantum codes and a check of the Budnitz archive

Two presentations of **[[6660,740,25]]** at check weight six score 69.44444. At weight eight, **[[6448,1616,26]]** scores 169.41935. In each case the score is the number of encoded qubits times the squared distance, divided by the physical length. The two presentations differ under row and column permutations.

| Question | Where to look |
|---|---|
| Which changes raised the distances? | [Construction, proofs and table of 21 cases](QLDPC_RECTANGULAR_BREAKTHROUGH.md) |
| What are the exact parameters and degrees? | [One row per file](results/codes.csv) |
| What are the actual checks and logical operators? | [17 stored sparse matrices and witnesses](data/codes/) plus four reproducibly generated product codes |
| How did the original examples perform? | [Ranks, degrees and exact scores](results/replay.jsonl) and [distance searches](results/distance.txt) |
| Which results from the archive were checked independently? | [Five audits and six applications](BUDNITZ_PORTAL_AUDIT.md) |
| Where is each mathematical statement? | [Catalogue](data/portal/catalog.jsonl) and [public link ledger](data/portal/links.jsonl) |

The [archive](https://jacobbudnitz.com/mathematics) has 626 listings. The catalogue gives claims, operations, verification labels, formulas and exact source ranges. Retrieving the full wording of a range requires the original source. All five construction checks use the numerical data in this package. For example, the covering array check tests 435,969,758 required words.

The strongest connection to the code search comes from counting differences. Equal counts guarantee even overlaps in a pair of circulant matrices. They leave open the minimum weight of a logical operator. The [transfer checks](results/portal_maps.json) give two codes with identical row Gram matrices and ranks whose distances are two and eight.

## Replaying the calculations

Run the [replay script](reproduce.sh) from this directory. It verifies SHA256SUMS first and uses a temporary directory beside the package. For quick, schema and full modes, it copies the tracked package into scratch, regenerates the four large product JSON files from data/products.json and results/layers.txt, compares the regenerated transcript and verifies the original byte hashes in GENERATED_SHA256SUMS before running any consumers. Formal-only mode does not require regeneration. The tracked checkout is unchanged. The calculations run on the CPU. No downloads are needed with the dependencies installed.

| Invocation | Work performed |
|---|---|
| `./reproduce.sh quick` | Check the archive, regenerate all codes in memory, compare witnesses, repeat the parameter searches and run mutation tests. |
| `./reproduce.sh formal` | Build all four modules with warnings treated as errors and check each in a fresh process. |
| `./reproduce.sh` | Run the quick checks, exhaustive exclusions, classical enumerations and formal checks. Allow time for billions of search nodes. |
| `./reproduce.sh schema` | Compare validation of all 21 files with the [expected schema results](results/schema.txt). |

The numerical checks require Python 3.10 or later, a C++17 compiler with libstdc++ and an x86 processor with POPCNT. The script assumes a Unix shell and standard file utilities. The formal checks require Lean 4.37.1 and the matching fresh checker at the location specified in the script. The separate schema check requires the Python package `jsonschema` with draft 2020-12 support.

The thirteen input specifications, the 23-term construction and the starting distance algorithm came from supplied research material. The [Python implementation](src/python/replay.py) reconstructs the matrices and performs binary elimination independently of the [C++ search](src/cpp/distance.cpp). The search adapts the supplied verifier. The small-instance tests use direct subset enumeration.

The [formal proofs](lean/) import only `Init`. They establish the pairing theorem, its two symbolic specialisations, the weight-six obstruction and concrete witness pairs for all 21 files. The [95 theorem declarations](results/lean.txt) include private and repeated helper results. Minimum distances also require the computational exclusions and the arguments in the construction report.

## Size limits

The [published schema](data/code.schema.json) permits at most 1,000 qubits and 10,000 rows per sector. Only [the 990-qubit code](data/codes/990-110-22.json) validates against it. The other 20 files use the same version 0.8 fields and exceed the length limit. The four cyclic products also exceed the row limits.

The 21-file population consists of 17 tracked JSON files and four generated files. To expand in a disposable copy, run `python3 -I -B src/python/products.py --write` and `sha256sum -c GENERATED_SHA256SUMS`; the normal replay automatically does this in scratch. Each file gives zero-based supports in `checks.X` and `checks.Z` and a logical witness in each part of `distance`. The suffix `-b` marks the second period-185 presentation. The confidence field reports local calculations. No file was submitted. The [source schema](https://github.com/unitaryfoundation/qldpc-challenge/blob/main/schema/code.schema.json) and its [licence](data/schema-LICENSE) are included unchanged.
