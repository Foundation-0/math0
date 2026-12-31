# Fast matrix multiplication with sparser factors and shorter addition circuits

This study adds 20 verified improvements to exact matrix multiplication schemes at a fixed multiplication count. Fourteen ternary and four rational schemes use fewer nonzeros than the pinned public tables, and two addition circuits use fewer gates while preserving every coefficient. Each claim ships with full scheme data, an independent exact verifier and a formal proof in Lean 4.

No lower multiplication rank or better asymptotic exponent was found. The 35 complex-rank intervals include nine closed endpoints.

## Contents

- [REPORT.md](REPORT.md) gives the full results, the public comparisons and the proofs.

- [REPRODUCE.md](REPRODUCE.md) explains the file formats and the offline checks. [STRUCTURED.md](STRUCTURED.md) covers the structured and quadratic products.

- [results/](results/) holds the 196 scheme certificates, the comparison tables and the exponent records. [sources/](sources/) holds the pinned public extracts used for comparison.

- [search/](search/) and [cse_search/](cse_search/) hold the search engine and circuit search sources.

- [lean/FastMatMulCert.lean](lean/FastMatMulCert.lean) is the formal certificate. It imports only `Init` and compiles with Lean 4.37.1, warnings fatal.

- [R4.txt](R4.txt) is the verification receipt and [SHA256SUMS](SHA256SUMS) lists the file digests.

## Verify offline

Run `./check_release.sh` in this directory. It checks the digests, runs the exact verifier three times under different Python flags and compares the receipts byte for byte, audits the raw search data, and compiles the Lean proof. Each run checks 196 schemes and 4,303,356 exact coefficients and rejects 2,619,812 mutations. Only Python 3, Lean 4.37.1 and standard Unix tools are needed. No network access is used.

To check one scheme, run `python3 -I -B verify_fmm_schemes_exact.py results/schemes/short_2x6x8.json`. To rebuild the Lean proof, run `lake build` in [lean/](lean/).
