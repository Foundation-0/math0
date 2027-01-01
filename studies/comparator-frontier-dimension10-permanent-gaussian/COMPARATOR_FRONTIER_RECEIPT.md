# Finite theorem receipt

Upstream `openai/math` supplied 504 paired sources, 686 advertised theorem names and 425 verbatim lines across the selected files.
* DimensionTenPair has Choi rank 80. Eighteen tests admit 48,620 product lines and nineteen exclude all. The filtered channel construction works in dimension 16 and above.
* FourRowPermanent holds at exponent 79/40 for variation at most 1/2000 with normalized gap at least 3D/2000.
* AtomicGaussian has 19 eigenvalues inside radius 7/10 and one simple positive eigenvalue in (905528145901,905528145902)/10^12. Both inverse systems are certified.
* NO_FORCED_LINK applies to the full Gaussian minorant. The two finite mathematical proofs and the analytic certificates have no machine-checked Lean claim. All Lean reductions are `uncompiled_source`.

From this directory run each verifier under `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`.
All six runs exited zero with 0 B stderr and PYCACHE=0. Output was byte-identical across modes for each file.

| Verifier | Bytes | Standard output SHA-256 |
|---|---:|---|
| `verify_comparator_frontier.py` | 548 | `42bcc2b5796454cfabd5e3b9a68cad93e20015111fd3d7226b86ead37936b799` |
| `verify_comparator_independent.py` | 691 | `80671dd96fc9989017d8e18d4c5f43083f8a27e68db94ad6c1d6c97737f63949` |

Verify all six artifacts, including this receipt, with `sha256sum -c SHA256SUMS.txt`.
