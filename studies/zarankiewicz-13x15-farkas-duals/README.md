# Minimum-support Farkas certificates for the 13×15 type system

The computational proof of z(13,15;3,4) = 114 by Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer (Hexagon 2611.00319v1) closes 6,019 row/column degree pairs with integer dual certificates, archived at [JENW1N/zarankiewicz-13x15-certificates](https://github.com/JENW1N/zarankiewicz-13x15-certificates/tree/10385847932cd2b61e25cb4e7d039633d108455b/computational-proof-v1) under CC BY 4.0. That archive, its type sets and its certificates are the upstream result here; nothing in this study changes the value or the infeasibility argument. A copy of `dual_certificates.json` is included unchanged (SHA-256 `7c5d0b49…6a38413`) so the verifier runs offline.

What this study adds is a question about the certificates themselves: how few dual coordinates does each degree pair actually need, and can that minimum be proved rather than merely observed?

## Result

Each degree pair is a linear system A x = b, x ≥ 0, with one variable per admissible row or column type and three families of equalities (row-class counts, column-class counts, class-to-class edge balance). Every upstream certificate is read in the free-variable Farkas form yᵀA ≥ 0, yᵀb < 0, and accepted by both that test and the direct upstream inequalities, with no case where they disagree.

* All 6,019 certificates translated and re-checked from scratch in integer arithmetic.
* 3,785 pairs have a degree class with no admissible type; for these the minimum support is exactly 1, and 27 upstream certificates there are longer than needed (44 nonzeros).
* For 611 of the remaining 2,234 pairs, an exact minimum-support certificate is given together with a proof that no certificate with fewer nonzeros exists. 413 of those are strictly shorter than upstream.
* Over the whole corpus, 440 certificates are strictly shorter, saving 2,829 nonzeros (total support 28,213 → 25,384); total L1 norm falls by 80,943 (462,833 → 381,890).
* The `l1_saved` field in `CERT.json` (81,722) counts only the 440 certificates whose support dropped. The other 198 listed pairs keep the same support but use the minimum-support certificate found by the search. Those add 779 to the L1 total in net, and 12 of them are heavier than upstream. Only minimum support is claimed for them. The L1 norm is reported and not minimised.
* The remaining 1,623 nontrivial pairs keep their upstream certificate; minimum support is not claimed for them.

## How the minimum is proved

A lower-bound witness is a nonnegative rational vector x over admissible types that satisfies every equality except those in a dropped set D. Any Farkas certificate z must have a nonzero on D: otherwise 0 ≤ Σ xₜ zᵀaₜ = zᵀAx = zᵀb < 0. So the support of every certificate is a hitting set of the dropped sets, and the minimum hitting-set size is a lower bound. When that bound equals the support of the certificate supplied, the support is exactly minimal. The witnesses were found by an implicit hitting-set loop over an exact fraction-free simplex, then pruned to an inclusion-minimal family; the verifier rechecks every witness and every hitting-set bound without trusting the search.

## Check

```sh
python3 -I -B verify_zarankiewicz_farkas.py
python3 -I -O -B verify_zarankiewicz_farkas.py
python3 -I -B -W error verify_zarankiewicz_farkas.py
sha256sum -c SHA256SUMS
```

Python standard library only, integers only, no floating point. The verifier enumerates the 750 column profiles and 6,019 degree pairs, regenerates every admissible type, checks coverage, both certificate readings, every minimum-support certificate, every lower-bound witness, and 12 mutations that must be rejected (sign flip, deleted support coordinate, zero-margin vector, negative witness entry, dropped-row witness claimed total, perturbed right side, inadmissible type, removed witness, overstated bound, permuted incidence block, shifted multipliers, missing degree pair). It prints one JSON line ending in `"verdict": "PASS"`, and the summary must match `CERT.json` exactly.

Files: [THEOREMS.md](THEOREMS.md), [WHY_PEEL_ANALYSIS.md](WHY_PEEL_ANALYSIS.md), [FUTURE_BACK_UNLOCKS.md](FUTURE_BACK_UNLOCKS.md), `CERT.json` (convention, summary, all minimum-support certificates), `MIN_SUPPORT_WITNESSES.json` (lower-bound witnesses), `search_min_support.py` (the search that finds certificates and witnesses, not part of the verification) and `convert_search_output.py` (turns the search output into the stored formats of `CERT.json` and `MIN_SUPPORT_WITNESSES.json`). The other `CERT.json` fields come from the verifier summary.
