# Equiangular lines at cosine 1/7: exact three-point SDP optimum and new bounds

This study gives exact optima for a three-point semidefinite program (SDP) that bounds how many equiangular lines fit in a dimension, and turns the gap between the SDP optimum and discrete arithmetic into new upper bounds. Every proof uses exact rational arithmetic, checked by standalone Python scripts with no optimization software.

## Main results

**All-degree three-point optimum.** For every real `a >= 5` and integer `d` with `a <= d <= a^2 - 2`, the pair linear program, the spherical three-point SDP, and its one-anchor switching reduction share the exact optimum `(a^2 - 1)d / (a^2 - d)` in line units, even with every harmonic degree imposed. At `a = 7` this is `48d / (49 - d)` for `14 <= d <= 40`.

**Sixteen separated dimensions.** At `a = 7` the integer floor of the SDP optimum strictly exceeds the discrete upper bounds proved here in 16 dimensions: 14, 19, 20, 22, 23, 24, 26, 29, 30, 31, 32, 33, 36, 38, 39, 40.

**Infinite parity separation.** For every odd integer `a >= 5`, at `d = a^2 - 2^{v_2(a^2 - 1)}` with `v_2` the 2-adic valuation, Seidel-matrix parity beats the SDP optimum by at least one line, so the SDP bound is not tight in an infinite family of dimensions.

**New bound in dimension 30.** `N_{1/7}(30) <= 74` improves the public baseline of 75 by one. The baseline comes from [Barg-Yu Table 3](https://arxiv.org/abs/1311.3219) and the sibling study (Foundation-0/math0#524).

The proof excludes all 32 candidate Seidel spectra at 75 lines, using a vertex-subset argument on the diagonal of a cubic in the Seidel matrix together with a parity obstruction.

**Dimension 32.** 90 lines are excluded and 89 is certified. 88 remains open, and feasible three-point moments exist even at 90.

## Scope and novelty

All claims concern the fixed angle `1/7` only: `N_{1/7}(d)` is the maximum number of lines in dimension `d` whose pairwise angles all have cosine `1/7`. No claim about unrestricted `N(d)` is made, and no optimality claim is made at 74.

**N0, prior work.** The relative bound, the Bachoc-Vallentin kernels, Barg-Yu, Okuda-Yu, Glazyrin-Yu, Kao-Yu, De Laat-Machado-de Oliveira Filho-Vallentin, De Laat-Machado-de Muinck Keizer, Greaves et al. and Balla et al. Full citations are in `REPORT.md`.

**N1, new proofs.** The explicit simultaneous rational lifts, the elementary polynomial sign certificates, the sign-graph witnesses, the infinite parity comparison and the spectral implication.

**N2_provisional, provisional priority.** The vertex-subset argument and `N_{1/7}(30) <= 74`. A limited literature search located no earlier exclusion of 75 lines at cosine `1/7` in dimension 30, so priority stays provisional.

## Files

`REPORT.md` holds the full proofs, tables and citations. `verify_c5_3pt_sdp.py` is the standalone exact verifier, using integer and `Fraction` arithmetic only.

`mutate_c5_3pt_sdp.py` runs 83 single-fault mutation tests against the verifier: 72 structural guards and 11 pin/constant sanity checks. `run_r4.py` regenerates or checks the receipt and hash manifest; `R4_RECEIPT.json` and `SHA256SUMS.txt` are machine-generated.

## Reproduction

```sh
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
python3 -I -B verify_c5_3pt_sdp.py
python3 -I -B mutate_c5_3pt_sdp.py
python3 -I -B run_r4.py --check
sha256sum -c SHA256SUMS.txt
```

`run_r4.py --check` re-runs both programs in three isolated modes, compares the main report table against the verifier, and verifies every release hash. Use `run_r4.py --write` only to regenerate the receipt and manifest after an intentional change.
