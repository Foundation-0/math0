# Review package for Foundation-0/math0

Proposed study directory is `studies/exact-fmm-wave2/`. [PR_FILES.txt](PR_FILES.txt) is the complete relative-path list. [SHA256SUMS](SHA256SUMS) covers every listed file except the checksum manifest itself. The compressed handoff is packaged under `exact-fmm-wave2/`. Runner logs, downloaded repositories, compiler outputs, caches, the handoff archive and its external digest are outside the list.

| Paths | Review purpose |
|---|---|
| `README.md`, `REPORT.md` | Findings, limits, exact algebra, full result links |
| `schemes/`, `results/inventory.csv` | All 202 expanded factors and file digests |
| `verify_fmm_wave2.py`, `run_r4.sh`, `results/verification.csv`, `results/r4.txt` | Independent full-tensor verification, two controls and mutation tests |
| `data/`, `prepare.py`, `check_blocks.py` | Numerical blocks, archived observations and input credits |
| `frontier_a/` | C11 small walks, fixed-rank sparsity witnesses, projection replay, license notices |
| `wave.py`, `rank.c`, `refine.py`, `refine.c`, `ablate.py` | Grouped cost sweep and restricted searches |
| `lift.py`, `compose.py`, `stitch.py`, `inventory.py` | Fixed-support signs, exact substitutions and two further splits |
| `audit/`, `references/` | Current portal and literature comparisons, immutable source receipts |
| `comparison.py`, `score.py`, `verify_bounds.py`, `replay.sh`, remaining `results/` | Old and updated closure, exact scorecard, plans, ordered checks, replay |

Suggested PR title is **Add 202 exact rectangular multiplication certificates over F2, Z and Q**. In the PR summary distinguish 194 unrestricted improvements by file from eight files credited solely for ternary coefficients. Report 154 formats and 244 field or coefficient comparisons. The fixed-rank addition example is a separate N0 experiment.

## Sharing and upstream review

The study is self-contained for local review. Retain [the data notices](data/README.md), [small-input sources](frontier_a/README.md) and [comparison credits](references/README.md). Check the distribution terms of the deposited third-party material before public release, including the GPLv3-tagged flips source and third-party arrays.

The collection's MIT notice alone does not establish terms for every contributor. No repository, PR or message was published as part of this handoff.

* **Perminov.** For the existing ≤16 table, start with ⟨11,11,16⟩ T 1221 and Q 1210, ⟨11,13,16⟩ Q 1413, ⟨9,11,15⟩ Q 936 and ⟨8,11,12⟩ T 684. Use the upstream schema, in particular transpose ordinary output weights to the closing trace edge. Submit the binary ledger separately from the T/Z/Q table. Do not include an automatic claim on shared additions.

  * **He.** Start with the rational improvements on overlapping targets, including ⟨9,11,15⟩ and ⟨11,11,16⟩. The two manually explainable local deletions at ⟨11,13,16⟩ are a useful method comparison. Include the exact frame and block data. Distinguish the use of rectangular embeddings from the original LITA deletion families.

  * **Lille.** Supply a canonical sorted shape, domain, product count, rank-one data and checksum for each eligible entry. Flag the two immediate split consequences. Binary and ternary-only comparisons belong in field-labelled tables.

Run `sha256sum -c SHA256SUMS` in the extracted study before using the PR list. The study carries no code changes to the Lean library.
