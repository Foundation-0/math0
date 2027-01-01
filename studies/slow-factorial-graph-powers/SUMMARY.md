# Summary: neighbourhood complexity in the slow factorial range, and powers of small classes

Source problem paper: J. Sylvester, V. Zamaraev, M. Zhukovskii, *Small classes have
linear neighbourhood complexity*, arXiv:2611.15299v1 (11 Nov 2026), cited as **[SZZ]**
in `MANUSCRIPT.md`. All quotations were checked against its TeX source.

## Verdict
1. **Problem 8 (are powers of small classes small?): YES, but not a new result here (`N0`).**
   Issue `solved-conjectures#3658` (27 Dec 2026) already claims YES with a proof sketch.
   A Zenodo record (Z. He, 10.5281/zenodo.25143900) returns HTTP 410 per the local
   `sources/zenodo_25143900/rec.json` API response (removal reason "spam", 18 Dec 2026);
   the record content was not retrievable and this provenance could not be independently
   verified. We give a complete write-up following the issue's idea. It is conditional on
   the main theorem of the source paper, which is itself a preprint.
2. **Pivot: the slow-factorial gap is closed (`N2_provisional`).**
   The paper asks to close the gap between n^{1+eps^2/64} and n^{1+eps+o(1)} for the
   neighbourhood complexity of hereditary classes of speed (n!)^{1+eps}, 0 < eps < 1.
   **Answer: the maximum has order exactly (n log n)^{1+eps}** (constants depend on eps).
   This is a statement about the asymptotic speed family O((n!)^{1+eps}) with some finite
   multiplicative constant K; it does not establish attainability for every prescribed K,
   in particular K = 1 (at n = 3 the class contains 7 labelled graphs while 6^{1+eps} < 7
   for small eps).
   - Lower bound: hereditary closure of 1-subdivisions of G(n,p), n = 2^i, with
     p = gamma (log n)^{1+eps} n^{-(1-eps)}. A first-moment count gives speed o((n!)^{1+eps}).
   - Upper bound (`N1`): the paper's counting argument with t = n log n extra vertices.
3. **Sharpness (`N1`).** Proposition 9 (repaired proof): for every ell >= 1 the hereditary
   closure of ell-subdivisions has speed **O((N!)^{1+1/ell})** (the exact endpoint, with
   no residual exponential factor), while its (ell+1)-st power class contains all graphs.
   Hence for every delta > 0 some class of speed O((n!)^{1+delta}) has universal power.
   Proposition 10: for fixed r >= 2, universality of the r-th power requires
   delta >= 1/(r-1); Proposition 9 attains this threshold exactly (take ell = r-1).

## Definition check (against the TeX source)
C^(r) is the hereditary closure of {G^(r) : G in C}, and C is hereditary. Without the
closure the question is trivial, as the paper itself notes.

## Prior-art check (30 Dec 2026)
- The solved-conjectures issue: open, no comments, no linked PR or branch; `research/small-class-powers/` is absent.
- arXiv source paper: still v1. No later arXiv paper found on either question.
- Zenodo, GitHub code and tracker searches: nothing found on the slow-factorial gap. One Zenodo
  query returned no usable response, and web search is never exhaustive.

## Verification
- `verify_szz_powers.py`: 20 checks, 513841 exact cases, all pass. Beyond the earlier
  coverage this includes: the refined Proposition 9 branch count
  (4^N (N+1)^(N-1) max_a a^floor((N-a)/ell)) checked against direct generation for small N
  together with its elementary split inequalities in exact integer arithmetic; genuine
  minimal-realization checks for Proposition 10 over all graphs on at most 5 vertices
  (deletion-minimality, essentiality, rigidity via unique path position, and the
  nonterminal bound s <= (r-1)b with tight witnesses); the corrected non-dyadic C1
  exponent (k+2)^48 <= 2^(256+k); a closure degree-one collision pair showing the B1-map
  is not determined by (partition, phi); and subprocess result validation rules exercised
  against synthetic edge cases (invalid UTF-8, null/array JSON, missing status,
  exit-0-with-FAIL, exit-1-with-missing-status).
- `mutate_szz_powers.py`: 74 mutants, 74 killed, 0 survived, 0 misattributed, 0 crashed,
  0 bad anchors, 0 inconsistent. Every check has at least one semantic mutant. Mutant
  kills require consistent failure reporting (nonzero exit AND JSON status FAIL AND the
  expected failing check); contradictory reports are rejected, never accepted.
  All mutants execute entirely in memory via stdin; no disk writes.
- `run_r4.py`: identical output in the three interpreter modes; strict child validation
  (exit code 0, empty stderr, strict UTF-8, JSON object with exact keys/types/pinned
  counts, explicit status PASS); six invalid/mixed CLI flag probes exit 2 cleanly;
  see `R4_RECEIPT.json`.

### Mutation inventory
| Kind | Count |
|---|---:|
| semantic | 53 |
| pinned_count | 20 |
| manifest | 1 |
| **total** | **74** |

## Limits
- The programs check finite instances of single steps. The theorems rest on the written
  proofs, which nobody else has reviewed.
- Theorem 1(a) is existential (random). The lower bound for eps >= 1 is not treated.
- The proof of the source paper's main theorem was not re-verified.
- The issue's further claim about three-variable first-order formulas was not assessed.
- That issue is actively claimed by another lane; coordinate before posting anything there.

## Files
`MANUSCRIPT.md`, this summary, `verify_szz_powers.py`, `mutate_szz_powers.py`, `run_r4.py`,
`R4_RECEIPT.json`, `SHA256SUMS.txt`. `sources/` holds `arxiv_2611.15299/` (abs.html, p.pdf,
p.txt, src.bin, tex/ with main.tex, main.bbl, preamble.tex, references.bib, 00README.json,
figures/) and `zenodo_25143900/rec.json` (JSON API response recording HTTP 410).
No Zenodo tombstone HTML file is present; the removal claim rests on the local rec.json
and could not be independently verified.
