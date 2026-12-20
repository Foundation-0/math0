# Audit log

Every check run for this study, in the order it was run, with what was not done. Claims are labelled `exact` (exhaustive over the stated range), `sampled` (random cases from a fixed seed) or `anchor` (taken from a source and not re-derived).

## Scope

- Repository snapshot: main at `b56aa33`, 62 open pull requests on 19 December 2026. 58 are result pull requests, and their descriptions were read in full. The four infrastructure ones (#136, #192, #221, #257) were skipped.
- READMEs read in full on the branches of #201, #208, #209, #251 and #258, plus the atlas in #211. For the other pull requests only the description was read.
- Merged work: 57 packages, studies and projects were summarised from their READMEs by a helper pass. About eight quotes were spot-checked against the files.
- No Lean proof was rebuilt. Source theorems are anchors. The probes re-derive small cases only.

## Probe runs

All probes use the Python standard library, integers and exact fractions, an explicit failure exit in place of `assert`, and at least two controls that must fail.

| Probe | Claim tested | Label | Range | Checks | Result |
|---|---|---|---|---|---|
| `probe_lattice_sis.py` | R1 map, values of $\mu(n,2,3)$, rank-three peak of #251, rank-two peak at $q=4$ | exact | $n=2..20$ at rank 2, $n=7,8,9$ at rank 3 | 45 | PASS |
| `probe_ip_circuits.py` | R2: maximum circuit 1-norm equals $4mn-\delta(m,n)$ | exact | $2\le m\le5$, $m\le n\le6$ | 30 | PASS |
| `probe_padic_generators.py` | R3: period $2^{k-2}$, class modulo 4, step-2 failure, odd primes | exact on the listed cases | $k=3..14$, 7 polynomials, 8 seeds, primes 3, 5, 7 | 1126 | PASS |
| `probe_ising_frustration.py` | R4: energy identity and the formulas of #219, #244, #256 | exact | see README | 95 | PASS |
| `probe_floquet_lens_cell.py` | R5: trace law, alternating-gradient case, range test | trace law and range test sampled (seed 20261219), special case exact on a grid | 400 and 3000 random pairs | 3585 | PASS |

`./verify.sh probes` ran the five probes under `python3 -I -B`, `-I -O -B` and `-I -B -W error`. Every run exited 0, and the standard output of each probe was byte-identical in the three modes. The replay used about six minutes of processor time and 28 minutes on the clock, on a machine loaded by other work.

| Probe | SHA-256 of standard output |
|---|---|
| `probe_lattice_sis.py` | `47475ee457c24ec013ab7fc8110e0cc5c4f570229f021f9050522dab8ce2266a` |
| `probe_ip_circuits.py` | `c6582f3840ba5440d8252d882ca57f7e903cfb555b7cae0877aae5d2fd119154` |
| `probe_padic_generators.py` | `786de417fd270b261d0c88a2f8ed541365db78d1c0025b775825b3f7341f7bda` |
| `probe_ising_frustration.py` | `2d8d4a1f3bf2cd3d12842c1472063f2af00bbc30ea0ddd5d8d7aff1e36693ddf` |
| `probe_floquet_lens_cell.py` | `d8fc2735bce8a6d623869ca7eef34fb817d378c3bcb76f8e52dbc2926f1370c6` |

## Independent check

A second checker received the five claims as plain statements and was told not to open `probes/`. It was a different model from the one that wrote the probes. It wrote the five scripts in `verification/checks/` and its own log, [verification/AUDIT_LOG.md](verification/AUDIT_LOG.md). That log is kept as the checker wrote it and was not edited for style.

Its verdict: all five claims hold under its own methods, and none was falsified. Each script has at least two controls that must fail, and every control was rejected.

| Claim | Verdict | Label | Coverage |
|---|---|---|---|
| R1, values of $\mu(n,2,3)$ | verified | exact | $n=2..20$ by two methods that agree, including $\mu(8)=4>\mu(9)=3$ |
| R1, rank-three peak of #251 | verified with a caveat | exact | $n=7,8,9$ through a reduction to cyclic kernel codes |
| R1, Minkowski bound | verified | exact | 22 cases, strict in 12 |
| R2, circuit 1-norm | verified | exact | 14 of 14 cases, 1,397,232 triples |
| R3, periods and step-2 failure | verified | exact for low degree, sampled beyond | degree up to 3 and a family of 12 polynomials exhaustively, 4000 random cases with no counterexample |
| R4, frustration formulas | verified | exact | 28 cases with the exceptional sizes, energy identity on 300 random signed graphs |
| R5, trace law and range test | verified | exact per case, sampled over cases | 46,838 triples for the range test, 6,488 of them stable |

Three points from its log change how the entries should be read.

- The rank-three check rests on a reduction the checker proved by hand: when there is one more column than rows, the worst lattice can be taken with a cyclic kernel. It cross-checked the reduction against a direct column search at rank two only. A direct search at rank three was too large.
- In R3 the odd-prime case kept its full period when the constant term was divisible by the prime (tested at $p=5$, $k=3$). The hypothesis that excludes this case may be unnecessary. This was not followed up.
- The checker reads the range test of R5 as the Bernstein-form criterion for a quadratic on an interval. If so, the test is a known fact applied to this trace, and R5 now says that.

`./verify.sh verification/checks` replayed the checker's five scripts in the same three modes. All five exited 0 with byte-identical output, in about one minute of processor time.

| Check | SHA-256 of standard output |
|---|---|
| `check_001_lattice.py` | `7005b75537ef67104775377463294c8ff1fd441d6121e6d9daa5bd4f02757fb6` |
| `check_002_circuits.py` | `cb8a21e49e7ff88bbccd6fa55d78ec825da76e2256a584160767994992bc9c06` |
| `check_003_generators.py` | `cfa4e7094f4b0983b2fe7cd43255c1a7837fd29220598f7512e20a57b38a1627` |
| `check_004_ising.py` | `7f656b4b16c7d1c3ae21b9a07d92b0f02a657c770bfa8f6f9e8bbba1868ea4a5` |
| `check_005_lens_cell.py` | `5f4540b0fdf5a12a781a9a1c6fb7b7e73b87f09520a3e32b9c50d82bb45827a2` |

## Prior-art checks

One web search per bridge, then four papers read in part through a fetch tool that returned the first 40,000 characters of each paper verbatim and a summary of the rest. Claims that rest on the summary part are marked.

| Bridge | Query vocabulary | Finding | Effect on the entry |
|---|---|---|---|
| R1 | weighted Davenport constant, Short Integer Solution, shortest vector | No source links the two. A coding-theory link exists (arXiv:1407.1966). | Kept as an elementary restatement, no novelty claim. |
| R2 | Davenport constant of a box, Graver basis, Steinitz, proximity | arXiv:2611.14140 states the equality with the largest 1-norm of a Graver element. arXiv:2611.14052 gives a sharp largest-entry bound for two rows. | The link is credited to those authors. Only the exact value is attributed to #208. |
| R3 | ergodic polynomial, 2-adic, single cycle, Hull and Dobell | Anashin's theory and the Wang and Qi coefficient conditions cover single-cycle polynomials modulo $2^n$. | The period statement is marked as known. Larin's criterion is cited from memory. |
| R4 | maximum frustration, signed graph, Ising | arXiv:2606.11108 treats a clique joined to independent vertices. Its value 6 for $K_4$ with three vertices was read verbatim and agrees with #256. Its general formulas come from the summary part. | Overlap recorded. Only #219 cites the paper. |
| S1 | total squared correlation, binary signature sets | Karystinos and Pados (2003) bound the minimum. The formula for lengths 2 modulo 4 was not reached. | Left as stated, not run. |
| S7 | Aaronson-Ambainis, degree 2, explicit constant | arXiv:2611.09773 claims a proof with constant $\sqrt{15}/(500\pi^4)$ and $\operatorname{Var}^{5/2}/d^6$ on the uniform cube, with a Lean formalisation that was not opened. | The entry now presents #209 as a sharper degree-2 case on product spaces, not as progress on an open conjecture. |

No search was run for R5, S2 to S6, S9 or S10.

## Failed and partial runs

- The first version of the spin-glass probe did not finish in ten minutes. Its dominance pruning grew quadratically on paired pages. It was rewritten to build pruned sum sets for single and paired pages separately. The five-vertex range was then cut from 8 pages to 5, because one case took four minutes.
- The first draft of this study listed the R2 link as an observation of its own. The prior-art search found it published in November 2026, and the entry was rewritten.
- The helper pass over merged work spawned further helpers that were not requested. Its output was used after spot checks only, and only for the short section on merged work.

## Not done

- No CI workflow was added. `verify.sh` is the replay.
- No bridge in the "stated" list was executed.
- No contact was made with the authors of the source pull requests. The lead in R1 and the citations in R3 and R4 are recorded here for them.
- No outside paper was read in full.
