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

## Second pass: peeling

The method was read from `Foundation-0/aletheia` at commit `304cdf9`: Gate 5, the five-check transfer list and the label-stripping stage. The first pass had covered typed objects, a runnable map and the clean-room check. It had not tested discriminating power, direction of transfer or the point where each link breaks. [PEELING.md](PEELING.md) records that pass.

| Probe | Claim tested | Label | Range | Checks | Result |
|---|---|---|---|---|---|
| `probe_peel_cube_packing.py` | Cyclic form of $\mu$, values for rank two, the tiling family, the drop after it | exact | $n=2..64$ plus 65, 125, 126, 217 in rank two, 23 family pairs, 17 and 82 in rank three, 33 in rank four, rank one for $m=2..7$ | 221 | PASS |

- The cyclic form agrees with the 19 values that the first probe and the first independent check found by column search.
- The drop after the family point was written down as a guess after $n=8$ and $n=27$, then tested at the six further cases. All six agreed.
- No new null panel was run for layer 2. The random-case runs of the first pass are reused as that test for R4 and R5, and R1 and R2 hold by definition.
- Two more web searches were run for the label-stripped object. They returned arXiv:1506.02517 and arXiv:1512.05908 on perfect codes in the maximum metric. Only search summaries were read.
- The source pull requests #251 and #242 were searched for those names and for "tiling" and "perfect code". Neither cites that field.

A second checker, again a different model, received the claims as plain statements and was told not to open `probes/` or the earlier checks. It wrote `verification/checks/check_006_cube_packing.py` and its own log, [verification/AUDIT_LOG_006.md](verification/AUDIT_LOG_006.md), kept as written. It verified all seven claims and found no value that differs.

- Values for $n=2..64$, the attained and missed sets, and the two drops: verified, exact. For each $n$ it also built a matrix that attains the value.
- The cyclic reduction: verified against a search with no reduction for $n\le14$ in rank two, $n\le40$ in rank one, and tiny cases in ranks three and four. Beyond those ranges the values rest on the reduction and its proof.
- The tiling family and its proof: verified for the listed pairs, and each proof step was tested for every $j$. It judged the proof sound, composite $m$ included.
- The eight drop values and the rank-one counter-case: verified, exact.
- Its remark: inside the formula the prime condition is redundant, because a vector that vanishes modulo $p$ has a zero multiple. The condition matters only for the statement about kernels.
- Thirteen false claims were each rejected by its script.

`./verify.sh verification/checks` replayed all six check scripts in the three modes with byte-identical output. The new probe has output hash `473f010dc98e3e4e5d268712bd8bf3e61e53c8fa5015d5f6e21d613c5c1eaf58` and the new check `f3c7cbaf57537116c5340a2cabc5c90d97a85d91dca4ec8e75d7ebb659cd312c`. The hand proofs are not machine-checked.

## Third pass: why-peel

The second pass used the Gate 5 audit and called it layer peeling. The procedure meant was the why-peel that `Foundation-0/aletheia` pull request 165 names. That pull request lists its parts and does not define them, so the form was taken from two worked examples in this repository: `studies/reduced-quotient-inertia-equivalence` and `results/bala-cm-asd-genus1`. The definition of the five neighbour lenses was not found in any repository read here.

Parts of the procedure the second pass had not run: the look back from the solved state, the why-ladder down to a stated bedrock on each finding, the review of our own process, the neighbouring directions, and the follow-up file with kill tests. [WHY_PEEL_AND_UNLOCKS.md](WHY_PEEL_AND_UNLOCKS.md) and [FUTURE_BACK_UNLOCKS.md](FUTURE_BACK_UNLOCKS.md) record them.

| Probe | Claim tested | Label | Range | Checks | Result |
|---|---|---|---|---|---|
| `probe_peel_cliff.py` | Arithmetic of the cliff proof, rank-one control, left neighbour, rule at $n=mq$, recorded higher-rank values | exact | inequality for $R\le8$, $m\le40$, searches as listed in the file | 799 | PASS |

- The cliff theorem and the left-neighbour theorem are hand proofs. The probe checks their arithmetic and their finite cases. It cannot check the proofs.
- The rule at $n=mq$ was read off for $m=2,3,4$ and predicted for $m=5$ before that case was run. It held.
- A second prediction failed. The same rule was guessed for higher rank and is false in rank three and four. The recorded values are in the probe and in the follow-up file.
- A guess that the left neighbour attains the volume bound in rank three also failed: 5 against 7, and 22 against 26.
- The probe's output hash is `14220d7096e331155e25a0df3c139b5f7739ba6e3973c01a553904e17a6dafda` in all three modes.

A third checker, on a stronger model because the task was to judge a new proof, received the two theorems with their proofs and the finite claim as plain statements. It was told not to open `probes/` or any other file of the study. It wrote `verification/checks/check_007_cliff.py` and [verification/AUDIT_LOG_007.md](verification/AUDIT_LOG_007.md), kept as written.

- Cliff theorem: each of the five steps judged sound for all $R\ge2$, $m\ge2$, with no gap and no repair needed. It confirmed that empty classes are covered by the count in step 2 and that the two forms of the final inequality are the same statement.
- Left-neighbour theorem: judged sound, the case $m=2$ included.
- Rule at $n=mq$: verified by exhaustive search for $m=2..5$.
- Its script checks the final inequality for $R\le10$, $m\le60$, and finds the cliff by search in seven cases, with existence-only searches at $n=217$ in rank two and $n=65$ in rank five.
- In rank one it enumerated every code that reaches $m$ at $n=m^2+1$ for $m=2..8$. Each has unit coordinates, full classes and the predicted pair count, as steps 1 to 3 say.
- Six controls were each rejected.

Its limits: beyond the searched cases the cliff rests on reading the proof, the slicing bound was tested in dimension two only, and the rule is unchecked for $m\ge6$. Its script has output hash `4fc003392851764e39f65f78cffecf741f4edee190c18d352d7f4d0ef074093b` in all three modes, replayed here.

## Failed and partial runs

- The first version of the spin-glass probe did not finish in ten minutes. Its dominance pruning grew quadratically on paired pages. It was rewritten to build pruned sum sets for single and paired pages separately. The five-vertex range was then cut from 8 pages to 5, because one case took four minutes.
- The first draft of this study listed the R2 link as an observation of its own. The prior-art search found it published in November 2026, and the entry was rewritten.
- The helper pass over merged work spawned further helpers that were not requested. Its output was used after spot checks only, and only for the short section on merged work.

## After the third pass: the theorems as a study

- The peak, the cliff and the left neighbour were moved into `studies/davenport-cube-tiling-peak` (pull request 274), in the form merged studies use: Lean with `Init` only, an exact verifier, a workflow and checksums.
- Lean 4.36.0 accepts the peak for all $R\ge1$, the cliff for all $R\ge2$ and the left neighbour in rank two. `leanchecker --fresh` passes, and each theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.
- The Lean proof of the cliff does not formalise step 1 of the hand proof. It proves a different lemma in its place. Step 1 as written stays checked by hand and by the third checker only. No error was found in the hand proof.
- arXiv:1512.05908 and arXiv:1506.02517 were read: full text searched, the sections on cyclic codes and the closing remarks read. **Corollary 4.9 of the first is the tiling family for odd $m$**, with generator $(1,t,\dots,t^{n-1})$ modulo $t^n$. This corrects the second pass, which treated the tiling family as possibly unrecorded.
- Both papers treat cubes of odd side and tilings only. Neither has a bound for packings that are not tilings, and neither mentions zero-sum problems. So the cliff is not in them.

## Not done

- No CI workflow was added. `verify.sh` is the replay.
- No bridge in the "stated" list was executed.
- The peeling pass was not run on the ten stated bridges.
- No proof is machine-checked inside this folder. The Lean file is in `studies/davenport-cube-tiling-peak`.
- The literature on cube packings in tori beyond the two papers named below was not searched, so the cliff may be known.
- No contact was made with the authors of the source pull requests. The lead in R1 and the citations in R3 and R4 are recorded here for them.
- Apart from those two papers, no outside paper was read in full.
