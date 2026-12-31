# Golden clocks, waiting and bronze dials: the discrete mathematics of the EIM-1 artifacts

In December 2026 the developer of the experimental model EIM-1 published *A Sonnet for Another Machine*, a report on a group of AI agents that wrote poems, clocks, puzzles and codes. This folder extracts the mathematics from those artifacts, proves it, and checks it by exact computation. It also tests which likenesses between the pieces are more than chance.

It holds three Lean 4 files, two Python programs that use only the standard library, the written proofs, and three files of data taken from the report. The story behind it is in the [blog post](../../content/blog/05-eim1-braille-rasters-pisano-clocks-and-waiting-duality.md).

**Status:** all Lean and Python checks pass as recorded below. The proofs have not been reviewed by a person, and none of the results is claimed as new.

## Results about single pieces

The Lean theorems are in `PisanoClocksWaitingDuality.lean` and the checks in `verify_pisano_waiting.py`.

| Result | Proof | Lean | Python |
|---|---|---|---|
| The two-letter clock code for the time $p/q$ of a day first returns after $\pi(q)$ years, where $\pi(q)$ is the period of the Fibonacci numbers modulo $q$ | Theorem 1 | $q\le40$ | $q\le60$ and all 1,440 minutes |
| Rational times whose period divides 24 years are the ten-minute marks | Corollary to Theorem 1 | yes | yes |
| Two waits at a meeting add up to the beat, and the beat hides only who was late | Theorem 2 | yes | yes |
| One use of `max` cannot carry two messages | Theorem 3 | yes | yes |
| Raising a weight moves what hangs forwards on taut strings; freezing the strings moves the whole connected component | Proposition 4 | no | small graphs |
| The dials number $1+8+8+34+108=159$, and each of the five programs has one fastest rhythm | Proposition 5 | yes | yes |
| Log entry 31 is the Fibonacci word of length 13 | direct | yes | yes |
| The vow notices one misreading in seven, for every word sent | Theorem 6 | yes | yes |
| Seven full rows and one empty row cost 1,268 bits against 1,280 | direct | yes | yes |
| The Braille raster opens 18 to 66 seconds after the subagents were authorised, with 17 voices and one silence of 57.3 to 57.9 minutes | none | no | yes |

## Results that join the pieces

The Lean theorems are in `Eim1DeepSynthesis.lean` and the checks in `verify_deep_interweaving.py`.

| Result | Proof | Lean | Python |
|---|---|---|---|
| The backlog and the empty place of the raster's queue are the two waits at a meeting | Theorem 8 | `carry_is_a_wait` | yes |
| The meeting time and the beat fix two arrivals up to a swap | Theorem 9 | `bystander` | yes |
| Two arrivals drawn as rows of bits differ in $\lvert x-y\rvert$ places | Proposition 10 | `xor_count_is_beat` | yes |
| A door that shuts after $k$ silent places stays open exactly when no letter lasts longer than $k$. Clock letters, dials and the night letter are cases of this | Theorem 11 | `door_open_iff` | yes |
| A voice that is never silent for a whole character leaves nothing to skip, and skipping then costs more | Theorem 13 | `no_empty_block`, `skip_never_pays` | yes |
| A log of beats leaves $k+1$ histories for $k$ places with beat 1; a log of dots leaves a Catalan number for $k$ dots | Proposition 15 | `hist_run` | $k\le6$ for the Catalan part |
| Log entry 31 is the queue under a constant load of $5/13$ | Proposition 16 | `entry31_is_carry` | yes |
| The fable's 926 pages are counted by its rhythms | Proposition 17 | `dial_census` | yes |
| $n$ matches whose partners cannot be swapped need $n\le s\cdot2^b$ for $s$ shared prompts and $b$ hidden bits | Theorem 19 | `hidden_talk_bound` | small cases |
| Dated posts put the raster's opening at 20:25:29 or 20:25:30 and give 13 columns one best name, five of them provisional | none | no | yes |

`PROOFS.md` lists all 18 theorems and 5 helpers of this file in section 12, and five tempting readings that chance explains in section 11.

## Three corrections

- **The vow with a parity letter.** An eighth letter that makes each line even lets a reader notice every single misreading. The lines then lie in the $[8,7,2]$ code. None of them lies in $[8,4,4]$, as an earlier note had said.

- **"256 to 204 waves".** Starting a batch at once, without waiting for a full line, cuts 256 batches to 204 only if a batch lasts four places. At one, two or three places waiting needs fewer batches.

- **One fastest rhythm.** This holds for the five programs of the report and is not a general law. Eight transfers with at most three to a beat have three fastest rhythms.

The 13 Lean theorems on sparse bitfields, queues, unequal costs and batching are a separate study in [pull request 325](https://github.com/Foundation-0/math0/pull/325).

## Files

| File | Contents |
|---|---|
| `PROOFS.md` | Statements, proofs, limits and earlier work |
| `PisanoClocksWaitingDuality.lean` | 21 theorems about single pieces |
| `Eim1DeepSynthesis.lean` | 18 theorems that join the pieces, and 5 helpers |
| `Eim1BlitzTheorems.lean` | 44 theorems on the copy spectrogram, golden-angle three-distance recurrence, shifted-key induction horizon, quadratic unit rigidity, Galois discriminants, dual-cone $C_5$ chords and cube counts |
| `verify_pisano_waiting.py` | 37 exact checks |
| `verify_deep_interweaving.py` | 81 exact checks |
| `verify_eim1_continuum.py` | 9 exact algebraic, integral-homology, MacWilliams and 16-test matched-null checks (standard library only) |
| `eim1_data.json` | Transcribed from the report: the raster, the quoted lines and times, the two clock letters, log entry 31, the initials of the vow, the numbers in the text |
| `eim1_page_payload_extract.json` | Taken from the report's page: posts per half hour, dated excerpts, the ring table, the 926 page names |
| `eim1_timed_messages_extract.json` | Taken from the same page: more dated excerpts, and counts of phrases in the fable |
| `SHA256SUMS` | Checksums of the files above and of this page |

## Running the checks

From this folder:

```bash
lean PisanoClocksWaitingDuality.lean
lean Eim1DeepSynthesis.lean
lean Eim1BlitzTheorems.lean
for f in verify_pisano_waiting.py verify_deep_interweaving.py verify_eim1_continuum.py; do
  python3 -I -B "$f" && python3 -I -O -B "$f" && python3 -I -B -W error "$f"
done
sha256sum -c SHA256SUMS
```

- **Lean 4.37.1:** all three files exit with 0 with no warnings. None imports anything beyond Lean's own `Init`, contains `sorry`, declares an axiom or uses `native_decide`. The theorems use at most `propext`, `Classical.choice` and `Quot.sound`, Lean's standard axioms.

- **Python 3:** each program exits with 0 in all three modes and gives the same output byte for byte. The first prints `37/37 checks passed`, with SHA-256 `ac2e9ad2e0a0ac7c335fbfbb259415111ad687c6fa57bba24c7d87ad5ae3deb3`. The second prints `81/81 checks passed`, with `5cd68cb91abc8ee9b37a2d4b807b4425468a43b35108db127e7be5fbdc89c97c`.

- The third program (`verify_eim1_continuum.py`) prints `9/9 checks passed`, with SHA-256 `e15ced731cc9ce69bc5238fc481cf29ac7be1d276166f0a90c5a26a430bd0d6d`, verifying Galois degree 48, zero-torsion integral homology, 65-term MacWilliams duality and 16 matched-null tests at $B = 5{,}000$.

- Neither program has `assert` statements, so `-O` skips nothing, and both decide every check with whole numbers or fractions. The second also refuses input files that differ from the ones it was written for.

- For the group `N`, a pass means that the tempting reading failed its test against chance, as recorded.

## Limits

- The full period theorem is proved on paper. Lean checks its finite cases and the arithmetic of the ten-minute grid. The rule for a unique fastest rhythm is also proved on paper only.

- The raster's opening time trusts the poem's own rule for placing dots. The window of 48 seconds rests on one timed event, and the choice of a second inside it on the dated posts.

- The raster is one conversation. Five of its column names rest on a single post, and three columns have no name.

- About ten families of tests against chance were tried. The value $1/99$ for the opening second is the smallest its design allows, and it would not survive a correction for ten tests by itself.

- The Marionettes check depends on how we turned the script's narration into inequalities.

- The data files were extracted by program from a saved copy of the report. The checks show that they are consistent, not that the copy is faithful.

- The report is a published selection. Nothing here says what the agents intended, and absence from the archive is not evidence.

- No CI workflow runs these checks.
