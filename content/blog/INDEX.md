# Notes on the blog posts

This page is for the people who edit the blog. It isn't published. `scripts/build_blog.py` turns the numbered files in this folder into the pages under `site/blog/`.

## Posts

| # | File | Category | Reading time | Figures | What it shows |
|---|---|---|---|---|---|
| 1 | `01-odd-girth-bipartite-deletion-k3-k4-k5.md` | `solve` | 11 min | 4 | A graph on $N$ vertices with odd girth at least $2k+1$ becomes bipartite after deleting at most $N^2/(2k+1)^2$ edges, for $k = 3, 4, 5$. The certificates are exact and rational. |
| 2 | `02-sharp-extremal-bounds-union-closed-and-square-energy.md` | `solve` | 12 min | 5 | Two sharp bounds for union-closed families with a pair of 3-sets, $27/55$ and $23/47$, and $s^- \ge n$ for joins with no dominating vertex. |
| 3 | `03-stripping-aco-and-bees-for-exact-proof-search.md` | `systems-and-methodology` | 12 min | 5 | Which parts of Ant Colony Optimisation and the Bees Algorithm still help a search whose results are checked exactly. |
| 4 | `04-multi-family-math-routing-and-blinded-verification.md` | `methodology` | 9 min | 4 | How maths work is split across model families, and how each proof is checked by someone who can't see who wrote it. |
| 5 | `05-eim1-braille-rasters-pisano-clocks-and-waiting-duality.md` | `solve` | 29 min | 5 | What a clock, a Braille picture, a fable and a vow left by a group of AI agents compute, which of them are the same mathematics, and which likenesses are chance. |
| 6 | `06-tusi-couple-incentre-cones-clebsch-cut-schur-quotients.md` | `exposition` | 19 min | 6 | One idea in six places: replace a large object by a smaller one that still answers some question exactly. It runs from al-Ṭūsī's rolling circles through a square of incentres, weighted graphs, the Clebsch graph and Schur complements to shortest routes. |
| 7 | `07-spherical-contraction-dihedral-blocks-resonant-selectivity.md` | `exposition` | 18 min | 5 | What repeated steps do to small errors: an arrow on a sphere whose length nothing corrects, the bounds $\delta/(1-q)$ and $\delta/(q-1)$, slow memories made of a few fading terms, the five blocks of a rule on a chessboard, and pushes that agree or fight. |
| 8 | `08-pushforward-moments-chirality-blindness-and-block-reflections.md` | `exposition` | 15 min | 5 | What small summaries forget: a $d\times d$ table that holds every weighted sum of squared volumes, a chain of matrices that works where the inverse doesn't, determinants that can't see a mirror, a check for block reflections that fails at a zero vector, and why one real multiplier never prefers a wait of 3 or more. |

All eight have `status: draft`, so their pages carry a draft label.

## Figures

There are 39 figures. Each one stands in the section that explains it, and the text sends the reader to it. The post sets where a figure starts, and the reader can change it from there. The code is in `site/js/heroes/`, one file per name.

| Post | Figures, in order |
|---|---|
| 1 | `blow-up`, `walk-triple`, `colour-reach`, `split-class` |
| 2 | `fibre-weigh`, `tesseract`, `witness-limit`, `join-energy`, `deletion-cost` |
| 3 | `port-weights`, `orbit-sweep`, `trap-block`, `traps`, `restart-cost` |
| 4 | `sessions`, `silent-fallback`, `audit`, `wrong-weights` |
| 5 | `golden-clock`, `braille-raster`, `waiting-carry`, `modular-doors`, `null-sieve` |
| 6 | `tusi-coupler`, `incentre-cone-defect`, `heptagon-join`, `clebsch-cut`, `woodbury-schur`, `quotient-lp-bridge` |
| 7 | `llg-sphere-cap`, `banach-escape-gate`, `causal-expsum-kernel`, `d4-isotypic-blocks`, `escapement-resonance` |
| 8 | `cauchy-binet-pushforward`, `faddeev-leverrier-resolvent`, `chirality-reflection-blindness`, `householder-wy-block`, `real-multiplier-obstruction` |

A figure is a `:::figure` block with a number, a name, any starting values, a text description and a caption. The [site notes](../../site/README.md) show the format. The build stops if a number is out of order, a name is unknown or the text never links the figure.

The old `hero:` field is no longer drawn. The build prints a warning if a post still has it, and none of the eight does.

## What was checked

The checks on posts 1 to 4 were run when those posts were written, and the counts below are from those runs. The checks on posts 5 to 8 were run on 24 and 25 December 2026.

**Post 1.** The verifier for $k = 5$ gave the same output in normal and optimised mode. A second verifier, written separately, matched 23 graphs, 6,248,249 tuples and 24,504 patterns. The verifier for $k = 3$ and $k = 4$ also passed.

**Post 2.** The union-closed verifier made 1,490 checks and rejected all 15 damaged inputs. The square-energy verifier made 35,576 checks and rejected all 12. Both Lean files compiled. The earlier bounds the post quotes were read in the papers themselves.

**Post 3.** At commit `21971f5` of Verge, the benchmark output matched its recorded hash. The search tests ran 1,671 checks and rejected all 355 damaged inputs. Lean accepted 128 theorems, none of which uses an axiom.

**Post 4.** The 98 logged runs split into 76 clean passes, 18 fallbacks and 4 hard stops. These were counted again from the logs, as were the session counts.

**Post 5.** Both Lean files in the [study](../../studies/eim1-pisano-clocks-and-waiting-duality/README.md) compile with no `sorry` and no added axiom. The two Python programs pass 37 and 81 checks, in normal, optimised and strict-warning mode. Twelve damaged copies of the programs and their data were all rejected.

**Post 6.** The Python checkers of the studies it links passed again, with 1,315 checks for the incentre square, 5,933 and 295 for the lifted cones, 90,378 for the Schur determinants, 52 for the envelope and 30 for the measurements. Eight Lean files or projects compiled with no `sorry`. The conductances of the incentre square are derived in the post, and `scripts/test_heroes.js` rebuilds the first six networks exactly.

**Post 7.** Both studies it links were run again. The first made 103,414 exact checks and rejected all 395 false statements, and the second made 673 checks for each of three seeds. Both Lean projects compiled with no `sorry`.

The pulse ratios, the crest bound and the relative errors of the fits in post 7 are worked out there, not in the studies, and `scripts/test_heroes.js` checks them.

**Post 8.** Both studies it links were run again. The first made 837 exact checks, and the second made 2,871 for each of three seeds. Both Lean projects compiled with no `sorry`, and the kernel accepted all 15 modules a second time.

Post 8 adds a few statements that aren't in the studies: the reversed order of the block form, the box whose corners look alike, the cross product as a partner, and the size 0.695. `scripts/test_heroes.js` checks them.

## Before removing the draft label

- **Post 1** rests on three pull requests in this repository that are still open: [309](https://github.com/Foundation-0/math0/pull/309), [310](https://github.com/Foundation-0/math0/pull/310) and [311](https://github.com/Foundation-0/math0/pull/311). The post says so, and that text needs changing when they merge. Posts 2 and 4 link code from the last of the three.
- **Post 3** describes [an open pull request in Verge](https://github.com/Foundation-0/verge/pull/34) at one fixed commit. If the code changes before it merges, run the benchmark again and update the commit.
- **Post 5** links the study on `main`, so those links only work once the study is merged. It also links [a pull request with the general versions](https://github.com/Foundation-0/math0/pull/325), which is still open.
- **Post 6** rests on eight pull requests that are still open: [the weighted graphs and the Clebsch cut](https://github.com/Foundation-0/math0/pull/314), [the incentre square](https://github.com/Foundation-0/incentre-lattices/pull/138), [the lifted cones](https://github.com/Foundation-0/definition/pull/13), [the envelope](https://github.com/Foundation-0/continuum/pull/96), [the Schur determinants](https://github.com/Foundation-0/continuum/pull/95), [the measurements](https://github.com/Foundation-0/exact-obstructions/pull/1), [the two loops](https://github.com/Foundation-0/quotient-lp-bounds/pull/22) and [the cubic of Sharaf al-Dīn al-Ṭūsī](https://github.com/Foundation-0/bayt-al-hikma/pull/35). Read the claims again when they merge.
- **Post 7** rests on two pull requests that are still open: [the arrow, the rounding and the fading terms](https://github.com/Foundation-0/math0/pull/329) and [the square](https://github.com/Foundation-0/math0/pull/328).
- **Post 8** rests on two pull requests that are still open: [the sums, the chain and the mirror images](https://github.com/Foundation-0/math0/pull/330) and [the reflections and the pushes](https://github.com/Foundation-0/math0/pull/332).

## After editing a post

```sh
python scripts/build_blog.py
python scripts/test_build_blog.py
node scripts/test_heroes.js
```

The build should print one line and no warnings.
