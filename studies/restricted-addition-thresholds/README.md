# Exact thresholds for sums of distinct integers

There is a set of positive integers for which five terms suffice to make every sufficiently large integer if repetitions are allowed. Requiring distinct terms raises the minimum to **35**. Even all sums of up to 34 distinct terms together miss arbitrarily long intervals. Changing finitely many elements preserves both thresholds.

The construction works at every ordinary order $h\ge5$. For each set in the family, sums of exactly $k$ distinct terms cover every sufficiently large integer precisely when $k$ reaches the threshold or exceeds it. The same threshold governs bounded gaps.

| Ordinary order | Least number of distinct terms |
| --- | ---: |
| 5 | 35 |
| 6 | 386 |
| 7 | 62,162 |
| 8 | 1,908,230,138 |

[Findings](FINDINGS.md) gives the recurrence, its proof and the scope of optimality. The [research report](REPORT.md) identifies the earlier bounds and explains the search. The exact values above give lower bounds for the maximum over all sets.

## Reproduce the checks

From this directory, run the following commands with Bash, a C++20 compiler named g++, Python 3.10 or later and the standard library.

```sh
sha256sum --strict -c SHA256SUMS
./verify.sh --finite-only
```

The finite checks run on one CPU thread at a time. Both Python programs repeat the search in isolated, optimised and warnings-as-errors modes. The runner compares their output byte for byte with the stored results.

Run `./verify-lean.sh` for the formal proof, or `./verify.sh` for both stages. The proof uses Lean 4.37.1 with only `import Init`. The script expects a Linux user session with systemd and cgroup v2, the pinned toolchain and `leanchecker` in `$HOME/.local/bin`. It limits each build and replay to 470 MiB and disables swap for those processes.

## Inspect the evidence

- [Formal proof](lean/Threshold.lean) includes the general construction, stability under finite changes, the two concrete examples and the optimal choice of radix.

- [Search result](evidence/search.txt) gives the number of candidates, best surplus and winner count, followed by the first missing value and the winning denominations.

- [Payment intervals](evidence/tiles.txt) give the first and last targets in each group, then the large denominations to use. At most four terms are needed once the small ones are added.

- [Family data](evidence/family.txt) lists ordinary order, width, total weight, number of denominations, surplus, distinct threshold and the earlier explicit lower bound.

- [Finite checks](evidence/finite.txt) and [build and kernel replay](evidence/lean.txt) record the verification runs.

