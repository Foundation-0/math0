# Erdős #1160

Solved, by [Aydin Heugh, v5](https://doi.org/10.5281/zenodo.24912759), whose manuscript proves for every $m\ge0$ and $1\le n\le2^m$ that $g(n)\le g(2^m)$, where $g(n)$ is the number of groups of order $n$ up to isomorphism. The all-orders theorem and its structural method are Heugh's. [Su and Xia, Corollary 8.10](https://arxiv.org/html/2610.11092v1) and [Li and Qiao, Corollary 1.5](https://arxiv.org/html/2610.14509v3) give the comparison for all sufficiently large exponents, without an explicit threshold. This folder is an independent line-by-line audit of v5 and a quantitative hardening of its even mixed-order range, with two fresh exact implementations and Lean 4 kernel checks of the arithmetic. No priority is claimed for anything here.

Heugh's manuscript states (line 755 of v5) that no human expert had reviewed the proof at the time of writing. The audit below is a careful mathematical reading with machine-checked parts, not an expert referee report, and it has not itself been refereed.

## Main results

Write $b(k)=g(2^k)$, binary logarithms throughout, and $c=\lceil\log_2 q\rceil$ for an odd part $q$.

| Scope | Result | Notes |
|---|---|---|
| Heugh v5, every line | No missing order, failed essential constant or substantive gap. Four literal statements need qualification, none of which changes a charge, a computer-check input or the theorem (listed below). | [ROOTS.md](ROOTS.md), [CHIEF.md](CHIEF.md), [PRIME.md](PRIME.md) |
| $k\ge13$, $n=2^aq\le2^k$, $a\ge1$, $q=3$ | $11\,g(n)\le b(k)$ | [SMALL.md](SMALL.md) |
| same, $q\in\{5,7,9,11,13,15\}$ | $25\,g(n)\le b(k)$ | [SMALL.md](SMALL.md) |
| same, $q\ge17$ | $1024\,g(n)\le b(k)$ | [CHIEF.md](CHIEF.md) |
| $n=98304=3\cdot2^{15}$ | $1000\,g(98304)\le54\,b(17)$, so $g(98304)$ is at most $5.4\%$ of $g(2^{17})$; the deposited table gives $96.979542\%$ | [SMALL.md](SMALL.md), [early.txt](early.txt) |
| Two-step growth, $a\ge64$ | $b(a+2)^{28}\ge2^{a^2+28}\,b(a)^{28}$ | [ROOTS.md](ROOTS.md) |
| All odd $n$, all $n\le2^{12}$, all powers of two | $g(n)\le g(2^k)$ at the least endpoint, independently of the conclusion of v5; at the one order below 4096 missing from the catalogues, $g(3072)\le21905225344632268945<1057757010876089922270\le b(12)$ | [catalogue](catalogue/README.md) |

The three rows for $k\ge13$ are upper bounds on competing counts at every endpoint, not optimal constants. Together with the $k\le12$ certificate, the odd-order argument and dyadic cancellation they reproduce the full comparison; that conclusion is credited to v5, whose structural lemmas the argument shares.

### Qualifications to the v5 text

* **Lines 123–130.** The Gaussian lower bound needs $0\le k\le n$; with the separate zero convention the unqualified statement fails at $[0;1]$. Where the relative plane need not exist, use the absolute branch.
* **Lines 559–564, 573–580.** Apply the logarithmic index estimate only when $D(d)-t\ge3$, otherwise use $I\le2^{d^2}$, which is what the program does. A negative equivariant saving may be replaced by zero.
* **Lines 775–776.** An arbitrary detecting space need not have dimension at most $\mu$ (the full top of $C_4\times C_2$ is a counterexample to that reading); the argument proves exactly the bound on the **minimum** dimension.
* **Line 1169.** "Every Sylow subgroup $S$" must mean the Sylow 2-subgroup; an all-primes reading fails already for $C_3^2$, and only the prime two is used.

Lines 35 and 61 also read most naturally as statements about exponents of 2-parts rather than bit lengths. Line numbers refer to `pdftotext -layout` of the v5 PDF, numbered with `nl -ba`.

### How the bounds work

* For $q<17$ a mixed order is charged against central-extension weights at the least dyadic endpoint, as in v5. The ternary case pays for normal sign actions with actual orbit sizes of quadratic forms, lifts outside inflation and subspace counts inside each class-two root, using only the totals through 512 and the rank-seven count 1,139 at order 512. That is where $3\cdot2^{15}$ drops from $96.98\%$ to at most $5.4\%$.
* For $q\ge17$ a chief-series count builds each group from elementary abelian layers. Gaussian rank jumps are absorbed by Frattini depth charges, a cubic bound handles odd extensions, and radical-free seeds are bounded through Kimmerle–Lyons–Sandling–Teague, Mazurov–Zenkov and Glasby–Praeger–Rosa–Verret. The resulting factor 1024 no longer needs the width-five SmallGroups census.
* The growth inequality uses Heugh's relative mass, unmarked root bound, high-rank estimate and rectangle method with changed estimates, giving a quadratic exponent for every $a\ge64$.
* For $k\le12$ the catalogue certificate compares published group counts with Higman's lower bound $E(k)$ for $b(k)$. At 3072 it splits by Sylow structure and counts outer actions of $S_3$ on a kernel of order 512 without knowing $g(2048)$. Odd orders use the odd-order theorem, a chief-series bound (1) and a finite shape traversal for $13\le k\le60$; prime powers use a central-line peeling bound.

### What remains

The argument never invokes the conclusion of v5, but it shares major mathematical lemmas with it, so its independence is from that conclusion and from the certificate code, not from Heugh's method. The full chief-series and cohomology arguments, the small-group and simple-group input classifications and the derivation of input counts remain paper or executable proofs; the Lean files check their arithmetic and conditional reductions only. The GAP classification of small quotient inventories was not repeated from scratch, only replayed from the deposit. The two implementations share the specification and catalogue facts, and the exercise was not blinded.

## Exact experiments and verification

Run from this directory with Python 3, and optionally Lean 4.37.1 (core only, no Mathlib) and network access for the two public tables.

~~~sh
./replay.sh                       # three-mode sweeps, controls, Lean input tables, odd bands
./replay.sh --catalogue --lean    # also the k <= 12 certificate and the Lean kernel replays
~~~

Each Python check runs under `python3 -I -B`, `-I -O -B` and `-I -B -W error`, and outputs are compared byte for byte with the stored tables and across modes; the run fails if any bytecode is written. The full run with both options took under ten minutes on a 16-thread laptop; its transcript is [logs/replay.txt](logs/replay.txt).

| Check | Scope |
|---|---|
| [early_a.py](early_a.py), [early_b.py](early_b.py) → [early.txt](early.txt) | Ternary normal-action payments for $11\le a\le63$, including 98,304 |
| [small_a.py](small_a.py), [small_b.py](small_b.py) → [small.txt](small.txt) | Odd parts 5 to 15 from $a=13-c$ through 35, then the middle range |
| [growth_a.py](growth_a.py), [growth_b.py](growth_b.py) → [growth.txt](growth.txt) | The two-step growth inequality and its low-rank subdivision |
| [wide_a.py](wide_a.py), [wide_b.py](wide_b.py) → [wide.txt](wide.txt) | Chief-series charges for $q\ge17$, polar box test, inventory tests |
| [controls.py](controls.py) | 34/34 arithmetic and algorithm substitutions detected; AST scan of the eight engines: zero bare assertions, zero floats, true division only in `growth_a.py` and `wide_a.py`, where each has a `Fraction` operand |
| [early_lean.py](early_lean.py), [bridge_inputs.py](bridge_inputs.py) | The numerical tables inside `lean/Early.lean` and `lean/Bridge.lean` equal the oracle outputs |
| [catalogue/](catalogue/README.md) | Two oracles for the $k\le12$ certificate, two for the 77,574 odd shape/endpoint pairs, 32/32 controls |

The `_a` and `_b` files are separate implementations with no shared modules. The larger sweeps check each inequality during execution and report coverage and selected extrema; they do not store a witness for every interior point.

### Lean

[lean/check.sh](lean/check.sh) compiles each module with core Lean 4.37.1, replays it with `leanchecker --fresh` and lists the axioms of every declaration; all report only `propext`, `Classical.choice` and `Quot.sound`, with no proof holes, added axioms or `native_decide`. Kernel replay does not certify the interpretation of the natural numbers as group counts.

| Module | What the kernel checks |
|---|---|
| [Finite.lean](lean/Finite.lean) | The numerical comparison at 3072, the dyadic extension step given its count hypotheses, and the cleared-denominator odd tail for $k\ge61$ |
| [Early.lean](lean/Early.lean) | The rank payment rule for arbitrary lists, the 53 ternary input comparisons including 98,304, and the resulting conditional bound |
| [Growth.lean](lean/Growth.lean) | The high-rank arithmetic, the low-rank normalised inequality with coverage of the subdivision, and the combination of the two quarter budgets |
| [Wide.lean](lean/Wide.lean) | Cleared infinite margins, the polar box test, initial maxima against endpoints, both exceptional rank recurrences, rank summation, quadratic vertex and 59 inventory tests |
| [Bridge.lean](lean/Bridge.lean) | The other 160 exact early ratios, reserve aggregation, the Arf recurrence, finite cover by subobject completions, the pullback obstruction, tail margins and the conditional least-endpoint reduction for mixed orders |

## Problem record and prior work

The [problem page](https://www.erdosproblems.com/1160) and [forum thread](https://www.erdosproblems.com/forum/thread/1160) give the statement; Blackburn, Neumann and Venkataraman (Question 22.16) note that the attribution to Erdős or Higman is uncertain. The statement is in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/pull/7688).

The all-orders proof is [Heugh v5](https://doi.org/10.5281/zenodo.24912759) (manuscript and supplement, deposited 7 December 2026). Its unmodified arithmetic checks and `catalogue.g` were replayed during the audit; neither those scripts nor the manuscript are redistributed here, and neither oracle reads them. The eventual results are [Su–Xia](https://arxiv.org/abs/2610.11092v1) and [Li–Qiao](https://arxiv.org/abs/2610.14509v3). Group counts through 2047 come from [OEIS A000001](https://oeis.org/A000001/b000001.txt) and above that from [Horn's catalogue](https://groups.quendi.de/), which incorporates [Burrell's count at 1024](https://doi.org/10.1080/00927872.2021.2006680). Classical inputs are Higman, Sims, Pyber and the external theorems cited by line in the notes.
