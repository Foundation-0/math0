# Erdős #273

Open. Is there a finite covering system using distinct moduli of the form $p-1$ with $p\ge5$ prime? Neither existence nor impossibility is settled here. The results below are necessary conditions on any solution, a complete cover of one parity, and an explicit trial that leaves under one percent of the integers uncovered.

The target is a **finite** list of pairs $(m,a)$ with pairwise distinct $m\ge4$, $m+1$ prime, every integer lying in some class $a\bmod m$. Overlaps are allowed. Finiteness makes coverage of one LCM period equivalent to coverage of $\mathbb Z$; allowing $p=3$ introduces modulus 2 and changes the problem, as in Selfridge's example. The [formal-conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/273.lean) agrees.

## Parity splitting and a complete half-cover

Write $m=2q$, $a=2b+e$. Then $2x+e\equiv 2b+e\pmod{2q}$ exactly when $x\equiv b\pmod q$, so every class lives inside one parity. The problem is therefore equivalent, in both directions, to two finite covers of $\mathbb Z$ by **disjoint** sets of $q\ge2$ with $2q+1$ prime, at least one of them avoiding $q=2$. [Reduction.lean](half/Reduction.lean) proves the equivalence.

[126 explicit pairs](half/rows.txt) solve the single-cover problem with every $q\ge3$, maximum 226800 and LCM $381024000=2^8 3^5 5^3 7^2$. Doubling both columns covers exactly the even integers. [Half.lean](half/Half.lean) proves coverage of every integer, distinctness and primality for this one cover. Two Python verifiers with different complete partitions ([tree.py](half/tree.py), 906 leaves; [fibres.py](half/fibres.py), 840 lifts of each of 453600 representatives) agree, and both reject all 40 [controls](half/controls.py). The other parity cannot reuse any of these moduli, and nothing forces this particular list in a hypothetical solution.

## Necessary conditions on any solution

| Result | Proof |
|---|---|
| Some successor prime $p>300000$. For all 25,995 admissible moduli up to this cutoff the loss bound is $11998389115398/12000000000000<1$. | [Conditioning modulo 12](bellman/README.md), refining the [distortion argument](distortion/README.md) (two implementations) that gave $p>70000$ |
| No 19-smooth period works, with arbitrary exponents. Some prime $r\ge23$ has $\sum_{P^+(m)=r}r^{-v_r(m)}\ge1$, so at least $r$ moduli have largest prime factor $r$. | [Smooth calculation](bellman/smooth.log), [tail](bellman/tail.log), [CRT lifting](distortion/README.md) |
| $L>10^{14}$ and $\omega(L)\ge8$ | [Two exhaustive period bounds](period/README.md), [bounds by number of prime factors](lifting/README.md) |
| $\sum_m 1/m>1+4\cdot10^{-45}$ | [Overlap calculation](budget.md), via [Filaseta and Kalogirou, Lemmas 1 and 2](https://arxiv.org/pdf/2407.15280v1#page=6) |
| Two extension families of the half-cover cannot finish | [Branch and bound](construction/README.md) for $B=762048000$ and $B=9979200$ |

## Bellman comparisons and where they stop

A Bellman root value below one would prove nonexistence; a value above one is inconclusive. For the tested schedule the combined comparison divided by two lies rigorously between $1.1761837649330014435299433$ and $1.5299636149835471132663928$, and every one of 256 parity splits exceeds one ([proof, sieve and cubic tilt](tail/README.md), [split table](tail/parity.tsv)). Retuning cannot rescue it. For **every** common schedule in increasing whole-prime blocks the comparison is at least $20000001585518679869584328/(2\cdot10^{25})$ ([finite obstruction](tail/barrier.log)). On the original moduli and the half-cover's block order the unconditioned comparison is at least $1.010000255350$ ([second comparison](independent/README.md)). These obstruct the specified comparisons only. A sharper estimate using the exact allocation of large moduli, or a different order, is not excluded.

## Lifting holes with fresh primes

Because $d\mid D$ makes a target class constant modulo $d$, a fresh prime $r$ with at least $r$ eligible divisors $d\mid D$ (each $rd+1$ prime) clears one hole at period $rD$. A 7-split leaves exactly one branch at period 60 and an 11-split finishes it at period 420, on actual integer classes ([balanced two-parity example](lift/example.log)). [Lift.lean](lean/Lift.lean) proves six lemmas: `selectChild`, `singleLift`, `distinctRoots`, `partialLift`, `Tree.sound` for finite trees of unbounded depth, and `forest`, which turns designated classes covering both parities into an ordinary system of distinct admissible moduli. The global conclusion is conditional: existence of the table and trees remains a hypothesis.

The strategy has a ceiling. Over a 19-smooth base, under the stated prime-reuse rules and even with four roots per external prime at unbounded depth, the combined loss bound is $999589452654/10^{12}<1$ ([restricted tree obstruction](lift/README.md)). At base $381024000$ exactly 30 fresh primes have at least $r$ eligible divisors; at the half-period $4989600$ of the direct base below the count is 20, against 911581 uncovered base residues across both parities ([capacities](lift/capacities.log)). A general cover could reuse a prime across targets or let leaves cover integers outside their branch; the theorem limits neither.

## A trial with under one percent uncovered

[35,443 base rows](construction/best.txt) plus 3,243,591 added CRT rows give **3,279,034** distinct admissible moduli. The first uncovered nonnegative integer is 43, and the exact uncovered fraction $N/L$ satisfies

$$
9993616362647547486032\le 10^{24}N/L<9993616362647547486033,
$$

about **0.99936164%**, down from 1.35599027% for the base rows alone. The added rows use $m=rd$ for primes $4999<r\le10^7$ and even $d\mid 4680$ with $rd+1$ prime ([construction and exact recount](cover/README.md)). A second implementation reconstructs all 4680 bins and the exact numerator, period and parity counts; the row audit gives a directed interval without the large products, and 40 [negative controls](cover/controls.log) test the row checker. This certifies an **incomplete** list. Arbitrarily small positive uncovered density is easy by random placement, since $\prod_m(1-1/m)\to0$. The problem asks for zero with a finite list.

## Reproduction

`bash check.sh` checks the half-cover in all three Python modes, regenerates and checks the Lean sources, and runs the prime-range and smooth-period implementations; `bash check.sh all` adds the C++ period, support and orbit exclusions and the exact GMP count of the base trial. `bash replay.sh all` runs the Bellman bounds, schedule barriers, lifting checks, Lean lemmas and the sub-1% recount. The added rows (47 MB) and their four exact integers (17 MB) are omitted; [cover/regenerate.sh](cover/regenerate.sh) rebuilds them deterministically in several minutes and checks them against [cover/OMITTED.sha256](cover/OMITTED.sha256), and `replay.sh` calls it when they are absent. Lean files use Lean 4.36.0 with the Mathlib pinned in [../lean-env](../lean-env) (`lake exe cache get` there once), overridable with `PACKAGES`. The author reports that the axiom reports list only `propext`, `Classical.choice` and `Quot.sound`; no Lean transcript is committed, so the drivers compare Lean output only if such a transcript is added (otherwise they print it).

The forum discussion (posts 9177, 9218, 9222 on parity and exclusions through $L<8\,000\,000$; post 7483 on shifted-prime ranges through 877) is background only; no proof here depends on it. Each analytic bound has a single implementation unless stated. No claim of priority is made.
