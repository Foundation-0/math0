# Flat Hadamard rows and arithmetic derivative cycles

## How many rows can one column operation flatten?

The best row of the matrix $H_3$ of [the census](orbits.md), in its constructed order (intended to be Sloane's had.16.3, not compared with his file), beats the best Sylvester row by a factor $31/15$ in merit. A single row can be changed to any sign sequence by signing the columns. Requiring **one operation for every row** reverses the comparison.

* [The order-16 census](orbits.md) minimises the largest aperiodic sidelobe energy over all rows and all signed column permutations. The five class minima, in the order of Sloane's list (see [orbits.md](orbits.md)), are **40, 40, 48, 56, 52**. Every one of the 304 global minimisers admits a common Golay signing. Doubling gives two inequivalent families with explicit norm bounds at every order $16\cdot2^t$.
* [The continuous peak](peak.md) minimises the maximum squared modulus over all rows and the entire circle. At order 16 the answer lies strictly between $31591075/10^6$ and $31591076/10^6$. Exactly four row sets attain it up to row signs. All four also attain the fourth-moment optimum.
* [Eight larger examples](paley.md) distinguish two classes at each of orders 20, 24, 28 and 32. These are comparisons in specified coordinates. The sixth moment gives improved lower bounds on the mean modulus.
* [The asymptotic transfer](flat_lift.md) takes one short sign polynomial to about $\tfrac12\log_2 N$ simultaneous rows of **any** sufficiently large Hadamard matrix of order $N$. Its proof uses the pattern counts of columns up to sign. Tensor powers allow more than any fixed power of $\log N$ rows, with a choice of permutations depending on $N$.

[Erdős 1150](https://www.erdosproblems.com/1150) asks for a fixed relative lower gap on the maximum of every real sign polynomial of degree $n$. It is listed as open at erdosproblems.com, and this directory does not settle it. The transfer is unconditional. Its consequences for maxima and flatness of Hadamard rows assume a seed, a sign polynomial of length about $N$ with maximum $(1+o(1))\sqrt N$, or with $|P|/\sqrt N\to1$ uniformly. Such a seed is neither proved nor referenced to a checked source here. A one-sided seed for infinitely many lengths would by itself answer 1150 negatively, since $\sqrt{n+1}/\sqrt n\to1$, so the transfer adds nothing to that question. The [seed hypotheses](flat_lift.md) are stated there. The explicit doubling families have limiting merit factor three. They do not supply that input.

## How many primes can a two-cycle have?

For [Erdős 307](https://www.erdosproblems.com/307), the reciprocal sums on two prime sets must multiply to one. Taking products $A,B$ of the primes gives exactly $A'=B,\ B'=A$ for the arithmetic derivative on squarefree members.

| Size of one set | Previous total in [Bonfioli, v1.78.4](https://github.com/ElVec1o/erdos307/blob/v1.78.4/paper/erdos307.tex) | Total required here |
|---|---:|---:|
| 3 | 211 | **at least 213** |
| 4 | 66 | **at least 70** |

[The finite proof](splits.md) varies the rational reference in Wang's continued-fraction argument as omissions become known. A denominator bound tests whole families of possible large prime factors. Neither lower bound assumes a height cutoff on a solution. The existence problem remains open, including the general case of 61 primes.

[The counting argument](layers.md) bounds the number of such cycles with both members at most $Y$ by $Y\exp(-(1-o(1))\sqrt{\log Y\log\log Y})$. It also treats the two square conditions on $AB$ and identifies the main family for the unrestricted minus condition. These are asymptotic estimates. The code checks finite identities and examples, while the analytic arguments require mathematical review.

## Reproduction

Use Python 3.11 or later with the standard library. Run from this directory.

```sh
python -I -B check.py > first.json
python -I -O -B check.py > optimised.json
python -I -B -W error check.py > warnings.json
cmp first.json optimised.json
cmp first.json warnings.json
```

Each command runs five pairs of independent programs. Each pair must agree byte for byte on its full JSON report. No oracle imports its counterpart or reads its output. The two methods for each result are described in the linked proofs. The runner also compares the original matrices, random-sign mean, Rudin–Shapiro and Barker controls, and tests the two prime equations separately, including a unit in the relaxed problem. It checks the Euclidean gap against small exhaustive minima and the square identities through 10000.

Finally the runner makes 16 in-memory source mutations. A changed result on the targeted test or an explicit mathematical rejection detects the edit. Syntax errors and unexpected exceptions fail the run. The output records the individual checks, witnesses and digests. The programs need no network access.
