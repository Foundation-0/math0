# Certificate records

Run `python3 -I -B verify.py --export "$out"` with an output directory.
The C program reads `records.txt` on standard input. Each line starts with
one tag followed by space-separated unsigned decimal integers below $2^{128}$.
Output is one JSON array per line, for example `["Q",1]` for an accepted
quality comparison. A zero verdict rejects a claim. A malformed number,
unknown tag or more than 14 fields stops the stream with status 2.
The reference stream is `expected.jsonl`.

For comparisons, 0 means less, 1 equal and 2 greater. Write `t` for the
four fields of a [tower](README.md#comparing-towers-without-evaluating-them).
In this protocol the top is at most $2^{128}-2$, leaving one bit-length
increment available. The Python comparator also handles larger tops.

| Tag | Fields | Check |
|---|---|---|
| T | `t t order` | Compare arbitrary supported towers. |
| H | `n s t t t` | Verify all three formulae, their order and a lower bound on two logarithms. $1\le n<2^{64}$. Use $s=1$ for source parameters, 0 for normalised. |
| O | `r3 r4 r6 order34 order46` | Check the residues, floating collapse and exact comparisons at normalised index 1. |
| S | `index code lines slots` | Check a zero-based row of the ledger against its reviewed label, line count and slot count. |
| D | Seven successor masks | Bit $j$ of row $i$ denotes a cover from $i$ to $j$. Check the transitive closure, antisymmetry and minimality. |
| Q | `a b R p q order` | Recompute the radical and compare $(a+b)^p$ with $R^q$. |
| F | `a b R k f N 6 raw minimal N6 order` | Check the conductor and both discriminants. Compare the minimal discriminant with $N^6$. Each of the last three quantities before the order takes two fields, low 128 bits first. |
| R | `which q` | Compare $q-1$ and $q$ with the Voutier (0) or Easton (1) strict crossing. $1\le q\le2^{36}$. |

The labels in order are `UNMATCHED_OPEN`, `STRONGER`, `EQUIVALENT_UP_TO_PARAM`,
`WEAKER_TOWER_HEIGHT` and `MISNOMER_DETECTED`. The graph lists the three
bounds in increasing order, then entireness, regularity, pole exclusion
and zero exclusion. The last three refer to the open strip off the critical
line. The text audit and construction of the truth sets run in Python.
C checks the resulting classifications and cover diagram.

For Q and F require positive coprime summands with $a+b<2^{33}$.
For Q take $1\le p\le10$ and $1\le q\le16$. After cancelling the common
divisor of the exponents each power must fit in 1,024 bits. For F,
$k=v_2(ab(a+b))$ and $f=v_2(N)$. Each of the three split integers must fit
in 256 bits. The reader uses exact 128-bit products of 64-bit digits and
rejects excess carries. Only the overflow demonstration uses floating point.

## Timing

`--bench` reads [a separate batch](verify.py) from `bench.txt`. It measures
CPU time for repeated verification after parsing, with one check per record.
There are 256 blocks of H, T, S, D, Q and F, giving 32,001,024 checks over
20,834 passes. The index, tower order, ledger row and ordered summands vary.
The arithmetic inputs are small, with sums at most 35. The measured rate
covers this mix. Factoring large inputs, checking long powers, downloading
files and compiling Lean have different costs.

The correctness run includes the large powers, all matched controls and
every negative record. Its verdict digest excludes timings and compiler
diagnostics. The full report also includes Python-only calculations such as
the rational quality intervals and continued fraction prefixes.
