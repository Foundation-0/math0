# Fibre searches in C

Both programs use exact 64-bit integer arithmetic and count indices $0\le n\le p-1$, so their maxima are $M_0(p)$, which may exceed the positive-index maximum $M(p)$ by one.

* [maxfiber.c](maxfiber.c) prints the largest fibre of $n!\bmod p$ and its indices for one prime. [maxfiber_records.txt](maxfiber_records.txt) is its output at the 13 record primes of OEIS [A060427](https://oeis.org/A060427), from $11$ to $169916011$. The k = 15 and k = 16 entries, $34614961$ and $169916011$, are records found by Paul J. Lee ([repository](https://github.com/Paulee314/erdos1056)) and are only reproduced here. The full run takes a few seconds and about 170 MB of memory.
* [survey.c](survey.c) histograms $M_0(p)$ and the size of the fibre of $1$ over all 33,858 primes $5\le p\le400000$. [survey_400000.txt](survey_400000.txt) is its output (about 75 seconds): the maximum is 13, attained at one prime, and 460 primes attain their first maximal fibre at residue $\pm1$.

To rerun, from this directory:

~~~sh
cc -O2 -o /tmp/maxfiber maxfiber.c
for p in 11 17 23 71 599 3011 27901 52163 778699 2374649 10428007 34614961 169916011; do /tmp/maxfiber $p; done | diff - maxfiber_records.txt
cc -O2 -o /tmp/survey survey.c
/tmp/survey 400000 | diff - survey_400000.txt
~~~

The tuples in [../checks/records.txt](../checks/records.txt) are checked by two independent programs in `replay.sh`; these searches add only the maximality of the fibres at the record primes and the survey distribution, each from a single implementation. No search for the next record (18 equal factorials) was attempted; a random-allocation estimate puts it at about $e\cdot18!\approx1.7\times10^{16}$ modular steps.
