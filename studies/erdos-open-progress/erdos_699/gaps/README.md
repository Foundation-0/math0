# Exact interval and CRT searches for Erdős #699

These are finite checks of the stated inequality with \(p\ge i\). There is no universal conclusion.

## Checked sets

Each listed value of \(n\) includes every \(1\le i<j\le\lfloor n/2\rfloor\).

- The contiguous range \(4\le n\le10^9\) represents 41,666,666,541,666,666,750,000,000 triples, split across [initial.log](initial.log), [block1.log](block1.log), [block2.log](block2.log), and [block3.log](block3.log).
- The disjoint intervals \([10^{12},10^{12}+999999]\) and \([10^{15},10^{15}+99999]\) appear in [far.log](far.log).
- [wide.log](wide.log) includes all 8,951 integers in eleven further intervals between verified consecutive primes, including both endpoints of each. The widths are 582, 652, 674, 766, 778, 804, 806, 906, 916, 924 and 1,132. The widest interval is \([1693182318746371,1693182318747503]\). No assertion of record status is needed.
- The three finite progressions in [crt.log](crt.log) contain 128 points apiece. For each of the first two, let \(P=2\cdot3\cdot5\cdots29\) be the product of the primes through 29. Impose \((n\bmod P,n\bmod31)=(0,1)\) or \((P-1,0)\). These guarantee at least 30 consecutive composite numbers ending at \(n\). The third progression imposes \(n\equiv2^{24}\pmod{2^{25}}\), \(n\equiv1\pmod{3^7}\), \(n\equiv2\pmod{25}\), \(n\equiv3\pmod 7\).
- [large.log](large.log) covers 128 additional CRT points with \(v_2(n)\in\{61,66,71,76\}\) and \(10^{26}<n<10^{33}\). The exact progression coefficients are in [independently.py](independently.py). Each \(n\) satisfies \(n\equiv1,2,3,5\) modulo \(3^6,5^3,7^2,11\), respectively.

Each triple count is the sum of \(\binom{\lfloor n/2\rfloor}{2}\) over the indicated rows. Many triples are covered by a single argument. No search found a counterexample.

## Why the pruning works

Write \(C(n,k)=\binom nk\). Counting multiples of each prime power in the factorial formula gives
\[
v_p C(n,k) = \sum_{e\ge1}
[\, k\bmod p^e> n\bmod p^e \,].
\]
The summand is the difference of three floors, equal to one precisely when subtracting the remainders requires a borrow. In particular this valuation vanishes exactly when every base-\(p\) digit of \(k\) is at most its corresponding digit of \(n\). A violating digit gives a violating prefix of low digits, and digitwise domination gives domination of every such prefix.

1. For \(i=1,2\) every prime is eligible. If the binomials were coprime, the identity \(C(n,i)C(n-i,j-i)=C(n,j)C(j,i)\) would force \(C(n,i)\mid C(j,i)\), impossible by strict increase in the upper argument.
2. If a prime \(P\le n\) satisfies \(i>n-P\), then \(P>n-i>j\) and \(n\bmod P=n-P<i<j\), so it divides both. The C++ search takes the latest prime at or before \(n\). The segment prefix is checked to contain such a prime. Every composite position since that prime is eligible for the search, including interior points of a gap.
3. Fix an interval \([L,H]\) of remaining values of \(i\). For \(0\le r<L\), take a prime power \(q=p^a\parallel n-r\) with \(p>H\) or \(p=H, a\ge2\). Then \(p\ge i\), \(q>i\), and \(n\bmod q=r<i\). This is already a witness for the first binomial. If \(j\bmod q>r\), the same power forces a carry for the second. Hence each failure among these \(i\) requires \(j\bmod q\in\{0,\ldots,r\}\) for **all** these powers. Distinct constraints use distinct primes, because \(0\le r<L\le p\).
4. At \(L=H=i\) this list contains every possible eligible prime for the first binomial. For \(p>i\), a borrow occurs precisely when \(n\bmod p<i\). For \(p=i\) the first digit cannot cause a borrow. At higher powers, some borrow occurs precisely when \(n\bmod p^2<p\), equivalent to \(p^2\mid n-r\) for some \(0\le r<i\). This distinction retains the equality cases, including \((28,5,14)\).

In [search.cpp](search.cpp), the initial interval is \([3,\min(n-P,\lfloor n/2\rfloor-1)]\) when nonempty. A proof for every \(j\in[L+1,\lfloor n/2\rfloor]\) with the shared list suffices for every \(i\) in the interval. All constraints with \(r=0\) combine into divisibility by the product of their powers. The remaining constraints are imposed recursively. Given \(j\equiv a\pmod m\), \(0\le a<m\), the extension for residue \(d\) modulo \(q\) is
\[
 a+m\big((d-a)m^{-1}\bmod q\big)\pmod{mq}.
\]
The search discards a class only if it misses the allowed interval. It can stop imposing constraints at any level to check the remaining arithmetic progression explicitly by base-\(p\) digits for the entire shared list. If work would be large or some \(j\) survives, a nonsingleton interval bisects. At a singleton the explicit check is mandatory if a class survives. A singleton failure stops the program with the triple.

Factoring uses a segmented sieve and all primes through an upper bound for the square root of the segment end. Any leftover is either one or a prime. For the hard-coded runs \(n<2\cdot10^{15}\). Products from a CRT extension of \(m\le n/32\), or a product of two residues, fit within 128 bits. The initial modulus divides \(n\), and the progression step can be capped at \(n\) because the upper endpoint is smaller. The total triple counts also fit in 128 bits. All decisions use integers.

## Very large points and independently checkable evidence

[large.py](large.py) and [independently.py](independently.py) both read [lucas.json](lucas.json). Its first element gives, for each prime other than 2, a witness \(g\) and the full list of prime factors of \(p-1\) with repetition. The second contains the 128 rows, each listing \(n\), a prime \(P\) near \(n\), and factor lists for \(n,n-1,n-2\). There is no need to prove \(P\) is the closest prime. The generator uses GNU factor as a source of hints. Both checkers prove all needed primality and factorization claims from the integer data alone.

For a putative prime \(p\), a unit \(g\) with \(g^{p-1}=1\pmod p\) and \(g^{(p-1)/q}\ne1\pmod p\) for every prime \(q\mid p-1\) has exact order \(p-1\). Thus all \(p-1\) nonzero residues must be units, proving primality. Checking the factors in increasing order supplies the induction from 2. The first verifier checks the stronger coprimality condition on each difference from 1.

For all these cases the interval \([3,n-P]\) is eliminated using only the three rows \(r=0,1,2\) and primes strictly larger than \(n-P\). The first checker uses recursive CRT and truncates once the modulus exceeds \(n/2\). The second forms the full product of moduli, confirms it exceeds \(n\), and sums CRT basis vectors for every allowed residue choice. Its [log](independently.log) records 50,940 such combinations, zero survivors, and 48 rejections of corrupt witnesses consisting of 16 shortened orders, 16 truncated factorizations and 16 invalid upper primes. The separate checker covers only these 128 cases.

## Reproduction

Run in this directory with Bash, Python 3.10 or later and GNU C++20.

```sh
g++ -O3 -std=c++20 search.cpp -o search
for mode in initial block1 block2 block3 far crt wide; do ./search "$mode"; done
python3 -I -B large.py
python3 -I -B independently.py
```

To compare C++ outputs byte for byte under standard, warning and native builds, run `./replay.sh normal warning native`. Each build uses at most three concurrent C++ processes. The Python checks compare isolated, optimized, warning-as-error and double-optimized runs. Regeneration with `python3 -I -B large.py generate` is optional and overwrites the certificate.
