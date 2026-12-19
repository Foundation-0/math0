# A partial system with less than one percent uncovered

The exact trial consists of [35,443 base rows](../construction/best.txt) followed by [3,243,591 added rows](big.rows). In the first file the columns are modulus and residue. In the second each triple \(r,d,a\), in position \(j\) starting from 0 within its group of equal \(r\), specifies
\[
 m=rd,\qquad x\equiv a\pmod d,\qquad x\equiv 32+j\pmod r.
\]
Equivalently take residue \(a+d((32+j-a)d^{-1}\bmod r)\). Thus both files together specify a concrete list of 3,279,034 ordinary congruences. The first missing nonnegative integer is **43**. The new class for \(r=5003,d=2\) covers 32.

The original base is \(B=9979200\). Write \(D=4680=360\cdot13\). For each prime \(4999<r\le10^7\) use all even divisors \(d\mid D\) for which \(rd+1\) is prime. Exactly 1,587,045 of the new rows have both 13 and \(r\) outside \(B\). No new modulus can collide with the old ones or with a row using a different \(r\), since \(r\) exceeds all old prime factors and all \(d\). Within one group the divisors are distinct. The shift 32 and distinct indices assign different colours modulo \(r\) independently of base agreement. The largest group has 14 rows.

## Placement and counting

The generation path starts with project.cpp, adapted from the base counter. It enumerates 911581 base holes modulo \(B\). For each hole \(x\) and each old external prime \(s\), a row \(m=sf\), \(f\mid B\), with residue \(u\) matching \(x\bmod f\) forbids one colour \(u\bmod s\). Count distinct forbidden colours. Multiply the numbers of free colours over all \(s\ne13\), keeping the actual free colours at 13. Each such colour gives a bin \(y\bmod D\) by CRT with \(x\bmod360\). In project.dat the first line is the old period \(L_0\) and the following 4680 integers are the resulting counts \(N_y\) in order from \(y=0\). Their sum and the period reproduce the old exact count. The independent verify_project.cpp groups old rows by divisor and residue, visits each hole, and checks every bin.

In extend.cpp the successor sieve rejects composites by marking the solutions of \(rd+1\equiv0\pmod t\) for primes \(t\le\sqrt{1+10^7 d}\), preserving equality \(rd+1=t\). For each \(d\) select the residue of highest estimated remaining weight, breaking ties by the smallest residue and refreshing after about one percent growth in \(r\). The first \(d=2\) is set to zero. Weight estimates use downward-rounded integers scaled by \(2^{63}\) and affect choices only.

For bin \(y\) let \(c_r(y)\) count rows in the group agreeing with \(y\bmod d\). Since colours within each group differ, the exact count and a period are
\[
 N=\sum_{y=0}^{4679}N_y\prod_r(r-c_r(y)),\qquad L=L_0\prod_r r.
\]
The products use all 663910 primes in range, including 2308 with no rows. Hence \(L\) is a convenient period and need not be minimal. The four lines of [big.count](big.count) are \(N,L,N_{\rm even},N_{\rm odd}\). The last two terms count holes in the corresponding parity of the full period. In particular
\[
 9993616362\le 10^{12}N/L<9993616363.
\]

## Independent checks

The second calculation uses verify_project.cpp, audit.cpp and recount.cpp. The row audit verifies the old moduli by trial division and the new primes \(r\) by Eratosthenes. It checks \(n=rd+1\) by finding \(b\) with \(b^r\equiv1\bmod n\) and \(\gcd(b-1,n)=1\), or by trial division. In the former case every prime factor of \(n\) is 1 modulo \(r\), by the order of \(b\). Two such factors would give \(n\ge(r+1)^2\), impossible since \(d<r\).

The audit checks 0 through 55 directly and multiplies the survival fractions using a \(10^{24}\) grid rounded down. Each rounding contributes at most one unit to the final error since later multipliers are at most one. Its [interval](audit.log) is independent of the large integer product computation. The separate recount reads the checked triples, uses binary carries to multiply the numbers of allowed colours, and compares the four large integers. The 40 negative controls feed malformed prefixes to the row audit and check the precise rejection reason for duplicate divisors, out-of-range residues, composite outer factors and composite successors.

## Reproduction

In this directory, the first group checks the delivered files. The last commands regenerate the trial. The exact product computations need GMP, 64-bit unsigned long, a few GB of RAM and several minutes. For a quick check omit the recount and the regeneration.

~~~sh
set -eu
for f in audit verify_project recount project extend
do
  g++ -O3 -std=c++20 -fopenmp -Wall -Wextra "$f.cpp" -lgmpxx -lgmp -o "$f"
done
./verify_project | cmp verify_project.log -
./audit | cmp audit.log -
python3 -I -B controls.py | cmp controls.log -
./recount | cmp recount.log -
./project ../construction/best.txt > new.dat 2>new.log
cmp new.dat project.dat
./extend 10000000 new 2>extra.log
cmp new.rows big.rows
cmp new.count big.count
~~~

