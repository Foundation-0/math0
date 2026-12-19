# A one-sided obstruction for Problem 677

For an integer \(x\ge 2\), let \(A(x)\) be the largest **numerical** prime power dividing \(x\). The finite conclusion from [result.txt](result.txt) is

\[
0\le n,\quad 8\le k,\quad n+k\le m\le 10^{10}
\quad\Longrightarrow\quad
\exists h\in[1,k]\quad A(m+h)\nmid M(n,k).
\]

In particular \(M(m,k)\nmid M(n,k)\) throughout this range. The bound is on the later start. The length has no explicit upper cutoff beyond disjointness. The range does not settle the universal claim.

## Why every survivor is covered

For a prime power \(Q\), divisibility by \(Q\) of an LCM requires one member divisible by \(Q\). Assume all \(A(m+h)\) match this way in the earlier block.

* A prime power in the later block cannot match, as its value exceeds every earlier member. Hence \(k\le K\), where \(K\) is the smaller of \(m\) and the number of consecutive integers after \(m\) before the next prime power. If a sieve chunk's padding fails to reach one, the program aborts. No prime gap bound is assumed.
* Set \(A_h=A(m+h)\). Fix \(i\) maximizing \(q=A_i\) over the first eight positions, and put \(s=(m+i)/q\). There is a \(j\in[1,k]\) and a \(t\) with \(n+j=tq\) and \(1\le t<s\). In particular \(s>1\).
* At a second position \(h\), match \(A_h\mid n+\ell\). Subtracting \(s(n+\ell)\) from \(t(m+h)\) gives
  \[
     A_h\mid t(h-i)-s(\ell-j).
  \]
  The absolute value is at most \((2s-1)(K-1)\). For larger \(A_h\), this forces \(s/\gcd(s,t)\mid h-i\). The divisor on the left exceeds one and divides \(s\). Thus two consecutive forced positions are impossible, and so is a gcd of one between \(s\) and all forced differences. Checking just the first eight positions is sufficient to make this rejection valid. This lemma works for any anchor index and any prime powers chosen at the other positions.
* Among the other seven powers take the largest, \(r\). Either enumerate all \(1\le t<s\), or, if \(s,r>2K\), exploit the two congruences. In that case \(q,r\) are coprime because otherwise the smaller would divide a positive index difference at most seven. Necessarily \(tq\equiv j-\ell\pmod r\), so the CRT step enumerates every \(t\) with \(t\equiv d q^{-1}\pmod r\) for \(|d|<K\). Test the analogous distance-to-a-multiple condition for all first eight powers at least \(2K\).
* For each surviving \(t\), try every \(j\in[1,\min(K,tq)]\), putting \(n=tq-j\). We have \(q\ge 8\) since eight consecutive numbers include a multiple of eight. Thus \(n\le m+i-q-1<m\). Reduce \(K\) to at most \(m-n\). A match for \(A_h\) in the earlier length-\(k\) block is equivalent to \(D_h=A_h-(n\bmod A_h)\le k\). An index with \(D_h>K\) excludes all lengths from \(h\) on. Over the remaining lengths, compare \(k\) to \(\max_{h\le k} D_h\), retaining the first eight requirements throughout.
* Every surviving triple would increment `lcm_tests` and have its exact LCMs compared using GMP. All production segments have `lcm_tests=0`, which proves the stronger one-sided conclusion by exhaustion.

## Implementation and checks

Run `./reproduce.sh` from this directory on 64-bit Linux with GCC, OpenMP and GMP. It recompiles both sources and compares the outputs with the archived text files. Three threads process disjoint chunks. `starts` counts starts with \(K\ge 8\), and `mk_pairs` counts corresponding pairs \((m,k)\) after the next-prime-power bound. `after_gcd` counts starts left by the forced-position test. `t_trials` and `surviving_t` count trials and successes of the distance test before enumerating \(j\).

The segmented sieve loops over primes up to the square root of the segment endpoint including padding, processing their powers in increasing numerical order. Each multiple of \(p^e\) gives one division by \(p\) of the remaining cofactor. The last marked power and the residual cofactor (one or a larger prime) yield \(A\) by taking the maximum. For odd primes exact division uses multiplication modulo \(2^{64}\) by the inverse, since the true quotient fits. The iteration \(v\gets v(2-pv)\) squares the error \(1-pv\) and six steps from one suffice for every odd prime. Powers of two use shifts. All nonmodular magnitudes fit 64 bits at the compiled limit. In particular, \(K<2^{17}+512\), primes used in the sieve are below 500000, and the Euclidean inverse update has alternating-sign coefficients of absolute value at most the modulus. LCM accumulation uses unbounded integers.

[check.cpp](check.cpp) compares the sieve with trial division on four windows. It also weakens each chosen power to the largest prime power divisor at most 37, allowing 1 if none, to exercise the later stages. At \(k=8\) it counts all earlier matches by direct nested loops for each \(672\le m\le2000\) and checks equality with each count returned by the production routines. A matched block has a unique \(j\) for the anchor since \(q\ge8\). Both branches are exercised, including unequal-LCM controls. This diagnostic shares the production implementation and does not independently rerun the full range.
