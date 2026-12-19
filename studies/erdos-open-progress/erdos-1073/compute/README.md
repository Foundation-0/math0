# Integer census for Erdős #1073

The output consists of **all** pairs `u n` in lexicographic order, with one space and a final LF. A qualifying pair has composite $4\le u<X$, $n\ge1$ and $u\mid n!+1$. To get $A(x)$ for $x\le X$, count **distinct first coordinates** strictly below $x$.

## Result

Each search returned the same **29,985 rows** below $10^{12}$. They represent 29,985 distinct moduli and 23,071 different indices. Every listed modulus has exactly one witness in this range. The first 4,562 pairs give exactly the archived OEIS A256519 terms below $10^{10}$. They are also byte-identical to [Bhav Jain's published list](https://github.com/BhavJain07/open-problems-results/blob/main/results/erdos-1073/data/u_1e12.txt). The raw first search reported 251,638 prime hits, of which seven lifted through the square. Both complete pair files have SHA-256 `2c8ccdcf7fc248f08dd45b47b1bd58d76d6f2258cfb5c7625a048e181a05f320`.

## Files and scope

* `pairs_1e12.txt` is the output of `prime.cpp` followed by `combine.py`. The intermediate `prime_1e12.hits` has columns `n q v` sorted by `n q`. Its prime-power valuations are capped at the largest exponent such that the power remains below $X$.
* `reflected_1e12.txt` is produced from the bound alone by `reflected.c`. The two searches share no source code, tables, input lists or primality libraries. The old lists and independent external sequences are used only in postprocessing.
* `direct.cpp` uses trial prime divisors and iterates factorials modulo each listed **composite**. It checks all index values for each modulus, so an omitted witness of a listed modulus also fails. A totally omitted modulus requires the exhaustive searches to detect it.
* `parity.log`, `audit.log` and `boundaries.log` record replay checks. `audit.py` compares the first $10^{10}$ range with the OEIS b-file in [`../data/b256519.txt`](../data/b256519.txt).

## Oracle A

Write $F_n=n!+1$, $H=X-1$. Every prime divisor of $F_n$ exceeds $n$. If $q\mid u$, the complementary factor $u/q>1$ also has all its prime factors greater than $n$. Therefore

$$q(n+1)\le u\le\min(H,F_n).$$

A segmented odd-only sieve enumerates primes through the maximum of $\lfloor\min(H,F_j)/(j+1)\rfloor$ over $j\ge1$. Compute this maximum up to the first $F_j\ge H$, as later bounds decrease. For each such prime iterate $1\le n\le\min(q-1,\lfloor H/q\rfloor-1)$ and record every $q\mid F_n$. For a hit, if $q^2\le H$, recompute modulo the largest $q^k\le H$ to determine the capped valuation. The scan can include prime hits that produce no composite. For each $n$ the Python code takes all multiset combinations of at least two available prime factors, removes repetitions within this fixed index and keeps every product below the strict cutoff. The bound above proves coverage and the capped valuations prove divisibility.

The generic build uses integer remainders. On this machine eight simultaneous prime recurrences use AVX512IFMA. Set $B=2^{52}$, $c=\lfloor B/q\rfloor$, and maintain $0\le r<2q$. The guard checks $2q_{\max}n_{\max}<B$ for all lanes, hence $t=rn<B$. The estimate $d=\lfloor tc/B\rfloor$ is at most $\lfloor t/q\rfloor$ and falls short by at most 1 because $t/B<1$. This gives $dq\le t<B$, so both low products and the shifted high product are exact. The next representative satisfies $0\le t-dq<2q$. Compare against both $q-1$ and $2q-1$. Each lane applies its own endpoint at emission. Without the vector extension or for a partial block the scalar recurrence has $rn<X$. Lifting uses an unsigned 128-bit intermediate.

## Oracle B

Let $R=\lfloor\sqrt H\rfloor$. At most one prime factor of $u$ exceeds $R$, including multiplicities. A linear sieve finds all $p\le R$. For each such prime, a scan descends from $n=p-1$ carrying $T_n=\prod_{j=n+1}^{p-1}j\bmod p$. Wilson gives $n!T_n=-1\bmod p$, so $p\mid F_n$ exactly when $T_n=1$. Test higher powers separately. For each $n$, this oracle inserts one prime at a time into a linked list, adjoining each admissible power and each product of that power with an entry from the previous list when the product is at most $H$. This enumerates every nontrivial small-prime cofactor once, including all primes and all composite products. Output the composite ones.

A remaining modulus is $mq$ for a listed cofactor $m$ and a prime $q>R$. If $F_n\le H$, remove the small prime divisors from the exact integer. The residual is 1 or a single large prime. For larger $F_n$, let $s_n$ be the smallest member of the cofactor list. If the list is empty there are no possible extensions. Otherwise $q\le H/s_n$. Sieve consecutive full integer segments of possible $q$ up to the maximum of these bounds. At segment left endpoint $L$ let $D=\lfloor H/L\rfloor\le R$. Only $n<s_n\le D$ can contribute. Compile the factorial products for this segment into consecutive chunks, ending at every eligible $n$ and breaking earlier whenever the next factor would push a chunk above $\lfloor(2^{64}-1)/U\rfloor$ for segment right endpoint $U$. The product of a chunk with a residue $<q\le U$ fits in 64 bits. Check the factorial residue at eligible positions and attach every qualifying $m$ with $mq\le H$. Scalar division is used throughout this oracle.

For $X\le10^{12}$ the largest small-prime power multiplication, direct factorial-residue multiplication or lifting product is bounded by $10^{12}\cdot10^6<2^{64}$. All sieve boundaries and the running factorial through the first value $F_n>H$ also fit in 64 bits.

## Reproduction

On Linux with C++20, C17, OpenMP, GNU coreutils and Python 3, run from this directory.

```bash
timeout -k 5 3900 bash run.sh
timeout -k 5 1800 bash parity.sh
cat parity.log audit.log boundaries.log
```

All generated executables and compilers run synchronously under `timeout -k 5`. No background jobs are used. The run defaults to ten OpenMP threads. Both scripts use temporary directories and only commit completed outputs. No Python bytecode is written.

The full census uses one exhaustive run per independent method at $10^{12}$. The three R4 modes regenerate both searches at $10^{10}$, require the prefix to match the full census, rebuild the full first list from prime hits, require equality to the full second list, and replay the direct row check, OEIS comparison and controls at $10^{12}$. The compiler modes are generic `-O2`, native `-O3`, and native `-O2` with undefined-behavior sanitizer and no recovery. The corresponding Python modes are `-I -B`, `-I -B -O` and `-I -B -W error`. A separate small-modulus enumeration with exact unreduced factorials compares both searches at 167 cutoffs through 40,322, including equality boundaries and their successors.

The controls include 34 direct row or parser rejections and five omissions detected by comparing the damaged list to the two independently generated lists. The byte comparison is a completeness test relative to those searches. No asymptotic claim or computer-verified proof of the programs follows from this census.
