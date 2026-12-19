# A joint restriction on the three growth factors

Let \(1<x<y\) be a match and put \(n_i=x+i,\ N_i=y+i\). For each position define
\[
 k_i=\min\{k\ge1:N_i\mid n_i^k\}
     =\left\lceil\max_{p\mid n_i}\frac{v_p(N_i)}{v_p(n_i)}\right\rceil.
\]
Each minimum exists by support equality, and \(N_i>n_i\) implies \(k_i\ge2\).

**Claim.** The reciprocal sum is strictly less than one. More precisely, writing \(h=\gcd(2,x)\), we have
\[
 \prod_{i=0}^2(2N_i)^{1/k_i}\le h(y-x).
\]

First recall why \(N_i=n_i^k\) is impossible for \(k\ge2\). The order argument in [FIVE.md](FIVE.md) works with any integer base \(n_i>1\). If there is a matching successor, Zsigmondy's theorem gives a prime of order \(2k\) dividing \(n_i^k+1\) but missing \(n_i+1\), except at \((n_i,k)=(2,3)\). This is the pair \((2,8)\), which cannot extend on either side. At the last position a prime of order \(k\) distinguishes the predecessors. In the exception \((2,6)\) the predecessor 1 already fails. In the other exception \(k=2\) and \(n_i+1\) is a power of two. Then \(n_i-2\) and \(n_i^2-2\) are coprime since \(n_i\) is odd, so the first shift fails.

Set \(g_i=\gcd(n_i,N_i)\). Then \(N_i\mid g_i^{k_i}\). Equality forces \(n_i=g_i\), because at each support prime the exponent in \(N_i\) would strictly exceed the one in \(g_i\). This would be the excluded power. Thus \(2N_i\le g_i^{k_i}\). Multiplying the three root inequalities proves the claim by \(\prod_i g_i\mid h(y-x)\), as in [VALUATIONS.md](VALUATIONS.md). If \(\sum_i 1/k_i\ge1\), the left side is at least \(2y\), strictly greater than \(h(y-x)\).

Sort the three integers in increasing order. They must dominate at least one row of this table coordinatewise.

| Least | Middle | Greatest |
|---:|---:|---:|
| 2 | 3 | 7 |
| 2 | 4 | 5 |
| 3 | 3 | 4 |

Indeed if the least is 2 the next cannot be 2, and if it is 3 the last exceeds 6. Two 4s are excluded after an initial 2. If the least is at least 3 the triple of all 3s is excluded. This is the exact list of minimal triples satisfying the numerical restriction. It does not assert that any such exponent pattern occurs.

For example, if at one shift \(N_i\mid n_i^2\) and at another \(N_j\mid n_j^3\), some prime at the remaining position must have exponent **more than six times** its lower exponent. If every upper term divides the fourth power of its counterpart, all three positions must have a prime with more than doubled exponent. The three maximizing primes are distinct, since only 2 can be shared and only one even upper endpoint can be divisible by 4.
