# Independent audit of the weighted product and finite range

[The verifier](independent.py) is independent of the threshold and covering scripts in the parent directory. It uses integer bounds on a power series for the natural logarithm, and enumerates actual prime powers over the entire target range. Reproduce [audit.log](audit.log) using `./replay.sh`. All four Python invocations matched it. The scope is \(i=7\) and \(9\le i\le999\). The first 112 indices in this set are checked for \(10^9\le n\le10^{24}\), and the remaining 880 for all \(n\ge10^9\).

## Starting inequality

Suppose \((n,i,j)\) is bad. Split \(\binom ni=UV\) at the prime cutoff \(i\), so \(V\) has its prime factors at least \(i\). Let \(k=\lfloor 2i/3\rfloor\), \(A=k(k+1)/2\), \(m=3k-i+1\) and \(G=\prod_{t=1}^k t!\). Use the integer
\[
F=\prod_{t=1}^k\left|\binom jt \binom{n-j}t \binom{i-1-n}t\right|.
\]
Negative upper indices are interpreted by the falling product, so the last absolute value is \(\binom{n-i+t}t\). For each \(p\mid V\) there is a unique \(0\le r<i\) with \(p\mid n-r\). Put \(q=p^{v_p(n-r)}\). Then \(v_p(V)\le v_p(q)\), including when \(p=i\), in which case the factorial cancels one copy. Since \(p\nmid\binom nj\), Legendre's floor identity forces \(s=j\bmod q\le r\). The three upper indices reduce modulo \(q\) to \(s,r-s,i-1-r\). No denominator in \(F\) is divisible by \(p\), because \(k<i\le p\). Each residue \(u\) forces a multiple of \(q\) in every corresponding falling product of length \(t>u\), with total multiplicity at least
\[
(k-s)+(k-r+s)+(k-i+1+r)=m.
\]
Negative contributions here only weaken the lower bound. Thus \(V^m\mid F\). The first two upper indices have product \(j(n-j)\le n^2/4\), and every absolute numerator factor from the third index is less than \(n\). Positivity gives \(V^m G^3 4^A < n^{3A}\).

## Logarithmic bounds

For \(n\ge N=10^9\) and \(i\le999\) every numerator factor of \(\binom ni\) is at least \(\lambda n\), with \(\lambda=999999/1000000\). Write \(t=\pi(i-1)\) and \(\alpha=a/b\) for the threshold in the table.

| Index range | \(\alpha\) | Rows |
|---|---:|---:|
| 7 and 9 | 3/5 | 2 |
| 10 through 24 | 16/25 | 15 |
| 25 through 49 | 3/4 | 25 |
| 50 through 119 | 87/100 | 70 |
| 120 through 999 | 1 | 880 |

For each row the code establishes \(D=b(im-3A)-atm>0\) and
\[
D\log N+b(3\log G+A\log 4-m\log(i!)+im\log \lambda)>0.
\]
Both inequalities imply \(U>n^{\alpha t}\) by substituting the estimates on \(V\) and \(\binom ni\). To bound a logarithm, normalize by powers of 2 to \(1\le x\le2\), set \(z=(x-1)/(x+1)\), and sum \(2 z^h/h\) for odd \(1\le h\le21\). This expansion follows by integrating the geometric series for \(2/(1-z^2)\). The omitted tail is bounded by \(2(1/3)^{23}/(23(1-1/9))\). Multiplication by \(10^9\) leaves less than one unit of truncation error. Flooring each scaled term loses less than eleven more units. The code rounds in the unfavorable direction for every term of the display.

## Enumerating power pairs

For each prime \(p<i\) define \(P_p=\max_{0\le r<i} p^{v_p(n-r)}\). Each nonzero summand in Legendre's formula for \(v_p\binom ni\) contributes one and requires a multiple of the corresponding prime power in the numerator. Hence \(U\le\prod_{p<i}P_p\le n^t\). The last group is now impossible. In every other group, some distinct pair of primes has \(x=P_p,y=P_q\) with \((xy)^b>n^{2a}\) by multiplication over all pairs.

The verifier enumerates all powers \(x,y\) up to \(10^{24}\) from distinct primes below the group endpoint \(H\). It keeps every pair satisfying \((xy)^b\ge\max(N,x,y)^{2a}\). With \(M=xy\), a bad row has \(n<M\) since \(2a>b\), and \(n<2^{\lceil b\,\mathrm{bitlength}(M)/(2a)\rceil}\). The larger padded interval in code still has upper endpoint below \(M\), which is explicitly checked.

If \(x\mid n-r\), \(y\mid n-s\) with \(0\le r,s<H\), then \(s\ne r\) because \(0<n-r<M\). For each \(\delta=s-r\), the least residue
\[
z=x(\delta x^{-1}\bmod y)
\]
is exactly \(n-r\). Indeed, \(z\equiv0\pmod x\), \(z\equiv\delta\pmod y\), and \(0\le z<M\). Intersect \([z,z+H-1]\) and \([z-\delta,z+H-1-\delta]\) with the padded bounds on \(n\). For each remaining row the script directly extracts all prime parts of the consecutive integers, updates their running maxima, and tests \((\prod_{p<i}P_p)^b\le n^{at}\) for each requested \(i\). All comparisons passed. Candidate counts differ from the main script because the padding, grouping of prime powers, and intermediate tests differ.
