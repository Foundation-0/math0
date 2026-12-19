# How much can the signed jumps repeat?

The notation is that of [TAIL.md](TAIL.md) and [RISES.md](RISES.md). The following necessary conditions use no regularity assumption on the signs, growth or timing of the jumps. They concern the product-cleared states in [Theorem 1](RISES.md). Their force depends on how many different runs of one value occur.

Assume a counterexample. Discard a fixed prefix up to $n_0$ so $d_i=C_{i+1}-C_i$ is never zero. On $[n_0,n]$ let $H_n$ be the maximum of $|d_i|$, $J_n$ the total number of maximal constant runs, and $B_n$ the largest number of runs with any one signed value. Use the exponents
$$
 a=\limsup_n\frac{\log H_n}{\log n},\qquad
 b=\limsup_n\frac{\log J_n}{\log n},\qquad
 c=\limsup_n\frac{\log B_n}{\log n}.
$$

**Theorem 2.** Necessarily
$$
 b+\frac a2\ge1,\qquad c+\frac{75}{64}a\ge1.
$$
In particular
$$
 \limsup_n \frac{\log(1+\sum_{i=n_0}^{n-1}|d_{i+1}-d_i|)}{\log n}\ge\frac23.
$$
If each value occurs in only $n^{o(1)}$ runs up to time $n$, then $a\ge64/75$. This includes eventually monotone jumps. None of these conclusions requires monotonicity of the heights $C_i$.

## First inequality

Use the sorted prime lists in Section 1 of [RISES.md](RISES.md), with $N$ tending to infinity. For any $\rho>1/2$ sufficiently close to $1/2$ they supply a product $P_*$ of distinct primes in $D_{N+1}$, with $\log P_*\gg N$ and largest prime at most $P_*^\rho$.

Assume $a$ is finite and take $a'>a$ positive. At $n=\lfloor P_*^{1/a'}\rfloor$ we have $n\gg N$ with $N/n\to0$, and $H_n<P_*$ for large $N$, by the strict exponent gap. Every run in $[N+1,n]$ misses at least one prime of $P_*$ as a divisor of its jump. By (2) of [RISES.md](RISES.md), its length is at most $P_*^\rho$, even for negative jumps. Hence
$$
 n-N\le J_n P_*^\rho.
$$
Taking logarithms and passing to the limit gives $1\le b+\rho a'$. Let $a'\downarrow a$ and $\rho\downarrow1/2$. The variation assertion follows because the variation bounds both $H_n-|d_{n_0}|$ and $J_n-1$.

## A more selective choice of primes

Put $x_i=\log p_i$, $S_i=x_1+\cdots+x_i$, $S_0=0$, and
$$
 E_m=\max_{i\le m}(x_i-S_{i-1}).
$$
For each fixed $\delta$ strictly between $11/64$ and $1/5$ there is an $m\ge c_\delta N$ such that
$$
 E_m\le\delta S_m.
 \tag{1}
$$
To prove this, suppose $E_j>\delta S_j$ for every $j$ from $\lceil c_\delta N\rceil$ through $M=N-o(N)$. Partition these indices according to the **first** index $k$ attaining the running maximum. Each such interval ends at some $j$ with $g=j-k+1$ and
$$
 x_k-S_{k-1}>\delta S_j\ge\delta(S_{k-1}+g x_k).
$$
Here we used the increasing order of the primes. Thus $g<1/\delta$, and
$$
 S_j>\frac{1+g}{1-g\delta} S_{k-1}
$$
for $k>1$. The first interval may start before the cutoff if extended back to $k$, which only increases the length covered. Since $1\le g\le5$ and
$$
 \max_{1\le g\le5}\frac{1-(g+1)/2^g}{g}=\frac{11}{64},
$$
there is a fixed $\lambda>2$ such that $(1+g)/(1-g\delta)\ge\lambda^g$ for every admissible $g$. The first $k$ lies within five places of the cutoff, so $S_{k-1}\ge\log 2$ there for large $N$. Multiplication gives $S_M\ge(\log2)\lambda^{M-\lceil c_\delta N\rceil+1}$. Taking $c_\delta$ so small that $\lambda^{1-c_\delta}>2$ contradicts $S_M=O(2^N)$. This proves (1).

## Second inequality

Use the resulting $P_*=\exp S_m$ and $n=\lfloor P_*^{1/a'}\rfloor$. Each nonzero signed jump value $d$ with $|d|\le H_n<P_*$ has a first prime $p_i$ in this list failing to divide it. All earlier primes divide it, so there are at most $2H_n\exp(-S_{i-1})$ such signed values with that first missed prime. Each has at most $B_n$ runs, each of length at most $p_i$ after time $N$. It follows that
$$
 n-N\le 2H_n B_n\sum_{i\le m}\exp(x_i-S_{i-1})
 \le 2m H_n B_n P_*^\delta.
$$
Since $\log m=o(\log n)$ this gives $1\le a+c+\delta a'$. Let $a'\downarrow a$ and $\delta\downarrow11/64$. When $a=\infty$ the two asserted inequalities hold automatically.

In particular these estimates limit the use of rare changes in a nearly constant jump profile. The exact growth hypothesis allows $H_n$ larger than any fixed power of $n$, so these necessary conditions give no global bound on a general counterexample.
