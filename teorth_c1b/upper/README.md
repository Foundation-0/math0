# Moving mass between neighbouring cells

On the same grid as [Devin Wright’s NW2026H3](https://github.com/d3lefts/d3lefts/tree/211239ad097ed1bfa2ee3556dffde23b696d262f/research/optimization-constants/2026-12-16/1b), changing 157,649 integer heights gives

$$C_{1b}\le \frac{108335997260102918662185122852675529149}{284454791097971996801414710899993739264}<0.380854886788634912.$$

The exact decrease from the starting quotient is $22681570655181591719411/71113697774492999200353677724998434816$, about $3.18948\cdot10^{-16}$.

## Replay

Use little-endian Linux with Python 3.10 or later, GCC or Clang with unsigned 128-bit integers, C++17 and GMP development headers. From this directory run

~~~sh
python3 -I -B verify.py
~~~

The program builds both scanners in a temporary directory and checks both constructions. An optional argument names a new file for the raw final heights. To rerun the two computations separately,

~~~sh
python3 -I -B verify.py final.bin
cc -O3 -std=c11 scan.c -lgmp -o scan
c++ -O3 -std=c++17 -pthread ntt.cpp -o ntt
./scan final.bin
./ntt final.bin 108335997260102918662185122852675529149 -726642
~~~

## From the integers to the bound

For $N=7{,}012{,}352$ and $D=2^{53}$, set $f=H_i/D$ on cell $i$ of the uniform partition of $[-1,1]$ and $g=1-f$ there. Extend both by zero. Every $H_i$ is between zero and $D$ and their sum is $31{,}580{,}825{,}854{,}190{,}752{,}366{,}592=ND/2$, so each function has integral one.

With the sign convention $g(t+x)$, the overlap at $x=2k/N$ is $2T(k)/(ND^2)$, where

$$T(k)=\sum_{0\le i,i+k<N} H_i(D-H_{i+k}).$$

For $x=2(k+u)/N$ with $0\le u\le1$, a cell meets the two translated cells in fractions $1-u$ and $u$. The integral is therefore the linear interpolation of consecutive grid values, including the zeros at $k=\pm N$. The unique maximum among the $14{,}024{,}703$ interior shifts occurs at $k=-726{,}642$, or $x=-363321/1753088$.

## How the changes were found

The derivative of $T(k)$ in height $i$ is

$$a_i(k)=\mathbf{1}_{0\le i+k<N}(D-H_{i+k})-\mathbf{1}_{0\le i-k<N}H_{i-k},$$

where an out-of-range term is omitted. An exchange from $i-1$ to $i$ sees only the difference $a_i(k)-a_{i-1}(k)$. This makes it useful to place the exchange where a shifted cell crosses the end of the interval or a large jump in the heights.

The search first projected the gradients on 8,704 interior coordinates to have sum zero. An active set calculation sought a small Euclidean norm change that reduced the highest overlaps together. The next pass targeted a drop of $10{,}100{,}000D$ from the original maximum. It placed exchanges at the moving endpoints where both cells had room. Elsewhere it distributed the correction over up to ten large gradient differences obtained from jumps in the profile. Each iteration applied 61% of the combined correction. After 21 iterations the changes were rounded to integers and their sum was subtracted at a coordinate with largest absolute change.

Floating point and FFTs were used to choose moves. The proof uses only the resulting integers. The exact scans include the quadratic term $-\sum_i\Delta_i\Delta_{i+k}$ as well as the linear change, and check shifts outside the search set. There is no claim of optimality on this grid.

## Independent scans

* **GMP.** [scan.c](scan.c) multiplies the reversed heights by their unreversed complements in radix $2^{128}$. Every coefficient is at most $D\sum H_i=N2^{105}<2^{128}$. No carry can cross a digit boundary. Digit $N-1+k$ gives $T(k)$.
* **Modular transforms.** [ntt.cpp](ntt.cpp) computes the autocorrelation of the heights alone. A length $2^{24}$ transform avoids wraparound for the required lags. Each of five primes and the order of its root are checked. The prime product exceeds the same coefficient bound. Mixed-radix reconstruction checks each digit before multiplication. Subtracting the autocorrelation from $D$ times a prefix or suffix sum gives both signed overlaps.

The scans agreed on the peak, its unique lag and the runner-up value $108335997260102918649940188259627606096$. Both summed the peak directly. The modular verifier also summed the runner-up directly.

## Data and attribution

[Wright’s witness](https://github.com/d3lefts/d3lefts/tree/211239ad097ed1bfa2ee3556dffde23b696d262f/research/optimization-constants/2026-12-16/1b) refines [J. P. Samar’s 3,506,176 cells](https://github.com/jsamar/erdos36-1b-ub-3506176/tree/bd57d00a276e3f29561bb8abfc0f79bd6da7a8b1). The [inherited MIT notice](LICENSE-MIT-inherited.txt) credits Samar, Ethan Nathaniel Lee, Andrew Barisser, Lucas Ivers, QUANTAEGIS and Corollary Labs.

The two inputs are XZ compressed. The starting file contains unsigned 64-bit little-endian heights. Each line of the changes gives a zero-based index and a signed increment. The increments sum to zero and the sum of their absolute values is 239,422,036,564.

| Uncompressed data | SHA-256 |
| --- | --- |
| [Starting heights](parent.bin.xz) | 2a27c99792f4c5c5f230dc9797959133a0e9cc620ee79e974a923e2bc36bda2d |
| [Integer changes](changes.txt.xz) | 9eba941f2e88285fe779b62a212621cbc205048107acfa80f76b529307c0307f |
| Final heights | f91931a694ae53cdf4f02fc85144e3266afd0b4d189bc2cb4ac091035c2e8f9b |
