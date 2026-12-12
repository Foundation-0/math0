# Catalan, Dyck and Motzkin certificates

There are 4,862 Dyck paths of semilength 9. Independent generators find exactly as many ordered full binary trees with nine internal nodes, triangulations of a convex 11-gon and non-crossing partitions of nine elements. Each family maps bijectively onto the same set of Dyck words. The Segner convolution gives the same integer.

## Reproduce

Run `make check` on Linux with Python 3.10 or later, Make, `sha256sum` and a C11 compiler supporting the address and undefined-behaviour sanitizers. Python uses only the standard library. The build sets `OMP_NUM_THREADS=1`.

| Target | Checks |
| --- | --- |
| `make python` | Verify SHA-256 digests. Recompute all records and run fault tests under `-I -B`, `-I -O -B` and `-I -B -W error`. |
| `make native` | Compare all available backends with independent integer results. Reconstruct the reflection file from masks. |
| `make sanitize` | Run the native checks with ASan and UBSan. |
| `make mutate` | Compile single-fault kernels and test damaged reflection streams. |
| `make bench` | Verify the native results and time both workloads. |

`make check` runs all five targets. `make data` explicitly rewrites the seven [JSON Lines files](data/) and [SHA256SUMS](SHA256SUMS). Verification requires the exact file set, digests and recomputed bytes. A changed file with a matching replacement digest still fails. Read integer fields at arbitrary precision.

## Objects and paths

Each generator in [objects.py](certs/objects.py) builds objects without consulting another generator or a table of Catalan numbers. The verifier checks distinctness, the inverse on every object and equality of the complete images for $0\le n\le9$.

| Family | Generation and correspondence |
| --- | --- |
| Dyck words | Extend nonnegative prefixes with $n$ rises and $n$ falls. Repeated deletion of adjacent `UD` pairs must leave the empty word. |
| Full trees | Graft a new rightmost leaf at each position on the right spine. Preorder records internal nodes as `U` and leaves as `D`, omitting the final leaf. Restoring that leaf gives a unique parse. |
| Triangulations | Choose $n-1$ mutually compatible diagonals of a labelled $(n+2)$-gon. The triangle on the base gives `U`, the left code, `D` and the right code. The first return locates its tip. A formal digon has one empty triangulation. |
| Non-crossing partitions | Generate all restricted growth strings. Exclude pairs of blocks alternating at four increasing indices. At a block minimum emit one `U` per member, then emit one `D` at every index. Each fall assigns that index to the last unfinished block. |

No crossing partition survives the stack round trip. The [counts](data/objects.jsonl) agree with the Bell recurrence obtained by choosing the block of 1. The unique crossing at $n=4$ is $\{\{1,3\},\{2,4\}\}$. Adding singleton blocks extends this obstruction to every larger size.

| $n$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $C_n$ | 1 | 2 | 5 | 14 | 42 | 132 | 429 | 1,430 | 4,862 |
| $B_n$ | 1 | 2 | 5 | 15 | 52 | 203 | 877 | 4,140 | 21,147 |
| Crossings | 0 | 0 | 0 | 1 | 10 | 71 | 448 | 2,710 | 16,285 |

### André reflection and Segner convolution

A bad balanced word first reaches height $-1$ at step $h$. Keep that prefix and swap `U` with `D` after $h$. The endpoint becomes $-2$. Every word ending at $-2$ must hit $-1$, and the same operation at its first hit restores the source. The first-return split `U A D B` of a nonempty Dyck word independently gives the convolution. A binomial coefficient with negative lower index is zero.

$$
C_n=\binom{2n}{n}-\binom{2n}{n-1}=\frac{\binom{2n}{n}}{n+1},
\qquad C_0=1,\qquad C_{n+1}=\sum_{k=0}^{n}C_k C_{n-k}.
$$

[paths.py](certs/paths.py) checks all 66,197 balanced words through $n=9$ against separately generated target sets. [reflection.jsonl](data/reflection.jsonl) stores all 59,279 pairs as `[n, source, h, image]` in increasing $(n,\mathrm{source})$ order. In each $2n$-bit mask, bit 0 is the first step and 1 means up. The hit is one-based. For example, `[2,10,1,4]` takes `DUDU` to `DDUD`.

### Chung–Feller occupation and strict ballots

An edge counts as below the axis when its midpoint is negative. A negative excursion includes both the departure and the return. Bin $k$ in [occupation.jsonl](data/occupation.jsonl) counts words with $2k$ such edges. Every bin equals $C_n$.

For the general identity, put $C(z)=\sum_{n\ge0}C_nz^n$ and $A(z)=zC(z)$. A balanced word is a sequence of positive and negative primitive excursions, marked by $x$ and $y$ per unit of semilength. Since $A-A^2=z$,

$$
\frac{1}{1-A(x)-A(y)}=\frac{A(x)-A(y)}{x-y}
=\sum_{n\ge0}C_n\sum_{k=0}^n x^{n-k}y^k.
$$

[ballots.jsonl](data/ballots.jsonl) covers $1\le p\le10$ and $0\le q\le p$. A strict lead requires the first vote to be a rise. Reflecting failing prefixes of the remaining weak ballot gives $\binom{p+q-1}{q}-\binom{p+q-1}{q-1}=\frac{p-q}{p+q}\binom{p+q}{p}$. At $p=q$ the final height is zero, so no strict lead survives. The weak count there is $C_p$.

## Peaks and horizontal steps

[sequences.py](certs/sequences.py) checks the two closed forms against Segner through $C_{41}$. A separate transfer by height, last step and peak count gives [Narayana polynomials](data/narayana.jsonl) through $n=40$, also checked by direct `UD` counts through $n=9$. Coefficients start at `first_power`. The empty word contributes 1.

For nonempty Dyck words let $F$ mark semilength by $z$ and peaks by $t$. The first-return split gives $F=z(F+t)(1+F)$ because an empty interior creates a peak. Lagrange inversion yields

$$
N(n,k)=[z^nt^k]F=\frac1n\binom nk\binom n{k-1}=N(n,n+1-k).
$$

Each row sums to $C_n$.

[moments.jsonl](data/moments.jsonl) checks both transforms and signed binomial inversion through $n=40$ against a height transfer with horizontal steps. Exhaustive generation through length 14 checks distinctness, every prefix and the endpoint, reaching $M_{14}=113634$.

$$
M_n=\sum_{k=0}^{\lfloor n/2\rfloor}\binom n{2k}C_k,
\qquad C_{n+1}=\sum_{k=0}^n\binom nk M_k,
\qquad M_n=\sum_{k=0}^n(-1)^{n-k}\binom nk C_{k+1}.
$$

Choose the non-horizontal positions to obtain the first sum. For the second, remove the first and last steps of a Dyck word of semilength $n+1$. Read the remaining steps in pairs. `UU` and `DD` become a rise and fall, while `UD` and `DU` give two colours of horizontal step. Deleting one colour leaves an ordinary Motzkin word on the chosen $k$ positions.

## Hankel determinants and uniqueness

Write $H_s(a)_{ij}=a_{i+j+s}$ for $0\le i,j<m$. [hankel.py](certs/hankel.py) uses integer Bareiss elimination with a remainder check at each division, rational $LDL^\top$ with entrywise reconstruction, and integer Gram factors. [hankel.jsonl](data/hankel.jsonl) records the determinants, rational diagonals, prefix matrices and maximal minors for every $1\le m\le14$.

$$
\det H_0(C)=\det H_1(C)=\det H_0(M)=1,
\qquad \det H_2(C)=m+1.
$$

For $s=0,1$, let $L_{ik}$ count nonnegative prefixes of length $2i+s$ ending at height $2k+s$. Splitting an excursion after $2i+s$ steps and reversing the tail gives $H_s(C)=LL^\top$. The all-up prefix makes $L$ unit lower triangular. For Motzkin paths use length $i$ and height $k$.

For shift two, use rows $1,\ldots,m$ and columns $0,\ldots,m$ of the unshifted prefix matrix. The last step from each odd height has two choices with opposite column parity. Thus the alternating vector lies in the kernel. Deleting column zero gives a unit lower triangular matrix, so the kernel is one-dimensional. The vector of signed maximal minors starts at 1 and equals the alternating vector. Cauchy–Binet sums $m+1$ squared unit minors.

These arguments hold for every order. In $H_s(a)$ the newest moment $a_{2m-2+s}$ occurs only in the bottom right entry. Its cofactor is the previous determinant of the same shift, with empty determinant 1. Alternating the two unit equations for $s=0,1$ therefore determines the entire sequence uniquely. The finite check recovers $C_0$ through $C_{27}$ from the equations alone.

### Binary64 failure

Ordinary LU with partial row pivoting takes the first maximum in each column and rounds multiplication and subtraction separately. All input entries are exactly representable, even at order 16. The data include decimal and hexadecimal results for this operation order. Other pivoting or rounding choices can change the errors.

| Order of $H_0(C)$ | Exact | Binary64 LU |
| ---: | ---: | ---: |
| 10 | 1 | 0.999987518402113 |
| 11 | 1 | 1.000426373004374 |
| 12 | 1 | 0.9992068805872035 |
| 13 | 1 | 0.8990487223837708 |
| 14 | 1 | −2.7459239517525074 |
| 15 | 1 | −127.73409448629577 |
| 16 | 1 | 63016.794348616306 |

## Native verification and timing

The [C11 kernels](native/kernels.c) use a scalar baseline and per-function AVX2 and AVX-512F targets. CPU feature checks select the widest available backend. The [verifier](native/verify.c) tests every supported backend, including partial batches and unused high bits.

* All 524,287 masks of lengths 0 through 18 are checked against independent prefix population counts. Results are signed 64-bit minimum prefix height, final height, peaks and below-axis edges. A Dyck word has minimum and final height zero. The native verifier also checks both histograms and the packed reflection file.
* Each sequence lane computes the Segner sum and even binomial transform for one $0\le n\le31$. Catalan ratios and Motzkin height transfers supply independent expected values. Two 32-bit limbs suffice for each Segner operand because each nonnegative product is bounded by $C_{32}=55534064877048198$. Both Motzkin operands fit in 32 bits. Products and sums fit in signed 64 bits. The wide kernel needs no AVX-512DQ instructions.
* Fault tests flip every bit of each output field in representative vector and tail batches, alter steps and corrupt the input tables. Python additionally checks malformed objects, wrong inverses, factors, counts and file digests.

The benchmark reports median process CPU time over nine trials, rotating backend order. Each trial processes 262,144 length-18 words and 16,384 batches of 32 sequence pairs per backend. Inputs are prepared before timing and outputs checked afterwards. Speedups divide scalar time by backend time on the same host.

[Apache License 2.0](LICENSE)
