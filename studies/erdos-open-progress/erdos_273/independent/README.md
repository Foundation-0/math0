# A finite obstruction to optimizing the unconditioned Bellman comparison

**Scope.** Take all eligible moduli \(m=p-1\ge4\) up to \(H\) whose largest
prime factor is at most \(P\). Use the base construction digit ordering and the
two-branch comparison from the [minimum-modulus covering bound](https://github.com/Foundation-0/math0/pull/179), defined below. For *every* sequence of real
rates, one rate per digit block, its root value satisfies the following
computational lower bounds.

| \(H\) | \(P\) | moduli | lower bound |
|---:|---:|---:|---:|
| 1,000,000 | 43 | 4,744 | 1.000001522438 |
| 10,000,000 | 73 | 26,466 | 1.010000255350 |

Consequently, even an exact evaluation of all further terms of this same
comparison cannot certify nonexistence with a root value below one. The
result also applies to any scalar distortion upper estimate that
majorizes this operator. It places no lower bound on the *actual* loss
of mass or coverage. Conditioning on small classes, modifying the order
or otherwise strengthening the comparison could give different answers.

## Operator and monotonicity

Expose the first two binary digits together, then one ternary digit,
the remaining binary digits, the remaining ternary digits, and the full
prime-power blocks for primes \(r\ge5\) in order. Digits start at the
least significant end. Each row specifies a prefix of some length on
each block and is assigned to the last block where this length is
positive. Use a virtual integer \(n\), initially 1, to record previously
matched prefixes. At a block of prime \(r\), let \(a\) be the sum of
\(r^{-j}\) over rows assigned here that have met all previous tests
and require \(j\) digits here. In particular if the row has modulus
\(d r^j\), its earlier test is exactly \(d\mid n\). These are nested
virtual tests. They do not require the actual residues to be aligned.

A virtual exponent \(e\ge1\) has weight
\(b_e=(r-1)/r^{e+1}\). For the first binary and ternary blocks, stop at
respectively \(e=2\) and \(e=1\), replacing the last weight by \(r^{-e}\).
A positive exponent changes \(n\) to \(nr^e\) unless this is a higher
digit block whose initial digits failed. In that case keep \(n\) unchanged.
Write \(V_e\) for the next-layer value on this child, \(v=V_0\) for the
unchanged state and \(o=\sum_{e\ge1} b_e(V_e-v)\). Terminal values are zero.

At rate \(1\le c\le r\), put \(x=a+o-1\). The comparison here is
\[
 T_c=v+1+cx
 \quad\text{with the additional option to take the maximum with}\quad
 v+o/(1-a)\quad\text{if }c(1-a)>1 .
\]
Indeed the uniform distorted transition of intensity \(s\) has value
\(v+so\), and the loss penalty on the affine branch is \(1+c(a-1)\).
At the switch the two formulas agree. Each active formula is
nondecreasing in every child value since \(\sum b_e=1/r\) and the
intensity is at most \(r\). If \(V_e\ge v\), then \(o\ge0\) and the
operator is nondecreasing in \(a\) as well. Induction from the terminal
layer gives monotonicity under enlarging any earlier matched prefix
or adding rows. Enlarging a matched prefix can only add tests satisfied
at every subsequent state, so this induction also gives \(V_e\ge v\).
Appending blocks of nonnegative continuation preserves the lower bound.

## A lower bound for a whole box of rates

[barrier.cpp](barrier.cpp) uses integers in units \(1/S\), \(S=10^{12}\),
and interval endpoints in units \(1/R\), \(R=65536\). All rate intervals
include every real number between their endpoints.

At any state retain only virtual integers through \(10^7\), omitting
positive children of odd integers for blocks of prime at least 5
because all rows are even. This cutoff concerns the virtual state and
does not limit the proof to short periods. For each node use the
unchanged child's lower bound \(v'\) as the value for omitted children.
Use \(\max(V'_e,v')\) for the others, where primes on quantities denote
inductive lower bounds. These substitutions are valid by monotonicity.
Round down each summand of \(a\) and each nonnegative summand of
\(o\) separately. The former sum uses a divisor zeta transform with
one pass per distinct earlier prime. The initial factors of 4 or 3 are
required before adding any term for their higher blocks. In the
enumerated order, every retained proper divisor occurs earlier. A
missing odd divisor contributes zero at the only stages where such
divisors are omitted.

With the resulting \(a',o'\), write \(x'=a'+o'-1\). For a rate interval
\([l,h]\), minimize the operator locally. If \(x'\ge0\) the minimum is
at \(l\), with the affine branch dominant. If \(x'<0\) the minimum is
at \(h\), allowing the plateau starting at \(1/(1-a')\). Round the
result down. This gives a lower bound \(B\) even though the actual
rate is shared between states. For primes above 13 the computation
simply uses this estimate on the whole interval \([1,r]\).

## Recovering the cost of sharing a rate

The pointwise estimate lets two different nodes use conflicting
rates. The following correction recovers a portion of the discrepancy.
At a node, the excess over its local minimum for rate \(c\in[l,h]\)
is exactly
\[
 g(c)=
 \begin{cases}
 x'(c-l),&x'\ge0,\\
 (-x')\big(\min(h,1/(1-a'))-c\big)_+,&x'<0 .
 \end{cases}
\]
This formula uses the rounded inputs before rounding the local output.
To propagate further excess, choose the branch attaining the maximum
for these inputs and this rate. Its coefficient on the zero child is
at least \(1-h/r\). Its coefficient on a retained positive child is at
least \(b_e\min(l,1/(1-a'))\), with the minimum interpreted as \(l\)
when \(a'\ge1\). Use zero for a positive child with \(V'_e<v'\), since
its substitute baseline has been raised. Omitted children contribute
no required increment. To check this comparison directly, at the
fixed \(a'\) the chosen branch remains available on the true child
values. The affine coefficient formula bounds the increase from the
substitute child array. Flooring \(o'\) and the node's local minimum
only reduces the baseline. Finally restoring the true \(a\) can only
increase the value.

Start at the root with weight 1 and pass these nonnegative lower
coefficients down, rounding each weight down. Each positive child
has a unique parent in its layer. Induction gives the following lower
bound at the root, where \(i\) indexes layers and \(u\) nodes.
\[
 B_{\rm root}+\sum_i\min_{l_i\le c\le h_i}
                  \sum_{u\in i} w_u g_u(c).
\]
The computation can stop accumulating once the target has been
exceeded. To lower-bound a layer sum, pair positive slope mass
\(\sum w_u(x'_u)_+\) with negative slope mass \(w_u(-x'_u)\), processing
the latter in decreasing order of \(a'_u\). For each paired unit the
cost is at least \(z-l\) when \(z>l\), since
\((c-l)+(z-c)_+\ge z-l\). Here \(z\) is the smaller of \(h\) and
\(1/(1-a'_u)\), rounded down to the endpoint grid. Ignore unpaired
mass. This proves the correction without discretizing the allowed rates.

## Exhaustion and replay

At the root the zero child is zero since all moduli are even. With
\(c=1\) the value there is \(a+o\). If this is above one then every
larger rate gives at least this value. With root rate 1 fixed, the
next block contributes a weighted sum of three piecewise affine
functions of its rate. The three possible \(a\) are \(0,1/3,2/3\).
For fixed subsequent rates it therefore suffices to check rates
\(1,3/2,3\), the endpoints and all possible switches. The remaining
common rates through 13 are checked by bisecting real boxes. The
choice of split only affects runtime. Both closed halves are checked.
Exceeding the search limit or reaching an unresolved box gives failure.

The implementation uses signed 64-bit arithmetic and signed 128-bit
products, checking the large conversions and using signed overflow
traps. Array lengths are bounded by the virtual cutoff. The nonnegative
weights are bounded by \(S\) and all rate endpoints by \(73R\).
The sieve runs through \(H+1\). Replay from this directory with GCC.

~~~sh
g++ -O3 -std=c++20 -Wall -Wextra -fsanitize=signed-integer-overflow -fno-sanitize-recover=all barrier.cpp -o barrier
./barrier > replay.log
cmp barrier.log replay.log
~~~

The [recorded output](barrier.log) covers 6,341 and 8,611 boxes
respectively, counting internal nodes. These are certificates about
a specific comparison, with a single implementation.
