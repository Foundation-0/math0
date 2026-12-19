# Proofs and conventions

## Linear codes and transforms

Rows of $G$ generate the code. Elimination over the prime field supplies a
basis $H$ for its nullspace. The verifier checks $GH^T=0$ and obtains
$q^k$ and $q^{n-k}$ distinct words by adding cosets of each successive row.
These cardinalities certify full rank. Complementary dimensions and
orthogonality identify the second space with the dual. A separate traversal
multiplies every message by its basis matrix.

For $K_{ji}=K_j(i)$, the generating polynomial in column $i$ is

$$
(1-z)^i(1+(q-1)z)^{n-i}=\sum_{j=0}^n K_j(i)z^j.
$$

One oracle expands by the binomial theorem. The second starts at $K_{-1}=0$,
$K_0=1$ and uses logarithmic differentiation to obtain

$$
(j+1)K_{j+1}(i)=((q-1)n-qi-(q-2)j)K_j(i)
 -(q-1)(n-j+1)K_{j-1}(i).
$$

Every division must have zero remainder. With $v_i=\binom ni(q-1)^i$
and $D=\operatorname{diag}(v_i)$, the verifier evaluates $KD=DK^T$,
$KDK^T=q^nD$ and $K^2=q^nI$ separately. The grid covers $0\le n\le24$
for all three fields and $48\le n\le64$ for the binary field.

For any vector $u$ of weight $i$, sum the additive characters
$\exp(2\pi\mathrm{i}\,y\cdot u/q)$ over all $y$ of weight $j$.
A nonzero choice at a coordinate contributes $q-1$ if that coordinate of
$u$ vanishes and $-1$ otherwise. The generating polynomial gives $K_j(i)$.
Averaging over $u$ in a linear code retains exactly the characters indexed
by dual words. Thus $KA=|C|B$ for the weight vectors $A,B$. The verifier
also checks $KB=|C^\perp|A$ coefficient by coefficient.

The extended Golay bases use consecutive shifts of the polynomials below
followed by a coordinate that makes the row sum zero.

| Field | Polynomial before extension | Nonzero weights and multiplicities after extension |
|---|---|---|
| Binary | $1+x+x^5+x^6+x^7+x^9+x^{11}$ | $759z^8+2576z^{12}+759z^{16}+z^{24}$ |
| Ternary | $2+x^2+2x^3+x^4+x^5$ | $264z^6+440z^9+24z^{12}$ |

Each enumerator includes one zero word. Equality of the entire primal and
dual spans certifies self-duality. The two binary self-dual examples have
weights divisible by four (Type II), the two ternary examples by three
(Type III). These are direct divisibility checks for the hypotheses of
Gleason's theorem. Shortening the ternary Golay code keeps the words with
final symbol zero and deletes that symbol. The verifier also punctures the
full extended code and compares the result with the shortened code's dual.

## Farkas certificates for all codes

For a nonempty code of size $M$, let $a_i$ be the number of ordered pairs
at distance $i$ divided by $M$. Then $a_0=1$, $a_i\ge0$,
$a_1=\cdots=a_{d-1}=0$ and $\sum_i a_i=M$. The same character expansion
applied to pair differences gives

$$
(Ka)_j=\frac1M\sum_{\mathrm{wt}(y)=j}
 \left|\sum_{u\in C}\exp(2\pi\mathrm{i}\,y\cdot u/q)\right|^2\ge0.
$$

This argument uses no linearity assumption. Write $F(i)=\sum_j f_j K_j(i)$.
The coefficients satisfy $f_0=1$ and $f_j\ge0$. For every $i\ge d$ the
verifier checks $F(i)\le0$. The following identity gives the nonnegative
linear combination of constraints that contradicts any larger proposed size.

$$
F(0)-M=\sum_{j=1}^n f_j(Ka)_j+\sum_{i=d}^n (-F(i))a_i\ge0.
$$

The rational simplex solver starts with all distance variables zero except
$a_0=1$ and uses Bland's rule. A separate verifier clears denominators and
checks both vectors, all signs and equality of objectives with integers.
Feasible vectors with equal objectives prove LP optimality. An LP primal
vector alone need not correspond to a code. For linear codes the verifier
also finds the last power $q^k$ below or equal to the bound.

For $(q,n,d)=(2,10,5)$, $F=K_0+K_1+K_{10}$ has $F(0)=12$.
The 11 translates of the nonzero squares modulo 11, complemented and
punctured once, together with zero give 12 words. For $(2,16,6)$, eight
quadratic forms on four variables index cosets of RM(1,4). Every difference
of two distinct forms has Walsh magnitude four at all 16 frequencies,
so intercoset distances are six or ten. Direct distance counts from every
center verify both examples and a failed XOR closure witnesses nonlinearity.

## Finite classical comparisons

In each construction divide the polynomial by its constant **basis
coefficient** to set $f_0=1$. All shapes and signs are checked on the
entire finite distance grid.

- **Hamming.** For $t=\lfloor(d-1)/2\rfloor$, the intersection of two
  radius-$t$ balls vanishes at distance at least $d$. The coefficients
  are proportional to $(\sum_{r=0}^t K_r(j))^2$ by character convolution.
  The bound is $q^n/\sum_{r=0}^t v_r$.
- **Plotkin.** When $qd>(q-1)n$, use $q(d-i)=qd-(q-1)n+K_1(i)$.
  The bound is $qd/(qd-(q-1)n)$.
- **Elias–Bassalygo.** Multiply the intersection size of two weight-$w$
  spheres by $d-i$. The sphere intersection has coefficients proportional
  to $K_w(j)^2$. The mean distance of two independent sphere points is
  $m=2w-qw^2/((q-1)n)$. The resulting bound is $q^nd/(v_w(d-m))$.
  Choose the best $1\le w\le(q-1)n/q$ with $m<d$. Independent intersection
  counts check the polynomial at every distance.
- **MRRW-style.** For $s\in\{d-1,d\}$, truncate the radial eigenfunction
  $K_s(j)$ immediately before its first nonpositive value. Form
  $P(i)=\sum_{j\ \mathrm{retained}}K_s(j)K_j(i)$ and use $(d-i)P(i)^2$.
  Recover the coefficients by transposed involution and retain a feasible
  nonconstant truncation with the smallest bound among those candidates.
  This is a finite spectral construction. It makes no asymptotic rate claim.

The `parameter` field records $t$, zero, $w$ or $s$ respectively.
The `excess` field is the exact difference between the comparison and
optimized objectives. For related constructions see
[New Solutions to Delsarte's Dual Linear Programs](https://arxiv.org/abs/2405.07666)
and the [two-weight code tables](https://aeb.win.tue.nl/preprints/2wt.pdf#page=6).

## Singleton obstruction at every binary length

Set $d=n-k+1$, $h=k-2$ and $L=n-h=d+1$ for $2\le k\le n-2$.
For a fixed set of $h$ coordinates, the indicator that a difference is
zero there has a nonnegative character expansion with constant coefficient
$2^{-h}$. On the disjoint $L$ coordinates, the Plotkin polynomial
$2(d-i)/(d-1)$ has nonnegative coefficients and constant coefficient one.
Multiply these two functions, scale by $2^h$ and average over the chosen
sets. The disjoint character supports give a normalized radial polynomial

$$
F(i)=2^h\frac{\binom{n-i}{h}}{\binom nh}\frac{2(d-i)}{d-1}.
$$

It is nonpositive for $i\ge d$, and
$F(0)=2^k d/(2(d-1))<2^k$ since $d\ge3$. This excludes even nonlinear
binary codes of size $2^k$ at Singleton distance. The data record $h$ as
the parameter. For the evaluation codes over the field of order five,
a nonzero polynomial of degree below $k$ has at most $k-1$ roots. Choosing
$k-1$ evaluation points as roots attains the distance $n-k+1$.
In the code data `singleton_gap` measures distance, while in the LP data
it measures the difference in cardinality $q^{n-d+1}-F(0)$.

## Binary64 experiments

The floating-point calculation converts each signed integer binomial
product to binary64 once and adds in increasing summation index. Matrix
products round each multiplication and each addition separately. A second
implementation builds Pascal rows and rounds integers to 53 significant
bits, breaking ties to even.

At lengths 48 through 56 each table entry survives this evaluation exactly,
yet both matrix products and dual signs can fail. From length 57 some table
entries also differ. At length 64 the alternating sum for $K_{31}(46)$
returns 6,054,741,512 instead of 6,054,741,420. At distance 64 the scaled
radius-three Hamming witness evaluates to 9,708,209 in binary64 and to
zero in integers. Hexadecimal strings preserve the observed binary64 values.
