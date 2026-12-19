# How to check the certificates

## Field representation

Bit $i$ represents the coefficient of $x^i$. Addition is XOR. The Python
oracle forms a carryless product before polynomial long division by
$x^8+x^4+x^3+x+1$. Its table is checked against the exponent law for every
pair of nonzero elements. The orbit of $3$ has 255 distinct members before
returning to one. Thus every nonzero residue is a unit and the quotient is
a field. The native verifier uses a separate Horner product. The kernels
construct their tables by doubling and adding basis terms.

| Modulus in binary polynomial notation | Element | Order |
|---|---:|---:|
| `0x11b` | 3 | 255 |
| `0x11b` | 2 | 51 |
| `0x11d` | 2 | 255 |
| `0x101` | 2 | 8 |

Element 2 represents $x$. An irreducible modulus can give $x$ a short
orbit. The last row is more severe. Modulo $x^8+1$, the nonzero residues
`0x03` and `0xff` multiply to zero. The modulus factors as $(x+1)^8$.

## Distance from interpolation

Fix $1\le k<n\le255$, let $r=n-k$, and use $X_i=3^i$ for $0\le i<n$.
The Vandermonde matrix $V$ has rows indexed by degrees $0,\ldots,k-1$.
If $B$ consists of the first $k$ columns, systematic encoding uses
$G=B^{-1}V$. The implementation evaluates Lagrange basis polynomials and
checks this identity by encoding the first $k$ samples of every monomial.
For every ordered selection $J$ of $k$ columns in increasing index order,

$$
\det G_J=\frac{\prod_{a<b,\ a,b\in J}(X_b-X_a)}
                   {\prod_{0\le a<b<k}(X_b-X_a)}.
$$

The certificate checks that the evaluation points are distinct. Therefore
all factors are nonzero, including for the two profiles where the number of
minors precludes practical enumeration. For the four shorter profiles the
verifier also computes every determinant by elimination and compares it
to the formula. No nonzero word can vanish at $k$ coordinates. The first
generator row has exactly $k-1$ zeros, giving $d=r+1$.

Set $w_i=1/\prod_{h\ne i}(X_i-X_h)$ and $H_{j,i}=w_i X_i^j$ for
$0\le j<r$. In the interpolation formula on all $n$ points, the leading
coefficient of degree $n-1$ is $\sum_i w_i f(X_i)$. It vanishes whenever
$\deg f<n-1$. Applying this to each generator polynomial times $x^j$
proves $GH^T=0$. The weighted Vandermonde matrix $H$ has rank $r$.

For the prime-field example $G=[I\mid A]$ with
$A_{ij}=1/(i-(5+j))$ in $\mathbb F_{17}$, $0\le i<5$, $0\le j<4$.
Take $H=[-A^T\mid I]$. Expansion along identity columns reduces every
maximal minor to a square Cauchy determinant up to sign. Its numerator
contains differences within the two sets of nodes and its denominator
contains cross differences. All nine nodes are distinct. The Python check
compares the signed product formula with elimination on the full matrix.

## Errors and erasures

Polynomials are stored in ascending degree order. A zero polynomial is
an empty coefficient list. Syndrome lists retain all $r$ entries, including
trailing zeros. For received symbols $y_i=c_i+u_i$, let $S_j=(Hy)_j$.
The generating series, truncated modulo $z^r$, is

$$
S(z)=\sum_{j=0}^{r-1}S_j z^j
\equiv \sum_i \frac{w_i u_i}{1-X_i z} \pmod{z^r}.
$$

Let $E$ be the declared erasures, $e=|E|$, and $U$ the unknown errors
outside $E$, with $\nu=|U|$. Define
$\Gamma(z)=\prod_{i\in E}(1-X_i z)$. The contribution from $E$ in
$\Gamma S$ has degree below $e$. Discarding the first $e$ coefficients
leaves $m=r-e$ terms of the sequence

$$
T_j=\sum_{i\in U} a_i X_i^j,\qquad
a_i=w_i u_i X_i^e\Gamma(1/X_i)\ne0.
$$

When $2\nu\le m$, the leading $\nu\times\nu$ Hankel matrix of $T$
factors as a Vandermonde matrix times $\mathrm{diag}(a_i)$ times its
transpose. Its determinant is nonzero. Hence the shortest recurrence
has degree $\nu$ and is unique after normalization. This also explains
why arbitrary nonzero magnitudes work even when the first moments cancel.
If $U$ is empty the recurrence polynomial is one.

Berlekamp–Massey finds this recurrence by discrepancy updates. Partial
extended Euclid on $z^m,T(z)$ tracks the coefficient of $T$ until the
remainder has degree below $m/2$. Both normalize the constant term to one.
The C solver tries increasing degrees, solves the moment systems and checks
all remaining equations. The recovered denominator is
$L(z)=\prod_{i\in U}(1-X_i z)$.

With $D=E\cup U$ and $\Lambda=\Gamma L$, clearing denominators gives

$$
\Lambda S\equiv\Omega\pmod{z^r},\qquad
\Omega(z)=\sum_{i\in D}w_i u_i\prod_{h\in D\setminus\{i\}}(1-X_hz).
$$

The degree of $\Omega$ is below $|D|$ with the zero polynomial assigned
degree $-\infty$. The verifier checks the full congruence, including the
extra moment when $r$ is odd. This implies the usual congruence modulo
$z^{2t}$ for $t=\lfloor r/2\rfloor$. The record checker reconstructs this
sum by synthetic division independently of the decoder's truncated product.

Chien search tests $\Lambda(1/X_i)$ on the transmitted positions. A simple
root at $1/X_i$ isolates a single summand. Since the field has characteristic
two, the Forney magnitude for these zero-based moments is

$$
u_i=\frac{X_i\,\Omega(1/X_i)}{w_i\,\Lambda'(1/X_i)}.
$$

A declared erasure may have zero magnitude. Unknown errors must have
nonzero magnitude. The decoder checks the root count, the budget and the
corrected syndrome. Two candidate words within this budget could differ in
at most $e+2\nu\le r$ positions, contradicting $d=r+1$. Outside that budget
the miscorrection records show why zero syndrome alone cannot prove recovery.

For background on the modified Euclidean construction, see
[Decoding errors and erasures with the Euclidean algorithm](https://ntrs.nasa.gov/citations/19880003316).

## Binary checks

* The Golay generator `0xae3` divides $x^{23}+1$. Its 12 shifts generate
  4,096 distinct words. Adding even parity at bit 23 makes the generator
  rows mutually orthogonal. Dimension 12 in length 24 then gives self-duality.
  The full weight distribution proves distance eight. Remainder and parity
  distinguish every error of weight at most three. A weight-four mask
  sharing one of those syndromes would produce a nonzero word of weight
  at most seven. The C implementation instead encodes by systematic
  division and extends the punctured syndrome leaders using parity.
* Hamming parity-check columns are the binary expansions of $1,\ldots,n$.
  Each nonzero syndrome identifies one coordinate. Appending even parity
  to [7,4,3] leaves only $16\cdot9=144$ of 256 words covered at radius one.
  Word 3 is outside the union. The forged binary [7,5,3] claim would
  require 256 words of space when only 128 exist.
* The BCH checks work over the field of 16 elements with modulus `0x13`.
  The generator has roots at powers $1,\ldots,\delta-1$ of a primitive
  element, closed under squaring. A putative nonzero word of weight
  $s<\delta$ would vanish at the first $s$ roots. Its support columns
  form a square Vandermonde matrix with nonzero column scalings, so the
  coefficients would all be zero. Thus $\delta-1$ consecutive roots suffice.
  With $\delta$ consecutive roots the same argument gives the stronger
  bound $d\ge\delta+1$. Enumeration supplies equality in both examples.
