# Unit-separated probes over a power-of-two modulus

The interpolation engine needs invertible probe scales and invertible pairwise differences. Multiplication modulo a power of two alone cannot supply even two such scales. Both units would be odd, so their difference would be even. An extension preserves modular coefficient arithmetic and supplies the missing probes.

## Representation and arithmetic

For a coefficient modulus \(M=2^w\), let \(f\) be a monic polynomial of degree \(k\) with binary coefficients, irreducible modulo two. Use

\[
 A=(\mathbb Z/M\mathbb Z)[X]/(f),\qquad Q=2^k.
\]

Monic division gives a unique representative of degree below \(k\). The integer \(\sum_{j<k}a_j M^j\) stores its coefficients in exactly \(wk\) bits. Every pattern is valid, including the all-ones word. A block of preexisting bits can therefore be borrowed without any range conversion. Ring addition reduces each coefficient separately.

Multiplication accumulates scalar multiples of the first operand and advances that operand by multiplication by \(X\). At each advance, replace the overflowing term \(cX^k\) by \(-c(f-X^k)\). For \(w=1\), addition and subtraction are XOR. For \(k=1\) the representation gives ordinary modular arithmetic on one coefficient.

The implementation chooses the first monic odd polynomial of the given degree in increasing binary order passing the following test. For every \(1\le i\le\lfloor k/2\rfloor\), require \(\gcd(f,X^{2^i}-X)=1\) over the binary field. A reducible polynomial has a factor of degree \(i\le k/2\) irreducible over this field. Its residue field has size \(2^i\), so that factor fails the test.

Conversely an irreducible degree-\(k\) polynomial passes because its generating root has Frobenius orbit of length \(k\). Repeated squaring modulo the candidate suffices. Degree one uses \(X+1\).

## Sharp probe count

Reduction of coefficients modulo two sends \(A\) onto \(\mathbb F_Q\) with kernel \(2A\). An element with zero residue is a nonunit. For any other element \(a\), lift the inverse of its residue to \(b\). Then \(ab=1-e\), where \(e\in 2A\) and \(e^w=0\). Thus \(b\sum_{i=0}^{w-1}e^i\) inverts \(a\). The group of units has order \(U=(Q-1)2^{(w-1)k}\).

The executable computes \(a^{U-1}\) and checks its product with \(a\) for extension degrees above one. Ordinary modular inversion suffices at degree one.

Lift residue index \(i\) by taking its binary digits as coefficients in \(A\). This section need not preserve multiplication or addition. Distinct lifts have unit differences. Conversely, two representatives of the same residue have nonunit difference. Consequently at most \(Q-1\) unit probes can have all differences invertible, and the nonzero lifts attain that bound.

With a degree-\(D\) polynomial this yields the sharp requirement

\[
 k\ge\lceil\log_2(D+2)\rceil
\]

for the scheme using \(D+1\) separated nonzero probes in one extension. At most \(D\) distinct unit probes cannot recover the constant of **every** degree-at-most-\(D\) polynomial. The product of the factors \((X-z)\) over the queried probes vanishes there but has unit constant, indistinguishable from zero at every query.

This argument also applies along the all-zero transcript of an adaptive deterministic procedure. It concerns black-box line interpolation. A particular gate may carry more information.

For odd prime \(p\), the code uses ordinary arithmetic in \(\mathbb F_p\) with the same probe count \(p-1\). Each input symbol belongs to \([0,p)\). The top unused binary codes of a \(\lceil\log_2 p\rceil\)-bit cell have no residue interpretation here. For arbitrary raw bit strings choose the power-of-two representation.

## Accounting and tests

In a registered circuit, each fixed-parameter arithmetic operation may be a combinational map. The claimed register widths count clocked state. Arithmetic circuit area, logic depth, and host-language object size are separate costs.

For sequential arithmetic, the multiplier, exponentiation loop and modulus search each need a constant number of integers of \(O(wk)\) bits, with counters bounded by the same order. They require no field tables. Encoding a monic binary modulus as a runtime parameter would take \(k\) bits with the leading one implicit.

The executable's small-case test computes full polynomial convolutions followed by long division. It checks each product, membership in the unit group by exhaustive search, all inverses, and every unordered pair of lifted residues. The test oracle's coefficient list and enumeration counters belong to verification. They are outside the interpolation procedure.
