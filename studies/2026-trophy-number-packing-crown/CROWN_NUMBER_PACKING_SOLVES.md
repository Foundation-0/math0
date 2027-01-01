# A vanishing criterion for totient weights and a complete local ring of dimension three

## Scope and evidence

**N0.** The public statements used here are `TotientCompanionZero.lean`, lines 95 to 98, and `SurfaceConeCandidateSupport.lean`, lines 8 to 13, in the public statement set. Both import the same mathematics library. The first is a conditional assertion about a counting function and a coefficient. The second asks for the existence of a ring with specified algebraic properties.

It imposes no condition identifying the ring with a particular geometric cone.

**N1.** The proofs below derive the two assertions independently from their statements. The first proof also gives an exact converse for the count and pointwise vanishing before any limiting operation. The second constructs a witness in every finite dimension over the complex numbers.

**N2.** The finite checks described at the end concern examples and algebraic identities. They cannot establish a universal quantifier over all natural numbers or infinite series. The formal sources carry the status `uncompiled_source` pending a project build. The receipt records the separate status of source diagnostics. No claim of historical priority is made.

## 1. When the totient count vanishes

For a natural number \(d\), let \(E(d)\) mean that some positive integer \(n\) satisfies \(\varphi(n)=d\), where \(\varphi(n)\) counts the integers from 1 to \(n\) coprime to \(n\). Write \(\ell(d)\) for the least such \(n\), with value zero if no such integer exists. Every attained \(d\) is positive since 1 is counted.

Fix a natural number \(k\). Call an attained value \(d\) a seed if \(kd<\ell(d)\). The count \(N(k,x)\) is the cardinality, viewed as a real number, of the attained values satisfying
\[
  1\le d\le \lfloor x\rfloor_+,\qquad kx<\ell(d)\le(k+1)x .
\]
Here the floor is taken in the natural numbers. Use the public convention of division by zero giving zero. Set
\[
 f_k(r)=\min(1,(k+1)/r)-\min(1,k/r).
\]

### A stronger finite statement

The absence of a seed is equivalent to \(N(k,x)=0\) for every real \(x>0\). In the absence of a seed the count also vanishes at \(x=0\), and
\[
  AH(H,f_k,s)=0\quad(H\in\mathbb N,\ s\in\mathbb R),\qquad
  A(f_k,s)=0\quad(s\in\mathbb R).
\]
This includes \(k=0\) as a logical implication.

**Proof.** For \(x\ge0\), any counted \(d\) has \(d\le x\), hence

\[
 kd\le kx<\ell(d).
\]

It must be a seed. Conversely, for any seed take

\[
 x_0=\max\{d,\ell(d)/(k+1)\}.
\]

Then \(x_0\ge d\ge1\) and \(\ell(d)\le(k+1)x_0\). Both \(kd\) and \(k\ell(d)/(k+1)\) are strictly smaller than \(\ell(d)\), the second because \(\ell(d)>0\). Their maximum is \(kx_0\), which proves membership in the count. More precisely the whole interval of membership is \([x_0,\ell(d)/k)\) for \(k>0\), and \([x_0,\infty)\) for \(k=0\). This proves both directions, with the strict endpoint accounted for.

For \(r=0\) the two clipped terms are zero. For \(0<r\le k\) both are one. For \(r>k\) the second term is \(k/r\), so subtraction gives
\[
 f_k(r)=
 \begin{cases}
 0 & 0\le r\le k,\\
 \min(r-k,1)/r & r>k .
 \end{cases}
\]
Consequently \(f_k(\ell(d)/d)>0\) holds exactly at seeds. This also handles unattained values and \(d=0\).

To see why this determines the coefficient, isolate the only occurrences of the input function in its public definition. For each \(H,s\) there is a scalar \(B\) and a real family \(J(d)\), independent of \(f\), with

\[
 AH(H,f,s)=B\sum_d^{\mathrm{fin}}
  \begin{cases}
   (f(\ell(d)/d)/d)J(d) & E(d),\\
   0 & \text{otherwise}.
  \end{cases}
\]

Here \(B=\rho^{H(H-1)/2}(\gamma/\alpha(s))^H\) with natural arithmetic in the first exponent. The symbol \(J(d)\) denotes the entire inner finite-support sum over finite sets of tail data in the definition. This regrouping merely names the two existing factors. The argument applies to every real \(B\) and every real family \(J\), including arbitrary signed values.

No convergence or sign property is needed. Under the absence of seeds each outer summand vanishes separately. Its support is empty and its finite-support sum is zero. Thus every height gives zero. By definition \(A(f_k,s)\) is the limit along heights tending to infinity, and the constant zero sequence has limit zero.

Restriction to \(k>0\), \(x>0\) and \(0\le s<1\) proves the public assertion. \(\square\)

For example, \(\varphi(1)=\varphi(2)=1\) and \(\varphi(3)=2\). For \(k=1\) the first seed is \(d=2\), with \(x_0=2\), \(N(1,2)=1\) and \(f_1(3/2)=1/3\). The strict inequality excludes \(d=1\) at \(x=1\). The converse concerns the count only. Positive weight at one index by itself gives no conclusion about a limiting sum with signed inner factors.

## 2. A complete integrally closed local domain

For \(n\ge0\) let
\[
 R_n=\mathbb C[[X_1,\ldots,X_n]],\qquad
 \mathfrak m_n=(X_1,\ldots,X_n).
\]
Use constant series for the algebra structure. The witness will be \(R_3\). We prove that \(R_n\) is a Noetherian integrally closed local domain, complete for powers of its maximal ideal, of Krull dimension \(n\), and that its residue map on constants is bijective.

### Coefficients, units and completeness

A series assigns a complex number to each exponent vector in \(\mathbb N^n\). Addition is pointwise and multiplication sums over decompositions of each exponent as the sum of two vectors. These sums are finite. Grouping decompositions into three vectors gives associativity, and symmetry and distributivity give a commutative ring with identity 1.

For a nonzero series the lowest nonzero homogeneous part has finite degree, its order. Two such parts have nonzero product, since the lexicographically largest monomials in the two polynomials contribute the unique largest product monomial. That product of homogeneous parts is the lowest part of the product of the series. Orders therefore add and the ring is a domain.

The constant term is a surjective ring homomorphism. Its kernel consists of positive-order series and zero, precisely \(\mathfrak m_n\), by grouping each nonconstant monomial according to the first variable dividing it. A series of nonzero constant term can be written \(c(1-u)\) with \(c\ne0\) and \(u\in\mathfrak m_n\).

Its inverse is \(c^{-1}\sum_{i\ge0}u^i\), a well-defined series since only finitely many powers contribute to any degree. Thus all elements outside the kernel are units. The kernel is the unique maximal ideal. The constant-term map on the quotient and the map sending a scalar to its residue class are inverse. This proves bijectivity for the specified algebra map.

For \(r\ge0\), the ideal \(\mathfrak m_n^r\) comprises exactly the series with no terms of total degree below \(r\). Products give one inclusion. For the other, choose for every monomial of degree at least \(r\) a degree \(r\) divisor by taking exponents from the variables in order until reaching \(r\). There are only finitely many possible divisors.

Grouping the terms by these divisors gives a finite ideal expression. Thus compatible residues modulo all powers prescribe each coefficient uniquely once the precision exceeds its degree. The series of those coefficients realises all the residues. This proves both separation and completeness.

### A division argument reducing the number of variables

The case \(n=0\) is the field \(\mathbb C\), whose proper ideals consist of zero. For \(n>0\) put \(B=R_{n-1}\), \(\mathfrak b=\mathfrak m_{n-1}\) and \(T=X_n\). Grouping by the exponent of \(T\) identifies \(R_n\) with \(B[[T]]\).

Take any nonzero nonunit \(f\) of order \(d>0\). Its lowest homogeneous part is nonzero at some vector over \(\mathbb C\). Indeed a nonzero one-variable polynomial has at most its degree many roots by repeated division by linear factors.

In several variables, first choose the earlier coordinates so a nonzero coefficient of the last variable remains nonzero, by induction, then choose the last coordinate outside the finite root set. The vector is nonzero by homogeneity. Extend it to a basis and make it the last coordinate axis.

Linear substitution is defined degree by degree and has the inverse substitution, so it preserves ideals, units and primality under transport. On the new axis the series equals \(T^d u(T)\) with \(u(0)\ne0\). Multiplication by \(u^{-1}\) preserves its principal ideal. In these coordinates the normalised series has the form

\[
 F=T^d+h,\qquad h\in\mathfrak b[[T]],
\]

where the last notation means that every coefficient belongs to \(\mathfrak b\).

Let \(S\) delete the first \(d\) coefficients in \(T\) and shift all higher coefficients down by \(d\). For an arbitrary series \(g\), the condition that \(g-qF\) have degree less than \(d\) in \(T\), allowing zero, is

\[
 q=Sg-S(hq).
\]

Iterate this equation from \(q_0=0\). If two inputs differ coefficientwise by elements of \(\mathfrak b^j\), the outputs differ coefficientwise by elements of \(\mathfrak b^{j+1}\). This follows from the finite convolution at each index. Consecutive iterates therefore agree to increasing precision, starting at precision zero.

Completeness of \(B\) gives a coefficientwise limit, and the same precision gain shows that it solves the equation. Any two solutions agree modulo every power and hence coincide. Thus \(g=qF+r\) uniquely with \(r\in B[T]\) of degree below \(d\).

Apply this to \(g=T^d\). Reduction of the fixed point equation modulo \(\mathfrak b\) gives \(q\equiv1\). Its constant coefficient is a unit of \(B\), so \(q\) is a unit of \(R_n\). We obtain

\[
 P=qF=T^d-r\in B[T],\qquad P\bmod\mathfrak b=T^d .
\]

The polynomial is monic and associated to \(F\). The map from \(B[T]\) to \(R_n/(F)\) is surjective by division. Ordinary division by the monic \(P\) cancels leading terms inside \(B[T]\). Its remainder agrees with the unique series remainder since the ideals coincide. The kernel is therefore \((P)\). In particular

\[
 R_n/(F)\cong B[T]/(P)
\]

is free over \(B\) on the \(d\) classes of \(1,T,\ldots,T^{d-1}\).

### Finite generation and integral closure

Suppose inductively that \(B\) is Noetherian and factorial, as holds for the base field. Every submodule of \(B^d\) is finitely generated. For the induction on \(d\), project onto the last coordinate, lift finitely many generators of the resulting ideal, and add generators of the kernel in \(B^{d-1}\). The base case \(d=0\) is immediate.

Now any nonzero proper ideal of \(R_n\) contains some \(f\) as above. After the coordinate change its image modulo \((F)\) is a submodule of the free module just exhibited. Lift its generators and add \(F\). This generates the ideal, and the inverse substitution transports the generators back. Zero and the unit ideal are already finitely generated, proving Noetherianity.

For factoriality take \(f\) irreducible. Its associated polynomial \(P\) must be irreducible over \(K=\operatorname{Frac}(B)\). To prove this, suppose it has a factorisation into two positive-degree polynomials over \(K\).

Clear denominators in each factor and remove the greatest common divisor of its coefficients, writing \(P=cUV\) with \(c\in K^\times\) and \(U,V\) primitive over \(B\). A prime of \(B\) cannot divide every coefficient of \(UV\), since reduction modulo that prime gives two nonzero polynomials over a domain and hence a nonzero product. Write \(c=a/b\) in lowest terms.

Any prime dividing \(b\) would then divide all coefficients of \(UV\) by \(bP=aUV\). Thus \(b\) is a unit. Monicity forces \(c\) and both leading coefficients to be units, so we can take both factors monic over \(B\). Modulo \(\mathfrak b\) their degrees are preserved and their product is \(T^d\).

Each reduction is a positive power of \(T\), since the lowest and highest nonzero exponents add separately in products. Hence both constant coefficients lie in \(\mathfrak b\). Both factors are nonunits in \(R_n\), contradicting irreducibility.

By uniqueness of monic remainders, \(B[T]/(P)\) embeds into \(K[T]/(P)\). The latter is a field since the Euclidean algorithm gives a polynomial inverse modulo the irreducible \(P\) for every nonzero class. Thus \((F)\) is prime and so is the original \((f)\).

Every nonzero nonunit factors into irreducibles by induction on order, since splitting into two nonunits strictly lowers each order. Primality gives uniqueness by successive cancellation. This completes the induction on factoriality.

Finally let \(a/b\) in the fraction field be in lowest terms and integral over \(R_n\). Multiplying its monic equation of degree \(m\) by \(b^m\) gives \(b\mid a^m\). Any prime of \(b\) would divide \(a\), so \(b\) is a unit. This proves integral closure.

### Dimension

The ideals generated by the first \(j\) variables, for \(0\le j\le n\), form a strictly increasing chain of primes. Killing these variables leaves a series domain in the remaining variables, and the next variable survives in that quotient. The kernel description follows by grouping monomials divisible by a killed variable. Hence the dimension is at least \(n\).

For the reverse bound assume \(\dim B=n-1\). Any finite chain of primes can be extended downwards to start at zero since the ring is a domain. If there is a first nonzero prime, choose a nonzero \(f\) in it. Transport the chain by the coordinate change above and pass from that prime onwards to the quotient \(D=B[T]/(P)\), preserving strict inclusions.

Comparable distinct primes of \(D\) contract to distinct primes of \(B\). Indeed, suppose \(Q\subsetneq Q'\) have the same contraction \(\mathfrak p\). Then \(D/Q\) is a domain finite as a module over the embedded domain \(B/\mathfrak p\). Invert all nonzero elements of that subring.

The resulting domain is a finite-dimensional algebra over its fraction field, hence a field since multiplication by a nonzero element is an injective endomorphism and therefore surjective. But \(Q'/Q\) would yield a nonzero proper ideal there. A nonzero element stays nonzero in the domain, and the ideal avoids all inverted elements, so it cannot contain 1 after localisation.

This contradiction proves strict contraction.

Consequently at most \(n-1\) strict inclusions occur after the first nonzero prime. Including the step from zero gives at most \(n\), and a chain consisting only of zero also satisfies the bound. This completes the induction. Taking \(n=3\) supplies every property in the public existential statement. \(\square\)

## Exact finite checks

The standalone script `verify_crown_number_packing.py` uses integer and rational arithmetic. These checks have explicit finite ranges.

* For \(1\le n\le256\), direct coprimality counts give 80 distinct totients. Their first occurrences are genuine least preimages because all smaller positive arguments were examined. For \(d=1,2,4,6,8,10,12\) the corresponding preimages are \(1,3,5,7,15,11,13\). The largest ratio on these seven is \(15/8\). Over all 80 it is \(255/128\). Neither is a bound on all totients.

* For \(k=0,\ldots,5\) and \(x=j/4\), \(0\le j\le1024\), the 6,150 sampled windows agree with the membership intervals. The script also restricts the sample to indices with \(\ell(d)\le kd\), checks emptiness there, tests the converse at each sampled seed, and checks vanishing against signed inner factors.

* The 80 nonzero polynomials with coefficients in \(\{-1,0,1\}\) on \(1,X,Y,T\) give 6,400 ordered products. The script tests initial forms, residue arithmetic and successive coordinate specialisations on them. Through total degree seven the inverse of \(1-X/2+2Y/3-3T/5\) agrees coefficientwise with the multinomial expansion and is compatible under truncation.

  The number of monomials of degree below \(n\) in three variables is \(\binom{n+2}{3}\), since adding a slack exponent gives four nonnegative exponents summing to \(n-1\), encoded by three separators among \(n+2\) positions. At precision eight this gives 120.

* For \(F=T^2-X-YT-XT^3\), division of \(T^2\) uses \(q_0=0\) and \(q_{i+1}=1+S((X+YT+XT^3)q_i)\) with shift two. The checks use precisions one through eight for the ideal \((X,Y)\), with no truncation in \(T\). They verify the gain in precision, the unit quotient, the monic quadratic \(q_i F\) modulo \((X,Y)^i\), its reduction to \(T^2\) and the remainder identity.

* Six mutations alter a least preimage, a clipped value, the strict lower endpoint, an inverse coefficient, a truncation and the quadratic degree condition. Each must fail for its intended reason.
