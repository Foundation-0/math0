# Algebraic appendix for Erdős #276

## Exactly where a recurrence factorization is possible

Write $K=\mathbf Q(\sqrt5)$, $\phi=(1+\sqrt5)/2$, $O=\mathbf Z[\phi]$, and use a bar for conjugation. Write $F(B)=(B-\bar B)/\sqrt5$, $T(B)=B+\bar B$ and $N(B)=B\bar B$. Take any coprime integer seeds and put $C=a_1-a_0+a_0\phi$. Then
$$
a_n=F(C\phi^n)\qquad(n\in\mathbf Z).
$$
This extends the recurrence uniquely backwards. An element of $O$ is primitive if its two integer coordinates are coprime. Every $A_r=C\phi^r$ is primitive since $\phi$ is a unit. A **C-finite sequence** here takes rational values and satisfies a fixed linear recurrence with rational constant coefficients, at least eventually.

Call $r$ eligible if for some prime $q$ and primitive $D\in O$ with $\sqrt5\nmid D$ one has
$$
 A_r=\pm D^q,\qquad\text{or}\qquad A_r=\pm\sqrt5\,D^q\quad(q\text{ odd}). \tag{1}
$$

**Theorem 1.** Eligibility is equivalent to the existence of some $d>0$ and C-finite factors $U,V$ with
$$
 a_{r+dk}=U(k)V(k)\quad\text{for all sufficiently large }k,
$$
where both factors are integers of absolute value greater than one eventually, and neither becomes a single geometric sequence $c b^k$ eventually under any dilation $k\mapsto hk$, $h\ge1$. In fact, for ineligible $r$, every eventual C-finite product identity, even without integrality or size conditions, reduces on a dilation to one factor $c b^k$ with $b,c\in\mathbf Q^*$.

**Theorem 2.** Suppose a finite menu of prime divisibility tests and products of C-finite sequences certifies compositeness of every sufficiently large term. Each product can be used on any subset of a progression $n=r+dk$, $k\ge0$, wherever it equals $a_n$ with both factors integers of absolute value greater than one. Different progressions and factors are allowed, and a prime test is usable only when the prime is a proper divisor. Then the following conclusions hold.

* If $|N(C)|\notin\{1,5\}$, the eligible indices form a finite union of residue classes, with at most one class modulo each of the finitely many possible primes $q$. A finite set of primes must cover the **entire complement** of those classes. Conversely such a cover suffices for a finite menu for the tail, assuming positive seeds.
* If the two-sided sequence contains $1$ or $-1$, **no such menu exists**. In fact every such menu leaves gaps of positive lower density among the nonnegative indices. This includes the exceptional norms $|N(C)|\in\{1,5\}$.

Here the first conclusion concerns prime divisibility, without the proper-divisor restriction at the finitely many early indices. Neither theorem asserts that all integer factorizations of a sequence have recurrence factors. In particular, the theorems give no conclusion about a menu with infinitely many separate rules, or one involving a primality obstruction unrelated to an explicit product or prime test.

## Proof of Theorem 1

**Elementary facts on $O$.** The algebraic integers of $K$ are exactly $O$. Indeed, for $(t+u\sqrt5)/2$ with $t,u$ rational, integrality forces integral trace $t$ and norm $(t^2-5u^2)/4$, so $5u^2$ integral forces $u$ integral and the parities agree. The units are $\pm\phi^j$. To see this, scale the real value of a unit by a sign and power of $\phi$ into $[1,\phi)$. Its integer trace is $x+1/x$ or $x-1/x$, each allowing only $x=1$ in that interval.

For a rational prime $\ell\ne5$, the reduction of $X^2-X-1$ is separable, so $O/\ell O$ is a field or a product of fields. Thus no nonzero element becomes zero on raising to a positive power. Modulo 5 the ring is $\mathbf F_5[\epsilon]/(\epsilon^2)$ with $\epsilon$ the image of $\sqrt5$. An element is a unit there exactly when it is not divisible in $O$ by $\sqrt5$. Consequently a primitive $E$ either has $\sqrt5\nmid E$ or is $\sqrt5 D$ with $D$ primitive and $\sqrt5\nmid D$. In either case, for primitive $D$ prime to $\sqrt5$, both $D^j$ and $\sqrt5 D^j$ are primitive for every $j\ge1$.

**Projective powers.** Put $A=A_r$ and $R=\bar A/A$. For any prime $q$, the condition in (1) for that $q$ is equivalent to $R=t^q$ with $t\in K$ of norm 1. Indeed such a $t$ has the form $\bar E/E$ with primitive $E\in O$. Start with $1+\bar t$ if $t\ne-1$ and $\sqrt5$ otherwise, then rescale rationally. Now $A/E^q$ is rational. If $E$ contains $\sqrt5$, strip that factor and remove the rational content $5^{\lfloor q/2\rfloor}$ from $E^q$. What remains is primitive by the preceding paragraph and agrees with $A$ up to sign. Conversely (1) gives $t=\bar D/D$ or, in the second case, $-\bar D/D$.

**Binomial test.** Over a characteristic-zero field $L$, the polynomial $X^d-z$ for $z\ne0$ is irreducible if $z\notin L^p$ for every prime $p\mid d$ and $z\notin-4L^4$ when $4\mid d$. For completeness, a prime-degree binomial $X^p-u$ with a root of degree $e<p$ makes $u^e$ a $p$th power by taking norms, hence makes $u$ a $p$th power. Build the exponent $d$ by prime factors, all twos first. Once $X^m-z$ is irreducible with root $w$, the next step multiplies the degree by $p$ unless $w$ is a $p$th power in $L(w)$. For odd $p$ this would make $(-1)^{m+1}z$ a $p$th power by norm, impossible. For $m=2^j$, $j\ge1$, if $w$ were square, taking norms down to $L(\sqrt z)$ would make $\pm\sqrt z$ square. Expanding $(x+y\sqrt z)^2=\pm\sqrt z$ gives $x^2=-zy^2$ and $2xy=\pm1$, hence $z=-4x^4$. This proves the test.

If $r$ is ineligible, $R$ is no odd prime power in $K$, since the norm of any such root is 1. Also $R\notin-4K^4$ since this would require $N(u)=\pm1/2$ for some $u\in K$. The 2-adic valuation of a nonzero rational norm from $K$ is even, as $x^2+xy-y^2$ is odd for integral $x,y$ not both even, and clearing denominators multiplies the norm by a square. If $R=t^2$, necessarily $N(t)=-1$.

For all $m>0$ consider the Laurent polynomial
$$
 H_m(X)=\frac{A X^m-\bar A X^{-m}}{\sqrt5}.
$$
It is fixed by the involution $P\mapsto\bar P(X^{-1})$. **Every factorization into two invariant Laurent polynomials over $K$ has a constant factor.** When $R$ is nonsquare the binomial test gives irreducibility of $X^{2m}-R$. When $R=t^2$, the two factors $X^m\pm t$ are irreducible. The negative norm excludes squares and $-4K^4$, and an odd prime power would make $R$ one. The involution interchanges these two factors up to Laurent units because $\bar t=-1/t$. In both cases one invariant factor must be a Laurent unit. The invariant units are just nonzero rational constants.

**Reduction of general C-finite products.** Here we justify that allowing other characteristic roots cannot circumvent the Laurent test. Over a finite Galois extension containing $K$ and the characteristic roots of both sequences, each eventual C-finite sequence is a sum of polynomial multiples of $\lambda^k$ for nonzero roots $\lambda$. This follows by Jordan form of the companion matrix, the zero eigenvalue giving only a transient. Such expansions with distinct bases are unique even on a tail. Indeed, the shift minus $\lambda$ annihilates the $\lambda$-summand after sufficiently many applications, while preserving the degree and nonvanishing of every other summand.

Take the multiplicative group generated by all roots used, their conjugates and $\phi$ and its conjugate. It is finitely generated. Dilate $k\mapsto hk$ with $h$ even and divisible by the torsion order, and denote the group of $h$th powers by $\Gamma$. This Galois-stable group is free abelian. By uniqueness, an eventual product identity is an equality in the group ring of $\Gamma$ over the splitting field with an extra polynomial variable for $k$. This ring is a polynomial ring over a Laurent polynomial domain. The target has degree zero in $k$, so each factor has degree zero as well.

Choose a basis of $\Gamma$ with $\phi^{dh}=\delta^l$ for a basis element $\delta$ and $l>0$ by dividing the exponent vector by its coordinate gcd. The target uses only $\delta^l$ and $\delta^{-l}$. In every other coordinate the difference of maximal and minimal exponents is zero. These differences add under products because leading and trailing coefficients multiply without cancellation. Thus each factor's support is contained in a coset $\rho\langle\delta\rangle$, and the two cosets multiply to $\langle\delta\rangle$.

An automorphism fixing $K$ fixes $\delta$ by torsion-freeness and preserves the finite support of each factor by rationality. As its action on that support must translate the exponents by a single integer, it fixes each element individually. Uniqueness fixes their coefficients as well, so both are in $K$. In particular $\delta\in K$ is a unit since a positive power is a unit of $O$. Write $\delta=\pm\phi^w$. Conjugation sends $\delta$ to $\delta^{-1}$ by evenness of $h$ and torsion-freeness. It preserves each support, hence $\bar\rho=\rho\delta^s$ for some integer $s$. Every base in that support has the same norm $b=N(\rho)\in\mathbf Q^*$, and the other support has norm $b^{-1}$. The equality $\rho^2=b\delta^{-s}$ now gives, on taking a further dilation by 4,
$$
 U(4hk)=b^{2k}P(\phi^{2k}),\qquad
 V(4hk)=b^{-2k}Q(\phi^{2k})
$$
with $P,Q\in K[X^{\pm1}]$. Rationality of each value forces both Laurent polynomials to be invariant, by equality at infinitely many distinct arguments. Their product is $H_{2dh}$ for the same reason. The Laurent test proves the necessary conclusion.

**Construction on eligible classes.** For (1), take $B=D\phi^{2k}$. At $n=r+2qk$ the term, up to sign, is one of
$$
 F(B^q)=F(B)\sum_{i=0}^{q-1}B^{q-1-i}\bar B^i,\qquad
 T(B^q)=T(B)\sum_{i=0}^{q-1}(-1)^i B^{q-1-i}\bar B^i .
$$
The second identity uses odd $q$. Each sum is an integral element fixed by conjugation, hence a rational integer. The factors are C-finite, as their expansions use powers of $\phi^{2k}$ with Galois-stable bases and coefficients. Each has at least two distinct positive bases with nonzero coefficients, even on dilations. Since $|B|$ tends to infinity and $|\bar B|$ tends to zero, all factors eventually have absolute value greater than one. This proves Theorem 1.

## Proof of Theorem 2

For $|N(C)|\notin\{1,5\}$ put $J=|N(C)|/5^{v_5(N(C))}$. Primitivity gives $v_5(N(C))\le1$ by reduction modulo 5 as above. Thus $J>1$. A prime $q$ in (1) must divide every positive prime exponent of $J$. For any fixed $q$ the choice of the first or second case of (1) is forced by the 5-adic valuation. Two solutions at $r,s$ imply $\phi^{r-s}=\pm(D_r/D_s)^q$ and $D_r/D_s$ must be a unit. Therefore $q\mid r-s$, and a single solution propagates to the whole class by multiplying $D$ by powers of $\phi$. These finitely many tests are effective, for example by taking $q$th roots in the two real embeddings and testing the finitely many sign choices for membership in $O$. The construction in Theorem 1 also works with $B=D\phi^k$ instead of $D\phi^{2k}$, so it supplies products on entire eligible classes. The finite prime cover of the complement then suffices on the tail.

To prove necessity, first fix **any** ineligible $r$ and restrict to $n=r+Lk$ with $L$ a common multiple of all menu strides, enlarged to include the eligibility moduli when these are finite. Discard incompatible menu progressions and pull back compatible sequences to $k$ by their affine changes of index, ignoring finitely many initial terms. This preserves the C-finite property. Dilate $k$ to kill torsion as in Theorem 1 simultaneously for all products, and include the additional factor 4 in the dilation. For each product identity valid on this entire tail, the proof of Theorem 1 yields a geometric factor $c b^k$. If it ever serves at arbitrarily large $k$, then $b$ is an integer by denominator growth. If $|b|>1$, choose a prime dividing $b$. It divides the geometric factor at all large indices where that factor is integral. For $|b|=1$, the factor must have $|c|$ an integer greater than one, so choose a prime dividing $c$. In either case we have a single prime test covering all its uses on the tail. Products unusable beyond a finite bound can be discarded.

For every other product take its difference from the target. The product of all these differences (or 1 for an empty collection) is a nonzero element of the torsion-free group ring with polynomial variable. On any further progression $k=u+vj$, $v>0$, it is still a nonzero exponential polynomial. Distinct bases remain distinct after taking $v$th powers, and substituting $u+vj$ in a nonzero polynomial preserves nonvanishing as a polynomial. This sequence has nonzero values with bounded gaps on the tail, since it satisfies a fixed recurrence and a run of zeros as long as its order would force the whole remaining tail to vanish, contradicting uniqueness.

The prime tests, including those just obtained from geometric factors, are periodic in the original index because $(x,y)\mapsto(y,x+y)$ is invertible modulo every prime. If these primes leave any point of the restricted progression uncovered they miss a full further progression. The nonzero values just found then give gaps of positive lower density in the menu. Therefore a successful menu forces a finite prime cover of this restricted progression.

For clarity about the dilation in this argument, to get a finite cover of the **whole** complement, start with the finitely many ineligible classes modulo $L$. Kill torsion by a common dilation $h$ divisible by 2 for the pulled-back bases on all those classes, and refine each class into *all* $4h$ subclasses. The bases on a subclass are the same $4h$th powers regardless of its offset. Apply the preceding argument separately with the new offset, using its ineligible starting index. Equivalently, before dilating, shift the index of each pulled-back sequence by $u$ for each $0\le u<4h$. No further dilation is needed because the same $h$ works after every shift. The union of the resulting finite prime sets covers the complement, including early and negative indices by periodicity.

Finally suppose $a_j=\pm1$. We show that some such $j$ is ineligible. If (1) holds at this $j$ with $q$ odd and $A_j=\pm D^q$, the real numbers $x=D,y=\bar D$ are distinct and $|x-y|\ge\sqrt5$. Expanding about the midpoint gives
$$
 |F(D^q)|\ge\frac{|x-y|^q}{2^{q-1}\sqrt5}>1.
$$
In the second case $T(D^q)=\pm1$ forces $x+y$ nonzero. For $x\ne y$ the same expansion gives
$$
 |T(D^q)|\ge q|x+y|\left(\frac{|x-y|}{2}\right)^{q-1}>1.
$$
For $x=y$ the trace is even. If instead $q=2$, $1=|F(D)T(D)|$ forces $F(D),T(D)\in\{1,-1\}$. Then $D=\pm\phi^{\pm1}$, so $A_j=\pm\phi^{\pm2}$. Move one position towards exponent zero to obtain a new unit term with $N(A_j)=-1$, excluding a square, and the odd-prime argument still applies. The exceptional norms also give unit terms, since $C$ must be a unit or $\sqrt5$ times a unit, and $F(\phi)=F(\sqrt5\phi)=1$.

Use the restricted progression argument through this ineligible unit index. No finite set of primes can cover the progression, since periodicity reproduces the unit residue simultaneously for every prime in the set. The positive lower density conclusion follows. This completes the proof.

## Application to the fixed pair in the certificate

Let $Q$ denote the integer in the field `q` of [the certificate](../verify/certificate.json), with $T_0=2Q+1$, and take $C=((T_0+\sqrt5)/2)^2$. Then $N(C)=H^2$ where $H=Q(Q+1)-1$. Direct reduction on the given integer gives $H\equiv6498=18\cdot19^2\pmod{19^3}$. Thus $v_{19}(N(C))=4$, forcing any prime exponent in (1) to divide 4. Only 2 can occur, and 0 is eligible. Precisely the even class admits the products in Theorem 1. A finite prime cover of the odd class is therefore forced for **any** finite menu of the stated kind proving compositeness on the tail. This says nothing about whether additional prime tests could suffice for the even class.

## Two restrictions specific to the published prime sets

Let $I$ be the thirty primes from Ismailescu and Son, as given in the certificate. Let $G$ be the following union of the Vsemirnov primes and the additional primes attributed to Graham, Knuth, Wilf and Nicol on page 2 of [Ismailescu and Son](https://cs.uwaterloo.ca/journals/JIS/VOL17/Ismailescu/ism8.pdf).
$$
G=\{2,3,5,7,11,17,19,23,31,41,47,53,61,107,109,181,541,1087,1103,2207,2521,4481,5779\}.
$$

**Theorem 3.** Fix either prime set, and allow any coprime seeds with $|N(C)|\notin\{1,5\}$. Suppose that every sufficiently large index is either hit by the chosen prime set or eligible under (1).

* With $G$, the chosen primes must already cover all indices.
* With $I$, either the chosen primes already cover all indices, or the entire set of indices missed by the primes lies in one eligible parity class arising from a square. In the latter case a shift gives $A_r=\pm D^2$, and the factorization $F(B^2)=F(B)T(B)$ suffices on that class.

This concerns the prime sets themselves, including all choices of residues compatible with a single pair of seeds. It applies in particular to finite menus using these primes plus C-finite products neither of whose factors becomes geometric on **any arithmetic subprogression**. Indeed the proof of Theorem 2 gives gaps if the primes miss an ineligible index, since the hypothetical geometric alternatives are excluded. Restricting genuine products this way rules out introducing further primes through disguised constant factors such as $p\cdot(a_n/p)$.

**Proof.** In the group
$$
 \mathcal G_p=(O/pO)^*/\mathbf F_p^*
$$
the class of $\phi$ has order $z=z(p)$, the smallest positive index with $p\mid F(\phi^z)$. This follows by taking the $\phi$-coordinate in $O/pO$. The group size $B$ is $p-1$ for $p\equiv\pm1\pmod5$, $p+1$ for $p\equiv\pm2\pmod5$, and 5 at $p=5$. For odd $p\ne5$ this follows by quadratic reciprocity from the discriminant 5 and the two possibilities $\mathbf F_p^2,\mathbf F_{p^2}$ for the quadratic algebra. At 2 it is $\mathbf F_4$, and at 5 the dual-number description above gives the size. Set $d=B/z$.

If $p$ hits any index, the corresponding $A_n$ is a nonzero scalar modulo $p$ by primitivity, hence all $A_m$ are units there. The hit indices are one residue modulo $z$. If $r$ is eligible for a prime $s$, then $[A_r]$ is an $s$th power in $\mathcal G_p$. In (1) the $\sqrt5$ case can only occur for a hitting prime with $p\ne5$, and its class has order dividing 2, so is an $s$th power for odd $s$. Consequently $[\phi]^{n-r}$ is an $s$th power at every hit. Raising to the power $B/s$ when $s\mid z$ gives
$$
 s\mid z,\quad s\nmid d\quad\Longrightarrow\quad n\equiv r\pmod s. \tag{2}
$$

For each prime $s$ let $E_s$ consist of the chosen primes with $s\mid\gcd(z,d)$. If $|E_s|<s-1$, any eligible class modulo $s$ can be removed from the covering argument. Indeed, take any index outside all other eligible classes, and change its $s$-coordinate by CRT so that it misses both the eligible residue modulo $s$ and the hit residues modulo $s$ from $E_s$. Keep the coordinates at all other prime powers dividing the ranks and the other eligibility moduli fixed. The new index can be arbitrarily large. By (2) any prime hitting this index must have $s\nmid z$, hence also hits the original index. This removal can be repeated.

Here are the required finite data. The two period lcms are $5040$ for $I$ and $8640$ for $G$. For $I$, $E_5=\{1601\}$ and $E_7=\{764940961\}$. For $G$ both are empty. Thus all prime exponents other than 2 and 3 can be removed. Let $S\subseteq\{2,3\}$ be the remaining exponents. On the complement of their eligible classes, a hit class has relative density at most
$$
 w_S(p)=\frac1{z(p)}\prod_{\substack{s\in S\\s\mid z(p)}}\frac{s}{s-1},
$$
by CRT. The relative density is zero if any $s\in S$ divides $z$ but does not divide $d$, by (2). Summing the bounds over the remaining primes gives the following exact values.

| Prime set | $S=\{2\}$ | $S=\{3\}$ | $S=\{2,3\}$ |
|---|---:|---:|---:|
| $I$ | $2021/1260$ | $1103/1680$ | $113/120$ |
| $G$ | $859/864$ | $14/15$ | $199/480$ |

The entries can be reproduced by starting with $(0,1)$ modulo each prime, iterating $(u,v)\mapsto(v,u+v)$ until the first positive return of the first coordinate to zero, then using $z$ equal to the step count and $d=B/z$ in the displayed sum. A total below one precludes coverage of the complement. Thus $S$ must be empty for $G$ and empty or $\{2\}$ for $I$, proving the claims. The square alternative occurs for $I$ in the certificate because $a_0=T_0$ itself is a prime outside $I$, a miss which repeats by periodicity, and the primes cover the odd class.

An explicit potential shortcut concerns the parity subsequences $b_j=a_{2j+r}$, which satisfy $b_{j+2}=3b_{j+1}-b_j$. [Dubickas, Novikas and Šiurys, pp. 1747–1748](https://web.vu.lt/mif/j.siurys/files/2013/10/sdarticle.pdf#page=11) use $3,2,7,47,23,1103$ for this latter recurrence. Their set lies inside $G$. There is a direct obstruction to placing their cover opposite a square factorization. If $A_r=\pm D^2$ and $D\phi^j=x+y\phi$, then
$$
 |a_{r+2j+1}|=F((x+y\phi)^2\phi)=(x+y)^2+y^2.
$$
The two entries are coprime. No prime congruent to 3 modulo 4 divides this sum, since $-1$ is a nonsquare modulo such a prime. The only remaining prime in their list is 2, which hits a single class modulo 3 in $j$.

## A converse for arbitrary finite prime sets

The local restriction (2) is also sufficient for constructing seeds with specified identity classes and specified prime hits, subject to the blank cases below. This gives a finite test for adapting a chosen set of primes. It does not decide whether a larger set of primes covers the constructed sequence.

Let $S$ be a nonempty finite set of prime exponents and $s=\prod_{q\in S}q$. By a common shift, put all the requested eligibility classes at $0\bmod q$. Choose $\eta=0$ or $1$, with $\eta=1$ allowed only for odd $s$. Seek a seed with $A_0=\pm(\sqrt5)^\eta D^s$, where $D$ is primitive and prime to $\sqrt5$. This form exhausts simultaneous eligibility after shifting. Indeed, for each $q$ the ratio $\bar A_0/A_0$ is a $q$th power in the norm-one group over $K$. In any abelian group these conditions imply it is an $s$th power, by taking a Bézout combination of the integers $s/q$. The primitive-content argument for (1) works unchanged with $s$ in place of $q$.

For each prime $p$ in a finite set $P$, prescribe one hit class $c_p\bmod z(p)$ or a blank meaning it hits no term. The following conditions are necessary and sufficient.

1. For every prescribed class and every $q\in S$ with $q\mid z$ and $q\nmid d$, require $q\mid c_p$.
2. When $p=5$, a blank is mandatory for $\eta=1$ and forbidden for $\eta=0$.
3. At a split prime $p\equiv\pm1\bmod5$ a blank is always possible. At an inert prime $p\equiv\pm2\bmod5$ it is possible exactly if $d\nmid s$.

To prove the assertion, the group $\mathcal G_p$ is cyclic, using the multiplicative group of a finite field in the inert and split cases and order 5 in the ramified case. In this group $[\phi]$ is a generator raised to $du$ with $\gcd(u,z)=1$. For a hit we need $[\phi]^{-c_p}$ to be an $s$th power, as the multiplier $[\sqrt5]^\eta$ when present is itself an $s$th power for $p\ne5$. Solvability is exactly $\gcd(s,B)\mid du c_p$, equivalent to condition 1. At 5 the unit case always gives a hit because $z=B=5$, while the nonunit case yields none. At a split prime take the residue of $D$ to be $(1,0)$ for a desired blank. At an inert prime a primitive $D$ is a unit modulo $p$, so a blank is possible exactly when the subgroup of $s$th powers is not contained in $\langle[\phi]\rangle$. This is $d\nmid s$.

For sufficiency choose all these local values and include a unit residue at 5 if 5 is absent. Combine the two coordinates of $D=x+y\phi$ by CRT. Fix any positive lift $y$. For the finitely many primes dividing $y$ outside the imposed moduli, require $x\equiv1$ modulo each. At primes dividing $y$ in the imposed moduli we already have nonzero $x$ by construction. Thus arbitrarily large positive lifts $x$ give primitive $D$, and $A_0=(\sqrt5)^\eta D^s$ is primitive with arbitrarily large absolute norm.

Finally the union of the prescribed hit classes needs to cover just $\gcd(n,s)=1$ for the requested hybrid proof. On $q\mid n$ for $q\in S$, use the product in Theorem 1 with $B=D^{s/q}\phi^{n/q}$. All terms and absolute factor sizes grow on the respective progressions, so a sufficiently large shift divisible by $s$ and all prescribed ranks supplies positive, coprime seeds with every term composite and the requested classes unchanged. Requiring at least one residue missed by $P$ is another finite test. It leaves open the essential quantifier over every other finite prime set.
