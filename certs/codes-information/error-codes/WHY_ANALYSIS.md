# Why the two transforms coincide

The key question is what one coordinate contributes when a character is
summed over symbols of a given weight. All the enumerators here follow from
the two possible answers. The step from a good classical dual pair to a
quantum code adds a separate requirement about where information can reside.

## 1. Orthogonality selects the annihilator

Let $V$ be a finite abelian group with a nondegenerate pairing into characters,
written $\chi_u(v)$. For a subgroup $D$ the character sum is

$$
\sum_{v\in D}\chi_u(v)=|D|\mathbf 1_{D^\perp}(u).
$$

If the restriction is trivial, every summand is one. Otherwise translate the sum
by a member of $D$ with character value different from one. Translation permutes
the terms and multiplies their sum by this value, forcing the sum to vanish.
This is the entire cancellation argument. Nondegeneracy identifies the ambient
group with its character group, the finite form of Pontryagin duality.

For a prime field take $V=\mathbb F_q^n$ and
$\chi_u(v)=\exp(2\pi i\, u\cdot v/q)$. For Paulis modulo phase take
$V=(\mathbb F_2^2)^n$, reorder coordinates as $(x\mid z)$ and use

$$
\chi_u(v)=(-1)^{x_u\cdot z_v+z_u\cdot x_v}.
$$

In the first model the annihilator is the ordinary dual. In the second it is
the space of all Paulis commuting with the subgroup. Swapping the binary halves
is invertible, so the second pairing too is nondegenerate. No roots of unity
need to be approximated in either computation.

## 2. From characters to counts

Let $Q$ denote the number of symbols per site, $q$ or 4 respectively. Give the
identity symbol weight zero and every other symbol weight one. Against a zero
symbol the coordinate sum is $x+(Q-1)y$. Against any nonzero symbol the sum
over the entire alphabet vanishes, so the sum over nonidentity symbols is
$-1$ and the coordinate factor is $x-y$. Independence across sites gives

$$
W_{D^\perp}(x,y)
=\frac{1}{|D|}\sum_{v\in D}
(x+(Q-1)y)^{n-\mathrm{wt}(v)}(x-y)^{\mathrm{wt}(v)}.
$$

Grouping by weight is the radial form of this Fourier transform in the Hamming
association scheme. With $A_j$ the number of weight-$j$ elements of $D$, define

$$
K_i(j)=\sum_h(-1)^h(Q-1)^{i-h}
\binom jh\binom{n-j}{i-h}.
$$

Out-of-range binomial coefficients vanish. Then $|D|B_i=\sum_j K_i(j)A_j$.
The unnormalized matrix squares to $Q^n I$, also seen by substituting
$(x+(Q-1)y,x-y)$ twice. Both verifiers count the two spaces independently
before accepting these identities.

For a classical example the binary Hamming code has
$W_C=x^7+7x^4y^3+7x^3y^4+y^7$. Its dual has $W_{C^\perp}=x^7+7x^3y^4$.
The ranks of $G,H$ sum to $n$ and $GH^\top=0$, so the computed check space
fills the annihilator. At half dimension self-orthogonality proves self-duality.

## 3. Why these are the Shor–Laflamme enumerators

Take independent commuting Hermitian Pauli generators with chosen signs. Binary
independence precludes a product of a nonempty subset equal to a scalar, hence
excludes $-I$. With $r=n-k$ the projector $P=2^{-r}\sum_{g\in\mathcal S}g$
has rank $M=2^k$ by Pauli trace orthogonality. All support and commutation
tests may now forget phases. For one Hermitian representative per Pauli class,

$$
A_j=M^{-2}\sum_{\mathrm{wt}(E)=j}|\operatorname{Tr}(PE)|^2,\qquad
B_j=M^{-1}\sum_{\mathrm{wt}(E)=j}\operatorname{Tr}(PEPE^\dagger).
$$

The first trace has magnitude $M$ exactly for stabilizer classes and is zero
otherwise. A commuting Pauli preserves the code space. An anticommuting one
sends it to an orthogonal eigenspace. Thus $B$ counts the symplectic
annihilator, including $\mathcal S$, with order $2^{n+k}$. Section 2 gives

$$
B(z)=2^{-(n-k)}(1+3z)^n A\left(\frac{1-z}{1+3z}\right).
$$

Here $A(z)=\sum_j A_j z^j$ and likewise for $B$. The number 3 counts the
nonidentity letters X, Y and Z. The argument uses only the additive group
of four symbols and its pairing. It needs no assumption of field-linearity
over a four-element field.

A commuting Pauli outside the stabilizer acts on the code with zero trace and
is a nontrivial logical operation. Hence distance is the first $j$ with
$B_j>A_j$. For the five-qubit code $A=1+15z^4$ and
$B=1+30z^3+15z^4+18z^5$. For Shor, $A_2=B_2=9$. Within each triple, the two
adjacent ZZ checks and their product account for all three pairs. Errors
differing by such a pair agree on the code up to phase. This explains why a
test that rejects every low-weight zero syndrome would reject Shor incorrectly.

The two implementations also prove the lower distance bound without relying
on these enumerator identities. On each support $T$ of size $d-1$ the Python
test computes the nullity of $SJ$ restricted to its $2|T|$ columns. The
stabilizers supported in $T$ have dimension $r-\operatorname{rank}(S_{T^c})$
where both halves are restricted to the complement. Commutation implies
containment, so equal dimensions give equality. A zero nullity suffices at
once. Every smaller support extends to such a $T$.

The C test enumerates all low-weight Pauli labels for the five-qubit code.
For CSS rows, the X and Z parts of an error have disjoint syndrome coordinates.
A zero total syndrome forces both parts to commute separately. Each has weight
at most the original weight, so checking all pure components suffices. These
arguments cover 82,534,488 nonidentity Paulis of weight below 7 on 23 sites.
Both implementations also verify an actual weight-$d$ logical operator.

## 4. Why an LP polynomial bounds every code

For any code of size $M$ let $p_j$ be the number of ordered pairs at distance
$j$ divided by $M$. Then $p_0=1$, $\sum_j p_j=M$ and $p_j=0$ for $0<j<d$.
The Fourier explanation for nonnegative moments is

$$
\sum_j p_j K_i(j)
=\frac1M \sum_{\mathrm{wt}(u)=i}
\left|\sum_{c\in C}\chi_u(c)\right|^2\ \ge 0 .
$$

The identity follows by expanding the square and applying the coordinate sums
to each difference. It uses no linearity. For
$\alpha(j)=\sum_i a_i K_i(j)$ with $a_0=1$, $a_i\ge0$ and
$\alpha(j)\le0$ for $d\le j\le n$,

$$
M \le \sum_j p_j\alpha(j) \le \alpha(0).
$$

The first inequality keeps the constant moment. The second drops nonpositive
terms. A feasible primal distribution and dual polynomial with matching
objectives prove the exact relaxation optimum. Only a separate construction
can establish attainability by a code. For binary length 7 and distance 3,
$3a=(3,3,1,0,0,0,0,3)$ gives
$3\alpha=(48,24,16,0,0,-8,0,0)$ and the construction has size 16.

### When equality hides a linear obstruction

For linear codes the Griesmer length is
$g_q(k,d)=\sum_{i=0}^{k-1}\lceil d/q^i\rceil$. To see the recursive step,
remove the support of a word of minimum weight $w$. For any vector outside its
span, add all scalar multiples of the word. Within the support, the average
weight is $w(q-1)/q$. Some representative therefore has at least
$\lceil w/q\rceil$ nonzero positions outside. The projection kernel is exactly
the given line, so dimension drops by one. Iteration gives Griesmer.

For binary length 15, $g_2(8,5)=15$ and $g_2(8,6)=16$. A hypothetical linear
code with dimension 8 and distance at least 5 must have minimum weight 5.
The ordinary LP reaches 256 on both sides. One feasible primal is

$$
(1,0,0,0,0,42,70,15,15,70,42,0,0,0,0,1).
$$

The missing constraint is closure under adding the minimum word. Projecting
away its five positions forces a linear code of length 10, dimension 7 and
distance at least 3. On these parameters the dual
$3a=(3,3,1,1,0,0,0,0,1,1,3)$ gives
$3\alpha=(256,64,64,0,0,0,0,0,0,-64,-64)$.
Thus $128\le256/3$, a contradiction. Independently the Hamming ball would
require $128\cdot11\le1024$. This proof eliminates only the linear candidate.

### Other elementary bounds

Deleting $d-1$ coordinates leaves words distinguishable, giving Singleton
$M\le q^{n-d+1}$. Disjoint radius-$t$ balls, $t=\lfloor(d-1)/2\rfloor$,
give Hamming $M\sum_{i=0}^t\binom ni(q-1)^i\le q^n$. Counting ordered pairs
at each coordinate gives at most $(1-1/q)M^2$ disagreements by the sum of
squared symbol frequencies. Thus $dM(M-1)\le n(1-1/q)M^2$, the Plotkin
bound in the regime $qd>(q-1)n$.

## 5. Why quantum Singleton costs two coordinates per distance step

A distance-$d$ quantum code corrects erasure of any $d-1$ known sites.
Indeed, products of errors confined to those sites are linear combinations
of Paulis on that same support. Their compressions to the code are scalar
by error detection. This is the erasure correction condition.

Entangle the logical system maximally with a reference $R$ and encode it.
Correctability of an erased region means its reduced state contains no
information about $R$. Two disjoint regions $A,B$ of size $d-1$ therefore
each decouple from $R$. Write $C$ for the remaining sites. With entropy in
bits, purity and subadditivity give

$$
k+H(A)=H(RA)=H(BC)\le H(B)+H(C),
$$

$$
k+H(B)=H(RB)=H(AC)\le H(A)+H(C).
$$

Adding cancels the two erased-region entropies. Thus
$k\le H(C)\le n-2(d-1)$. If $2(d-1)\ge n$, divide all sites into two regions
of size at most $d-1$. Either region alone would recover the unknown state.
For positive $k$ this would clone arbitrary states, impossible because a
unitary preserving a nontrivial inner product cannot square it. The entropy
argument quantifies exactly how large the shared remainder must be. It also
rules out $[[4,1,3]]$ independently of any stabilizer representation.

For nondegenerate codes distinct weight-at-most-$t$ errors give orthogonal
syndrome spaces. Their pairwise products have weight below $d$ and no
nonidentity product can stabilize the code. Counting dimensions gives
$\sum_{i=0}^t\binom ni3^i\le2^{n-k}$. For $[[5,1,3]]$ this reads
$1+15=16$, while $5-1=2(3-1)$. The disjoint-space argument cannot be
applied to the coincident Shor error spaces.

## Scope

N0 covers the standard constructions, Fourier identities, bounds and residual
argument. N1 describes the local engineering work of joining explicit
primal and dual certificates, two independent arithmetic paths and repeatable
fault tests. No priority claim follows. The deductions stop at character
orthogonality, linear algebra, preservation of inner products and finite-system
entropy inequalities. The executable claims are exact for the finite catalog.
