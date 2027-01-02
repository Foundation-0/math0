# Certified Proof and Independent Audit: W37 QLDPB [[72,8,8,8]], B83 Sextic, CFI Compiler, and Erdos 1183 Rank Colorings

**`CERTIFIED`**

The mixed $W_{37}$ code is exactly $[[72,8,8,8]]$. It improves on IBM's $[[72,12,6,6]]$ in distance and $kd^2/n$ at the same individual check weights and girths. Explicit permutations identify the two free-action examples with one and two copies of the IBM code. The arithmetic tests recover the sextic field of discriminant 9059636 and prove analytic order at least six for the three specified 97a twists. The counterexample $(p,D)=(73,-31)$ rules out a constituent-by-constituent nonvanishing theorem.

The repaired CFI compiler decides extension of pins when the base fibers are named. At order 17 the unpruned completion check gives $t_2(2,17)=10$. The rank-coloring search gives $F_7(38)=0$ and $(\mathrm{prk}(38),\mathrm{prk}(39))=(47,48)$.

| Pillar | Verdict | Certified result | Repair or refutation |
|---|---|---|---|
| 1. CSS codes and Brandt construction | `CERTIFIED` | Both distances 8 at length 72, both free-action examples, the fixed-shift control, the 97 twists and the 109 decomposition | The two free codes are IBM and its two-copy direct sum up to permutation. The mixed code trades four logical qubits for distance. The 97 bounds are analytic and only two hits are negatives of primes. |
| 2. Hecke fields and central values | `CERTIFIED` | Exact integral modulus, unconditional simultaneous obstruction, one-orbit nonvanishing, the 17 and 41 tests, the 83 sextic with maximal-order index 8 | A single orbit can vanish at 73 even with positive twist sign and prime discriminant. The 41 sample of 63 primes omits `-3`. Level 83 is outside Ogg's list. |
| 3. CFI pinning and compiler | `CERTIFIED` | Both compact counterexamples, both repairs on those examples, pinning boundaries, and a general colored extension theorem | Bare uncolored equality with the treewidth deletion number is false. The compiler uses named base fibers. Even pins must be extendible. The octahedral tie is possible without open-neighborhood twins. |
| 4. Arcs and rank colorings | `CERTIFIED` | Exact minimum 10 at 17, all ten larger witnesses, five MDS and spectral tests, rank minima 47 and 48, and the periodic theorem | The order-17 deletion range is 8 to 14. There are eight cyclic examples. Both quartic annihilators need centering. The Erdos calculation concerns rank colorings. |

## Scope and independence

The audit takes the three discovery maps as claims. The only problem data taken from the target programs are mathematical specifications such as shifts, point coordinates, base constructions, terminals, test words and polynomial targets. No target program was executed or imported. No stored result file is an oracle. The new [standalone verifier](verify_w37_ibm72_2adic_b83_s6_sp_compiler_pg2q_erdos_certified.py) computes the Brandt action geometrically and computes the modular symbols independently from paths. It constructs graph families by operations, compiles fresh circuits and uses a separate edge-assignment test. It checks every final order-17 candidate without coverage pruning. Its rank search uses both end restrictions and exact weighted posets on subintervals.

The proof uses standard theorems identified below. The executable verifies the finite certificates with exact arithmetic. The label checks use external references only in this report. No proof assistant was used. The verdict covers the four requested pillars. It carries no claim of discovery priority, decoder performance, a general uncolored pinning theorem, or a solution for unrestricted colorings. Ancillary explorations in the maps, such as the 350,000 cutoff census and dimensions 40 and 41, are outside this verdict.

## Pillars 1 and 2. Independent geometric Brandt construction

### Conventions and construction

Let $p\ge5$ be prime. Write $u_i$ for the full unit order at class $i$, $w_i=u_i/2$, and $D_w=\mathrm{diag}(w_i)$. Work on functions, with $B_p(\ell)_{ij}$ counting cyclic subgroups of order $\ell$ on $E_i$ whose quotient has invariant $j(E_j)$. The transpose acts on divisors. Call $B_p(p)$ the permutation $W_p$ in the code construction. It is Frobenius on supersingular invariants. On the cuspidal module its sign is $a_p$, the **negative** of the classical Fricke sign. Neither matrix should be confused with $D_w$ or the Eisenstein vector.

The mathematical inputs are Deuring's correspondence between supersingular curves and ideal classes of a maximal order of the rational quaternion algebra ramified at $p,\infty$, and the Brandt realization of weight-two Hecke operators. See [Voight, Quaternion Algebras, Chapter 42](https://link.springer.com/chapter/10.1007/978-3-030-56694-4_42), [the description including the bad prime in Modular curves and Néron models of generalized Jacobians](https://www.cambridge.org/core/journals/compositio-mathematica/article/modular-curves-and-neron-models-of-generalized-jacobians/60031C6B9CE3CA2E79A834EB241978CF), and [Mestre's graph method](https://wstein.org/rank4/mestre-en.pdf). In particular there is one constant eigenline with eigenvalue $\ell+1$ for $\ell\ne p$. The remaining $h-1$ dimensions realize the cusp space. The bad-prime isogeny is the relative Frobenius since a supersingular elliptic curve has a unique subgroup scheme of order $p$. This gives a construction of the actual Brandt module without selecting quaternion ideal representatives from any prior computation.

**Step 1.** Set $d=(p-1)/2$. The Hasse test on the Legendre curve $y^2=x(x-1)(x-\lambda)$ takes the coefficient of $x^{p-1}$ in the $d$th power of the cubic. Up to $(-1)^d$ this gives
$$
 H(\lambda)=\sum_{i=0}^d\binom di^2\lambda^i.
$$
Indeed the Cartier operator on $dx/y=y^{-p}(x(x-1)(x-\lambda))^d dx$ selects just that coefficient, and its vanishing characterizes supersingularity. Every elliptic curve over the algebraic closure has Legendre form by ordering the three roots. The verifier uses the first quadratic nonresidue $r$ and enumerates pairs in $\mathbf F_p[\sqrt r]$. It finds $d$ distinct roots of $H$ in every case, exhausting the degree. Neither 0 nor 1 is a root. Deduplicate
$$
 j=256(1-\lambda+\lambda^2)^3/(\lambda(1-\lambda))^2 .
$$
Conjugation $(a,b)\mapsto(a,-b)$ computes $W_p$. Full unit orders are 6 at 0, 4 at 1728, and 2 elsewhere. The code checks $\sum_i1/u_i=(p-1)/24$.

**Step 2.** For $\ell=2,3,5,7$ as applicable, put
$$
 t=(\eta(z)/\eta(\ell z))^{24/(\ell-1)},\qquad C=\ell^{12/(\ell-1)} .
$$
The eta quotient criterion gives a modular function with trivial character (both cusp congruences are multiples of 24 and the character exponent is even). It has no interior zero or pole, a simple pole at infinity and a simple zero at the other cusp. The eta transformation gives $t\mapsto C/t$ under Fricke. Thus $t$ is a coordinate and the two endpoints have invariants $J(t),J(C/t)$, with $J(t)=P(t)/t^\ell$, $P$ monic of degree $\ell+1$ by the cusp widths. See [Maier, On Rationally Parametrized Modular Equations](https://arxiv.org/abs/math/0611041) for the genus-zero parametrizations. These identities reduce at our primes of good reduction. More explicitly, the eta product is a modular unit away from the two cusps over $\mathbf Z_{(p)}$ up to vertical divisor. The smooth connected special fiber is irreducible and the leading coefficient at infinity is 1, so the vertical order is zero. The two cusps stay distinct, with unit leading coefficients also at zero by Fricke. The simple pole therefore still gives a coordinate.

The code derives $P=\sum c_i t^i$ from scratch. Write $T=qt$, $D=\Delta/q$ in the formal parameter $q$ and use $j=E_4^3/\Delta$. Equating the first $\ell+2$ coefficients of
$$
 D\sum_i c_i q^{\ell+1-i}T^i=E_4^3T^\ell
$$
determines the $c_i$ by a unit triangular system. Here $T=\prod_{\ell\nmid k}(1-q^k)^{24/(\ell-1)}$, $D=\prod_{k\ge1}(1-q^k)^{24}$ and $E_4=1+240\sum_{k\ge1}\sigma_3(k)q^k$. These series are used only to the necessary degree.

**Step 3.** Scan nonzero $t\in\mathbf F_{p^2}$. For a supersingular source $s=J(t)$, add the multiplicity of $t$ in $P(X)-sX^\ell$ to the entry for target $J(C/t)$. Repeated synthetic division computes this multiplicity. It is essential at exceptional $j$. On the moduli stack the forgetful map is étale since $\ell\ne p$. On coarse curves the local degree is the stabilizer index $|\operatorname{Aut}(E)|/|\operatorname{Aut}(E,H)|$, the number of subgroups represented by the point, by the tame local quotient in characteristic above three. Each source row sums to $\ell+1$, the full degree, which also proves that the finite-field enumeration missed no geometric roots. Duality gives $u_j B_{ij}=u_i B_{ji}$. Every such equality, pairwise commutation, and Frobenius symmetry is tested. The rational matrices are self-adjoint on functions for weights $1/u_i$.

For each operator $B$ take traces of $(I\pm W_p)B^j/2$ from $j=0$ onward, subtracting $(\ell+1)^j$ from the positive part. Newton identities yield each signed cusp polynomial. Polynomials printed by the verifier have coefficients in **ascending** order. All $j$ pairs and permutations are in stdout.

| Level | $h$ | $\sum 1/u_i$ | Fixed classes | Swapped pairs | Cusp dimensions for Frobenius $+,-$ |
|---:|---:|---:|---:|---:|---:|
| 37 | 3 | $1/4$ | 1 | 1 | 1, 1 |
| 41 | 4 | $5/3$ | 4 | 0 | 3, 0 |
| 83 | 8 | $41/12$ | 6 | 1 | 6, 1 |
| 97 | 8 | $4$ | 2 | 3 | 4, 3 |
| 109 | 9 | $9/2$ | 3 | 3 | 5, 3 |

At 37, 97 and 109 all $u_i=2$. In particular, $D_w=I_9$ at 109, where $W_{109}$ swaps three pairs. At 83 there are six 2s, one 4 and one 6. Its full Frobenius polynomial is $(x-1)^7(x+1)$. Thus 83 fails the defining all-rational supersingular criterion for an Ogg prime. Every prime from 5 through 31 has identity Frobenius by the same exhaustive test, including 5, 7, 13, 17 and 29 omitted in the shorter list in the map. Characteristics 2 and 3 each have the single supersingular invariant 0, also immediate from the Hasse invariant ($a_1=0$ in characteristic 2, vanishing quadratic coefficient of a monic cubic model in characteristic 3). Hence 37 is minimal.

## Pillar 1. CSS codes and the orbit calculation

### Data and conventions

For $p=37$ the three invariants, in fixed-first order, are $8,3+10\sqrt2,3+27\sqrt2$. The computed operators in that order are
$$
 B_{37}(2)=\begin{pmatrix}1&1&1\\1&0&2\\1&2&0\end{pmatrix},
 \qquad W_{37}=(1\ 2)
$$
with fibers indexed $0,1,2$. These are outputs of the geometric computation. For $G=\mathbf Z/3\times\mathbf Z/4$ let $T_g$ have a one at column $x+g$ of row $x$. Put one shift on each occurrence of each entry of $B_{37}(2)$, the same in reverse. Use $(1,1)$ at $00$, $(0,2)$ at $01,02$ and $(0,0),(0,3)$ on the double edge $12$. This defines $A_1$. Set
$$
 A_2=I\otimes T_{(1,2)}+W_{37}\otimes(T_{(2,1)}+T_{(0,2)}),\qquad
 H_X=[A_1\ A_2],\quad H_Z=[A_2^t\ A_1^t].
$$
The symmetric assignment on the swapped orbit gives $[A_1,W_{37}\otimes I]=0$. All translations commute, so $H_XH_Z^t=A_1A_2+A_2A_1=0$ in characteristic two. The replay also takes every binary row pairing. Changing the $02$ shift to $(1,2)$ breaks the symmetry test.

For the most direct control, replace $W_{37}$ by identity and leave every shift fixed. The map's separate central control also changes the $00,01,02$ shifts to $(2,1),(1,2),(1,1)$ and the three shifts in $A_2$ to $(0,0),(1,3),(2,3)$. Both controls have the same parameters.

For the other comparisons each tuple of digits below represents a translation, one digit per factor. Each operator is the binary sum of its three translations. The first row uses the [Bravyi et al. bivariate bicycle specification, Table 3 in the preprint](https://arxiv.org/pdf/2308.07915#page=8).

| Factors | $A_1$ | $A_2$ |
|---|---|---|
| $6,6$ | 30, 01, 02 | 03, 10, 20 |
| $2,2,3,3$ | 0000, 1021, 0112 | 1021, 0122, 1120 |
| $2,2,3,6$ | 0022, 1021, 0120 | 1005, 0124, 1113 |

The first two bits in each of the last two $A_2$ rows run through all three nonidentity elements of the Klein group. Their action on the first two coordinates is free, and the coefficient of the identity in that group is zero. These are regular permutation models. There is no inference here that the two independent involutions arise from a prime-level Atkin-Lehner group, which only has one generator.

### Exact rank, girth and distance

Inversion $P$ in the translation group conjugates both $A_i$ to $A_i^t$. The permutation that swaps halves and applies $P$ interchanges the two row systems up to row permutation. It therefore interchanges both the kernels and the opposing stabilizers. With $m$ rows in each check system,
$$
 k=2m-\operatorname{rank}H_X-\operatorname{rank}H_Z
   =2\dim(\ker A_1\cap\ker A_2).
$$
The last equality uses the left nullspace of $H_Z$ and the row-system duality. The program verifies the permutation row by row and computes both sides by binary elimination.

In the mixed example $A_2$ is a direct sum on a singleton and a pair. On the pair it is the regular translation operator on $\mathbf Z/2\times G$ for shifts $(0,1,2),(1,2,1),(1,0,2)$. Solving the two homogeneous systems and enumerating the 3 and 15 nonzero kernel vectors respectively gives $(\text{length},\text{nullity},d)=(12,2,8)$ and $(24,4,12)$. The scalar replacement has two separate length-12 blocks on the pair. In particular their combined nullity is **also 4**. The total nullities of $A_1,A_2$ are 6 and 6 in both cases. The **intersection** grows from 2 to 4. This proves doubling for these shifts. Orbit size alone supplies no general dimension formula of that kind.

For each check matrix, all rows have weight six and all columns weight three. A four-cycle is exactly a pair of rows with at least two shared columns. After rejecting all such pairs, a triangle of overlapping rows with no common column gives three distinct shared columns and hence a six-cycle. This succeeds in both systems in every row of the following table.

| Construction | $n$ | Row ranks $X,Z$ | $k$ | $d_X,d_Z$ | $kd^2/n$ |
|---|---:|---|---:|---|---|
| Mixed $W_{37}$ | 72 | 32, 32 | 8 | 8, 8 | $64/9$ |
| Identity, same shifts | 72 | 34, 34 | 4 | 8, 8 | $32/9$ |
| Identity, refitted shifts | 72 | 34, 34 | 4 | 8, 8 | $32/9$ |
| IBM | 72 | 30, 30 | 12 | 6, 6 | 6 |
| Free Klein action | 72 | 30, 30 | 12 | 6, 6 | 6 |
| Free Klein action | 144 | 60, 60 | 24 | 6, 6 | 6 |

**Exhaustive distance proof.** For $X$ test $\ker H_Z$ modulo $\mathrm{row}(H_X)$. Summing the checks gives the all-ones row by odd column weight. Thus every kernel support has even size. For each $t=1,2,\ldots$, bucket every $t$-subset by the XOR of its columns. In a bucket store its first support $U$. Each later support $V$ is tested by reducing $U\mathbin{\triangle}V$ against a triangular stabilizer basis. If all reductions are zero then all pairs in that bucket differ by stabilizers, by linearity. Conversely, any logical of size $2t$ partitions into two disjoint $t$-sets of equal syndrome. This test is exhaustive without an assumption about translated supports. The dual permutation transfers the lower bound to $Z$.

For the mixed code the complete passes visit $72,2556,59640$ subsets and obtain $72,2556,59280$ distinct syndromes. All 360 repeated entries at size three reduce to stabilizers. This rules out every weight through seven. The size-four pass produces the following witnesses, verified individually in the opposite kernels and outside the corresponding row spaces. Number columns from zero by half, then fiber, then $4x+y$ for $(x,y)\in G$.
$$
 X=\{0,1,2,3,4,5,6,7\},\qquad
 Z=\{36,37,38,39,44,45,46,47\}.
$$
For the three distance-six rows the singleton and pair syndromes are injective, and size three produces a logical difference. The program prints explicit supports for all six constructions. At matched length 72, row weights and separate Tanner girths, the distance ratio to IBM is $4/3$ and the normalized product ratio is $32/27$, increases of $33\tfrac13\%$ and about $18.5\%$. The encoded dimension ratio is $2/3$. These calculations make no claim about circuit distance or a physical error rate.

### A stronger falsification test for the free-action examples

**Both examples admit exact IBM permutations.** The free length-72 example is a relabeling of the IBM length-72 code. The free length-144 example is a direct sum of two copies. Thus the parameters survive, but an inference of inequivalent codes or a new connected length-144 construction from these parameters would be false.

Write $X,Y$ for the IBM shift sets and $X',Y'$ for the proposed sets, in the table's digit convention. The verifier searches permutations of the three terms to recover an injection $\phi(i,j)=iu+jv$ from $(\mathbf Z/6)^2$ into the target group $G$ and offsets $\alpha,\beta$ such that
$$
 X'=\phi(X)+\alpha,\qquad Y'=\phi(Y)+\beta .
$$
Indeed the two consecutive powers in each IBM support determine a candidate difference vector once term order is chosen. Here are solutions. Leading zeros are coordinates.

| $n$ | $u$ | $v$ | $\alpha$ | $\beta$ | Representatives $g$ of $G/\operatorname{im}\phi$ |
|---|---|---|---|---|---|
| 72 | 0101 | 1121 | 0100 | 1022 | 0000 |
| 144 | 0122 | 1105 | 0122 | 1021 | 0000, 0001 |

In each case $6u=6v=0$, and the 36 images are distinct. For each representative $g$ send IBM qubits indexed by $t$ in the left and right halves to $g+\phi(t)+\alpha$ and $g+\phi(t)+\beta$ in the respective target halves. Send IBM $X$ rows to $g+\phi(t)$ and $Z$ rows to $g+\phi(t)+\alpha+\beta$. The two support identities give the required $X$ checks. For $Z$, subtracting $Y'$ or $X'$ from the new row index leaves exactly the offset for the appropriate qubit half. Cosets remain partitions after each fixed translation. This proves simultaneous equivalence, and the replay also compares every permuted binary row. This finding concerns the free Klein action only. The mixed $W_{37}$ construction has different dimension and distance from the IBM code.

## Pillars 1 and 2. Hecke fields, curves and determinant factors

### Orbit and group certificates

The following factorizations are obtained from the signed traces. The signs are those of $W_p$ on the cusp space.

| Orbit | Sign | Polynomial of $a_2$ | Field discriminant | Group of normal closure |
|---|---|---|---:|---|
| 83a | $-$ | $x+1$ | 1 | trivial |
| 83b | $+$ | $x^6-x^5-9x^4+7x^3+20x^2-12x-8$ | 9059636 | $S_6$ |
| 97a | $-$ | $x^3+4x^2+3x-1$ | 49 | $C_3$ |
| 97b | $+$ | $x^4-3x^3-x^2+6x-1$ | 2777 | $S_4$ |
| 109a | $+$ | $x-1$ | 1 | trivial |
| 109b | $-$ | $x^3+2x^2-x-1$ | 49 | $C_3$ |
| 109c | $+$ | $x^4+x^3-5x^2-4x+3$ | 7537 | $S_4$ |

The independent label check agrees with the LMFDB entries for [83.2.a.b](https://www.lmfdb.org/ModularForm/GL2/Q/holomorphic/83/2/a/b/), [97.2.a.a](https://www.lmfdb.org/ModularForm/GL2/Q/holomorphic/97/2/a/a/), [97.2.a.b](https://www.lmfdb.org/ModularForm/GL2/Q/holomorphic/97/2/a/b/) and [all level-109 orbits](https://www.lmfdb.org/ModularForm/GL2/Q/holomorphic/109/2/a/). Since each displayed characteristic polynomial at fixed level is squarefree after multiplying the rows, $T_2$ has simple spectrum. An irreducible factor therefore gives a full rational Hecke summand. Indeed its centralizer on that summand is the field generated by $T_2$. This proves that the $a_2$ field already contains the other Hecke eigenvalues.

For a monic polynomial $f$ skip primes $l$ dividing its discriminant. If $n_j$ counts irreducible factors of degree $j$ modulo $l$, the degree of $\gcd(f,X^{l^s}-X)$ is $\sum_{j\mid s}j n_j$. Successive modular powering and triangular subtraction recover the counts. By the Frobenius factorization theorem these degrees give a cycle partition in the Galois group. Here are the actual witnesses.

| Orbit | Degree pattern and rational prime |
|---|---|
| 83b | $(6)$ at 3, $(1,5)$ at 5, $(1,1,1,1,2)$ at 313 |
| 97b | $(4)$ at 3, $(1,3)$ at 2, $(1,1,2)$ at 23, $(2,2)$ at 29 |
| 109c | $(4)$ at 5, $(1,3)$ at 2, $(1,1,2)$ at 19, $(2,2)$ at 13 |
| 97a, 109b | $(3)$ at 2 |

The full cycle proves irreducibility. In degrees four and six the cycle fixing just one letter makes its stabilizer transitive on the rest, hence the transitive group is doubly transitive. Conjugating the transposition gives every transposition. This proves the stated symmetric groups and in particular nonsolvability for the sextic. For the cubics let $z=\zeta_7+\zeta_7^{-1}$, satisfying $z^3+z^2-2z-1=0$ by summing the seventh roots of unity. Substitution in the quotient ring gives the two $a_2$ values $z^2-3$ and $z^2+z-2$, respectively. They generate the same cyclic cubic field. Its power-basis discriminant 49 is maximal by the lattice test below. The two quartic discriminants are distinct primes by trial division, proving maximality and nonisomorphism.

**Scope of "first".** Among prime levels of weight two with trivial character, 83 is the first level with a degree-six Hecke orbit. Levels 2 and 3 have genus zero. At every prime from 5 through 79, each signed cusp dimension is below six except at 71. There the squarefree polynomial
$$
 (x^3+x^2-4x-3)(x^3-5x+3)
$$
precludes a single six-dimensional orbit, since the characteristic polynomial of an element of a degree-six field acting on itself is a power of one irreducible polynomial. Nonsolvability alone occurs earlier. At 59 the polynomial $x^5-9x^3+2x^2+16x-8$ has patterns $(5),(1,4),(1,1,1,2)$ at 3, 7 and 61. The same argument gives $S_5$. There is no claim about temporal priority or an all-Ogg tower ending in 83.

### Index proof

Let $\alpha$ be a root of the sextic. Newton sums give the trace matrix $(\mathrm{Tr}(\alpha^{i+j}))_{0\le i,j<6}$ with determinant $579816704$. By enlarging the power basis the verifier obtains the integral basis
$$
 1,\quad (\alpha+\alpha^5)/2,\quad
 (\alpha^2+\alpha^3+\alpha^4+3\alpha^5)/4,\quad
 \alpha^3,\quad\alpha^4,\quad\alpha^5 .
$$
The change of basis has absolute determinant $1/8$. The index of $\mathbf Z[\alpha]$ in this lattice is eight.

Here are the exhaustive tests justifying integrality and maximality. For each candidate $v$ take powers $v^j$ for $1\le j\le n$ by monic reduction in $\mathbf Q[X]/f$. Compute traces from the original power traces. If $s_j=\mathrm{Tr}(v^j)$, test integrality of every $s_j$ and every coefficient in $c_0=1$, $k c_k=-\sum_{i=1}^k s_i c_{k-i}$. These are precisely the coefficients of the characteristic polynomial of multiplication by $v$. An algebraic integer passes because every conjugate is integral and the coefficients are rational. Passing implies integrality by Cayley-Hamilton.

For a lattice $L$ inside the integers, any prime $l$ in its remaining index satisfies $l^2\mid\mathrm{disc}(L)$. A nonzero order-$l$ class would have a representative $(\sum a_i b_i)/l$ in a current basis $b_i$. Scale the class to have first nonzero residue 1 and subtract lattice elements to choose the other residues from 0 through $l-1$. The code exhausts these projective candidates and replaces the pivot basis vector upon success. This multiplies the covolume by $1/l$ and divides the discriminant by $l^2$. Intermediate lattices need only consist of integers. A prime ruled out cannot reappear since the index decreases by divisibility. In the sextic case three halvings succeed. At the final lattice all $2^6-1=63$ possible further half-classes fail. The odd factors 197 and 11497 are prime and occur to the first power. Thus
$$
 D_K=579816704/8^2=9059636=2^2\cdot197\cdot11497.
$$
In the two cubic cases the same procedure exhausts all $(7^3-1)/6=57$ candidates at 7 with no enlargement.

### Curve identification

For long Weierstrass models the replay uses $b_2=a_1^2+4a_2$, $b_4=2a_4+a_1a_3$, $b_6=a_3^2+4a_6$, $4b_8=b_2b_6-b_4^2$, and
$$
 \Delta=9b_2b_4b_6-b_2^2b_8-8b_4^3-27b_6^2.
$$
In each case $b_2^2-24b_4$ is a unit at the only bad prime, so reduction is multiplicative, the model minimal and the conductor precisely $p$. The entries below count the projective point at infinity and every affine solution, including on the singular reduction for $a_p$. The code compares them on a single vector obtained from cofactors of $B_p(2)-a_2I$, testing also the Frobenius sign.

| Cremona and LMFDB | $[a_1,a_2,a_3,a_4,a_6]$ | $\Delta$ | $(a_2(f),a_3(f),a_5(f),a_7(f),a_p(f))$ |
|---|---|---:|---|
| [17a1 = 17.a3](https://www.lmfdb.org/EllipticCurve/Q/data/17.a3) | $[1,-1,1,-1,-14]$ | $-17^4$ | $(-1,0,-2,4,1)$ |
| [83a1 = 83.a1](https://www.lmfdb.org/EllipticCurve/Q/83/a/1) | $[1,1,1,1,0]$ | $-83$ | $(-1,-1,-2,-3,-1)$ |
| [109a1 = 109.a1](https://www.lmfdb.org/EllipticCurve/Q/109/a/) | $[1,-1,0,-8,-7]$ | $-109$ | $(1,0,3,2,1)$ |

The supplied 109 curve is exactly the unique listed member of class 109.a. For the mathematical identification, modularity of elliptic curves over $\mathbf Q$ gives a rational newform at the computed conductor, and the simple rational $T_2$ line is unique at each of the three levels. The four good-prime counts are additional checks. Four arbitrary Fourier coefficients would not by themselves constitute a Sturm-bound proof.

### Exact spectral bounds and the Ihara-Bass factors

For $p=83$ use the sextic block at $\ell=2,3$. Its $T_3$ polynomial is $x^6-x^5-10x^4+5x^3+30x^2-4x-25$. For 109 use the full cusp block at $\ell=2,3,5,7$. For each monic characteristic polynomial $f$ of degree $d$, form the rational Sturm sequence $f,f'$ followed by successive negative remainders. To sign a member at $\pm\sqrt{4\ell}$, reduce to $a+b\sqrt{4\ell}$ and compare $a^2$ and $4\ell b^2$ if the terms have opposite signs. Neither endpoint is a root. Omitting zero entries, the left and right variation counts are $(6,0)$ in both sextic cases and $(8,0)$ in all four degree-eight cases. This counts distinct roots directly and includes the interior root zero at $p=109,\ell=3$.

For a separate two-variable test at 109 take $A=B_{109}(2)$ and $B=B_{109}(\ell)$ for $\ell=3,5$. Use the twelve monomials $m_i=X^aY^b$, $0\le a\le3,0\le b\le2$. Set $U=8-X^2$, $V=4\ell-Y^2$. The inertia triples (positive, negative, null) of
$$
 H_g=(\mathrm{tr}((g m_i m_j)(A,B)))_{ij}
$$
are $(9,0,3),(8,1,3),(8,1,3),(9,0,3)$ for $g=1,U,V,UV$ in both tests. The algorithm clears each symmetric pivot by a Schur complement times a positive scalar, removing common content. A sum of basis vectors gives a pivot if the diagonal vanishes but an off-diagonal entry remains. Commuting self-adjoint matrices are simultaneously diagonalizable. The evaluation matrix on the nine joint eigenpoints has rank nine by $H_1$. Thus each form has the inertia of its nine diagonal evaluations with three additional zeros. Inverting the four sign sums gives $(8,0,0,1)$ in order $(++,-+,+-,--)$. The sole double failure is the constant line.

Finally put
$$
 R(u)=u^d f(u^{-1}+\ell u)=\prod_{i=1}^d(1-\lambda_i u+\ell u^2).
$$
Its coefficients satisfy $R_{d+i}=\ell^i R_{d-i}$, equivalently $R(u)=\ell^d u^{2d}R(1/(\ell u))$. The program checks this reciprocity and independently evaluates $\det((1+\ell u^2)I-uB_p(\ell))$ by integer elimination at $2h+1$ distinct values, enough for a polynomial identity. Restore the constant factor and, at 83, the linear orbit's quadratic factor for this check. For example the low-first coefficient lists at $\ell=2$ are

* $83b$ gives $(1,-1,3,-3,8,-10,16,-20,32,-24,48,-32,64)$.
* $109$ cuspidal gives $(1,2,9,16,43,64,134,172,307,344,536,512,688,512,576,256,256)$.

Each quadratic has negative discriminant and root product $1/\ell$, proving the circle $|u|=1/\sqrt\ell$ for all roots. The RH assertion here is for these specified degree-12 and degree-16 determinant factors. The full Ihara zeta expression has additional factors. At 83 the automorphism weights also require care with an interpretation as an ordinary unweighted graph.

## Pillars 1 and 2. Central values and the class-number obstruction

### Exact form of the obstruction

Let $p\ge5$ be prime, $D<0$ fundamental, $\chi_D(p)=-1$, and $h=h(D)$ the ordinary class number. Index the supersingular classes by $i$, with maximal endomorphism orders $R_i$. Put $w_i=|R_i^\times|/2$, $u=|\mathcal O_D^\times|/2$ and let $h_i$ count optimal embeddings into $R_i$ modulo conjugation by $R_i^\times$. In the convention for **divisors** on these classes set
$$
 W=\sum_i w_i^{-1}[i],\qquad M=\sum_i w_i^{-1}=(p-1)/12,\qquad
 e_D=\sum_i\frac{h_i}{2u}[i].
$$
Here $W$ denotes a vector. It is distinct from both Frobenius and the diagonal unit metric. Switching between divisors and functions requires the corresponding weight change. For the normalizations, mass, Eichler counts and Gross-Zhang criterion see [Parent, §4, especially Theorem 4.1 and the proof of Theorem 4.3](https://doi.org/10.1112/S0010437X04001022).

**Theorem.** The line condition $e_D\in\mathbf Q W$ implies $m_p\mid h$, where
$$
 m_p=\frac{p-1}{\gcd(p-1,12)}.
$$
This requires no hypothesis on the Hecke decomposition.

**Proof.** Eichler's formula gives $\sum h_i=(1-\chi_D(p))h=2h$. The evenness needed here is *coordinatewise*. Reduce an embedding locally at $p$ modulo the radical of the maximal order in the ramified division algebra. The induced map $\mathbf F_{p^2}\to\mathbf F_{p^2}$ is an isomorphism. Unit conjugation acts trivially on the residue field, whereas precomposition by quadratic conjugation interchanges its two orientations. Thus the latter involution has no fixed embedding class. The integers $n_i=h_i/2$ sum to $h$. Comparing degrees shows
$$
 e_D\in\mathbf QW
 \ \Longleftrightarrow\ 
 n_i=\frac{h}{Mw_i}\quad\text{for every }i.
$$
In particular $h/M=w_i n_i$ is integral. Reducing $M=m_p/b$ to lowest terms proves the assertion.

For $D<-4$ one has $u=1$, i.e. exactly two units. The modulus is exact for **integral feasibility** of this prescribed vector. The only exceptional weights are 2 at supersingular $1728$ for $p\equiv3\bmod4$, and 3 at supersingular $0$ for $p\equiv2\bmod3$. Their least common multiple, including weight 1, is $b=12/\gcd(p-1,12)$ by the two congruences. Thus $m_p\mid h$ also suffices for each proposed $hb/(m_pw_i)$ to be integral. Equality with the actual embedding counts is stronger. At $-3,-4$ the values of $u$ are 3 and 2. Multiplication by $u$ recovers the integral vector above, so the implication survives both exceptions. Their $h=1$ would require $m_p=1$, leaving $p=5,7,13$, and among these only $5$ for $-3$ and $7$ for $-4$ are inert. Both are single-class cases. For a split $p$, $e_D=0$ automatically and no such inference follows. For ramification at $p$ the counting argument alone still gives $m_p\mid h$ under the line condition, using $h_i$ directly with total $h$. The coprime twist analysis below excludes ramification.

**What one vanishing implies.** The orthogonal complement of $W$ for the pairing with diagonal $w_i$ is the degree-zero subspace. In prime level it is the sum of the cuspidal eigenlines, with no oldspace from level one. The vanishing equivalence of [Gross and Zhang as stated by Parent, Theorem 4.1, second sentence](https://doi.org/10.1112/S0010437X04001022) applies to the full prime-to-$p$ fundamental range here, including composite conductors. It gives the exact test
$$
 e_D\in\mathbf QW
 \ \Longleftrightarrow\
 L(f,1)L(f\otimes\chi_D,1)=0\quad\text{for every eigenform } f
 \ \Longleftrightarrow\
 L(f\otimes\chi_D,1)=0\quad\text{for all }f\text{ with }L(f,1)\ne0 .
$$
One representative per Galois orbit suffices since vanishing of the rational vector's projection propagates to all conjugate eigenlines. A single twist zero therefore suffices if all other orbits already have zero product, in particular if the cuspidal space is one orbit. The equivalence gives the precise condition for the line argument. Divisibility by itself gives neither the line condition nor a twist zero.

**Unconditional parity consequence.** Since $v_2(m_p)=\max(0,v_2(p-1)-2)$, the modulus is even exactly at $p\equiv1\bmod8$. For $D=-q$, $q\equiv3\bmod4$ prime, Gauss genus theory gives odd $h$ (one prime discriminant). Equivalently, pair reduced forms with their inverses. An ambiguous reduced form has $b=0$, $|b|=a$ or $a=c$ in $(a,b,c)$. Odd discriminant excludes the first. Then $q=a(4c-a)$ or $q=(2a-b)(2a+b)$ forces $a=1$ by reducedness and primality, leaving only the principal form. Hence for every such inert prime discriminant at a level $p\equiv1\bmod8$, **some orbit has both central values nonzero**. At a level with one cuspidal Galois orbit every conjugate has nonzero twisted value. If the untwisted nonvanishing part is a single orbit inside a larger space, the conclusion holds for every conjugate in that orbit. The counterexample at 73 below rules out an extension to every orbit without further conditions.

### Independent computation of Manin symbols

The two signs in the computation have different meanings. The superscripts on the modular symbol spaces refer to reflection. Reflection is $z\mapsto-\bar z$, sending paths to the reflected paths in their original direction. Fricke is $F_p:z\mapsto-1/(pz)$. Write $\epsilon=-\lambda(F_p)$ for the root number in weight two, equal on newforms to the Brandt Frobenius eigenvalue. The verifier computes both geometric actions independently of the Brandt calculation.

Use the symbol $g\{0,\infty\}$ for $g\in\mathrm{SL}_2(\mathbf Z)$ with lower row $(c,d)$ modulo $p$ up to a nonzero scalar. The relations for $x(c,d)$ are
$$
 x(c,d)+x(d,-c)=0,\qquad
 x(c,d)+x(d,-c-d)+x(-c-d,c)=0.
$$
They come from reversing an edge and summing around a Farey triangle. Manin's presentation gives the full relative symbol space. Add $x(-c,d)=s x(c,d)$ for reflection $s=\pm1$. Over $\mathbf Q$ this quotient identifies with the corresponding eigenspace. For the presentation and perfect Hecke-compatible integration pairing on each cuspidal sign see [Stein, Modular Forms, Chapters 3 and 8, especially Theorem 8.23](https://wstein.org/books/modform/stein-modform.pdf). The two cusps are fixed under reflection. Thus the minus quotient is cuspidal, the plus quotient has one extra boundary dimension, and each cuspidal sign has dimension $g$.

The code indexes $(t,1)$ by $t=0,\ldots,p-1$ and $(1,0)$ by $p$. It eliminates the highest remaining index of each relation and expands in the increasing free indices. The chosen lifts give paths $0\to1/t$ and $\infty\to0$ respectively. A path $a\to b$ reduces by subtracting the two paths from infinity. For the latter, consecutive continued-fraction convergents have determinant alternating between $-1$ and $+1$ when the current column precedes the previous column. Multiply the previous column by this sign to obtain determinant one. This gives the lower rows directly from the denominators.

Push the endpoints by $2z,z/2,(z+1)/2$ and sum to implement $T=T_2$ via the prime-to-level double coset. Push them separately by $F_p$. The verifier tests identity descent, then descent of both operators on **every** generator, $F_p^2=1$, and $TF_p=F_pT$. Newton identities applied to $\operatorname{tr}((1-\epsilon F_p)T^j)/2$, starting at $j=0$, give the following polynomials for reflection minus. For reflection plus the $\epsilon=+1$ column acquires $x-3$ from the boundary, since $T$ acts there by 3 and $F_p$ interchanges the cusps. Removing that dimension gives two signed polynomials for comparison with Brandt. At 83 and 97 their squarefree product determines the rational similarity class of the cuspidal $T_2$, so the comparison also establishes a rational intertwining isomorphism.

| $p$ | Dimensions (minus, plus) | $\epsilon=+1$ | $\epsilon=-1$ |
|---|---|---|---|
| 17 | 1, 2 | $x+1$ | $1$ |
| 41 | 3, 4 | $x^3+x^2-5x-1$ | $1$ |
| 83 | 7, 8 | $x^6-x^5-9x^4+7x^3+20x^2-12x-8$ | $x+1$ |
| 97 | 7, 8 | $x^4-3x^3-x^2+6x-1$ | $x^3+4x^2+3x-1$ |

The cubic at 41 has no rational root by the two tests at $\pm1$. Together with the field tests for 83 and 97, each nonzero signed cuspidal part in this table is simple over $\mathbf Q[T]$. Any nonzero rational vector there generates it under $T$. If even one normalized eigenform in that part annihilated that vector under integration, it would annihilate its entire cyclic span, contradicting nondegeneracy and Hecke compatibility. For the ordinary central value the test uses $(T-3)\{\infty,0\}$, killing the boundary and multiplying the pairing by $a_2-3\ne0$. It is nonzero and has Fricke eigenvalue $-1$ at all four levels. In particular $L(83a1,1)=0$, whereas every conjugate in the sextic orbit is nonzero there.

### Twist sign, central vanishing and analytic orders

Write $r=|D|$ with $(r,p)=1$. The tested vector is
$$
 w_D=\sum_{a\bmod r}\chi_D(a)\{\infty,a/r\}.
$$
All nonzero contributions have the same boundary, which cancels by the character sum. Since $\chi_D(-1)=-1$, this is reflection minus and the residues $a,r-a$ contribute equally after projection. Pairing against $2\pi i f(z)\,dz$ gives $\tau(\chi_D)L(f\otimes\chi_D,1)$. Indeed, insert the Fourier expansion along vertical paths, first stopping at height $y>0$. The finite sum of phases gives the primitive Gauss sum times $\chi_D(n)$. The limit is the Mellin central integral of the twisted cusp form, obtained by continuation from absolute convergence, and $|\tau|^2=r$. Hence this is an exact zero test.

Here is a direct verification of the sign. Write $U_t:z\mapsto z+t$ and use $F_N=\left(\begin{smallmatrix}0&-1\\ N&0\end{smallmatrix}\right)$. For a unit $a\bmod r$, choose $b$ with $pab\equiv-1\bmod r$, and $A=(1+pab)/r$. Then
$$
 U_{a/r} F_{pr^2}
 = r\begin{pmatrix} A & a\\ pb & r\end{pmatrix} F_p U_{b/r}.
$$
The middle integral matrix has determinant 1 and belongs to $\Gamma_0(p)$. The scalar is immaterial for the normalized slash action. Applying the Gauss-sum expression for the twist and permuting $a\mapsto b$ multiplies the Fricke eigenvalue by $\chi_D(-p)$. Mellin inversion under Fricke introduces $i^2=-1$, so
$$
 \epsilon(f\otimes\chi_D)=\epsilon(f)\chi_D(-p)
 =-\epsilon(f)\chi_D(p).
$$
An additional path check gives $F_pw_D=\chi_D(p)w_D$. Indeed $\left(\begin{smallmatrix}-r&b\\pa&-A\end{smallmatrix}\right)$ sends $(\infty,b/r)$ to $(-r/(pa),0)$, reversing the transformed path. This identity is checked for every unramified test. It also explains why all possible non-forced zeros are detected by testing the entire vector in the four simple cases above.

The range $-1500<D<0$ has 457 fundamental discriminants. Enumeration uses squarefree $D\equiv1\bmod4$ or $D=4d$ with squarefree $d\equiv2,3\bmod4$. Primitive positive reduced forms satisfy $-a<b\le a\le c$, $b\ge0$ when $a=c$, $4ac=b^2-D$, $3a^2\le|D|$. These conditions fix the boundary ties. All 457 form counts are independently checked against the [finite Dirichlet class-number formula, equation (17)](https://openmaths.org/courses/NT-ANT/abelian-number-fields-and-dirichlet-l-functions-at-s-1.html), $D h(D)=u\sum_{a=1}^{r-1}a\chi_D(a)$. The code computes the Kronecker symbol by binary reciprocity and checks the local value at each level by Euler's criterion.

| $p$ | Ramified, omitted | Inert | Inert $w_D=0$ | Split | Split $w_D=0$ |
|---|---:|---:|---:|---:|---:|
| 17 | 27 | 212 | 41 | 218 | 218 |
| 41 | 12 | 221 | 4 | 224 | 224 |
| 83 | 6 | 222 | 0 | 229 | 45 |
| 97 | 6 | 224 | 0 | 227 | 3 |

* At 17 and 41, $-3$ is inert and gives a nonzero vector. The quoted prime denominator 63 uses $D<-4$ at each level. Including $-3$ makes it 64. At 41 the four zeros among 157 inert composites are $-776,-1124,-1284,-1495$, each of class number 20. At 17 all 41 zeros among 148 inert composites have class number divisible by 4. The first, $-39$, has class number 4. The converse fails even at equality, as $(p,D)=(17,-228),(41,-724)$ have $h=m_p=4,10$ respectively and nonzero twisted values.
* At 83 the linear orbit has $\epsilon=-1$ and the sextic has $\epsilon=+1$. The first has parity zeros at all 222 inert discriminants. At $-7,-11,-23$ the sextic is nonzero. For split $-8,-19,-24$ the linear orbit is nonzero and the sextic vanishes by parity. At split $-20$ the linear twist has root number $+1$ and zero central value, giving analytic order at least two.
* At 97 the cubic has $\epsilon=-1$, the quartic $+1$. All 224 inert twists vanish on the cubic and none on the quartic. All 227 split twists vanish on the quartic. The cubic twist sign at **each split negative $D$** is $+1$. Its only zeros there, listed with $h$, are $(-727,13),(-1412,16),(-1487,37)$. The middle discriminant is $-4\cdot353$, so exactly two are negatives of primes. Controls at $-3,-4,-8,-11$ give nonzero cubic values and $-7,-15,-19,-20$ give nonzero quartic values. At each of the three zeros the completed $L$-function of each of the three eigenforms is even about 1, with nonvanishing gamma and conductor factors there. Each analytic order is at least two, hence the product for the twisted cubic modular abelian variety has analytic order at least six. The argument gives no Mordell-Weil rank bound or exact order.

### Two direct falsification tests for a single factor

Both of the following examples have $\chi_D(p)=-1$ and concern the untwisted root $+1$ subspace, so each affected twist also has sign $+1$. Repeating the Manin construction at these extra levels gives the displayed factorizations. For $P=(x-a)Q(x)$ with distinct irreducible factors, $Q(T)v$ tests the linear projection and $(T-a)v$ the quadratic projection. The code also tests the ordinary vector and obtains nonzero projections on both factors at both levels. It independently reconstructs the Brandt positive-sign polynomial at 67 and 73 to check each factorization.

| $p,D$ | $m_p,h$ | $P$ | Twisted vector in the computed basis | Factor with a zero |
|---|---|---|---|---|
| $67,-24$ | $11,2$ | $(x-2)(x^2+x-1)$ | $(2,0,8,-2,-4)$ | linear |
| $73,-31$ | $6,3$ | $(x-1)(x^2-x-3)$ | $(0,0,6,0,6)$ | quadratic |

In the second case $Tv=v\ne0$. Thus even a pure prime inert discriminant at $p\equiv1\bmod8$ can have a non-parity zero on an entire constituent. The other constituent has both central values nonzero, exactly as the mass obstruction requires.

## Pillar 3. CFI pinning and the series-parallel compiler

### Structures and observable distinctions

Let $G$ be a finite simple base. Over $v$ put the fiber $F_v$ of even subsets of the edges incident to $v$, viewed as binary vectors. In compact CFI a label $a$ at $u$ is adjacent to $b$ at $v$ on $e=uv$ iff
$$
a_e+ b_e=t_e \pmod 2 .
$$
In the incidence construction introduce two vertices $(e,0),(e,1)$ per base edge. A label at the lower endpoint is joined to the vertex indexed by its bit. At the upper endpoint use its bit plus $t_e$. This is the meaning of "subdivided" here. Subdividing every edge of the compact graph separately would give a different construction. The two instances have $t=0$ and a single defect on the lexicographically first base edge. IDs start at zero in increasing order of base vertex, then increasing binary mask with earlier edges in lower bits. Incidence vertices come last.

The operations are pointwise NOR and Boolean relational composition $R;T$. Bare input is adjacency $A$ and the specified ordered singleton diagonal pins. We compare emptiness of definable relations. Write $k^*$ for the least number of pins for which **some** tuple on the even side defeats **every** response on the odd side. Pins within a tuple are distinct. A repeated response to distinct pins already loses by intersection. The universal relation $J$ is definable by Boolean operations. The expression $J;R;J$ converts nonemptiness to a Boolean value represented by $J$ or the empty relation, so finitely many separating tests can be oriented and conjoined to defeat all responses at once.

**Completeness of the negative tests.** Initially color ordered pairs on both structures by membership in the input relations, using a common palette. In each round refine the color $c(x,y)$ by adjoining
$$
\{(c(x,z),c(z,y)) : z\text{ in the same instance}\}.
$$
Each refined atom is definable by conjoining the old atom and the indicated positive and negative composition tests for all ordered pairs of old atoms. The witness data form a set, eliminating multiplicity. Conversely the stable atoms span a Boolean algebra closed under composition by distributivity and this refinement equation. A difference in the supports of the common colors proves separation. When supports agree and the number of colors stops increasing, old colors cannot split, so all expressions have the same emptiness status. Equality of atom *numbers alone* would be unsound. For example the fan separates at equal counts $33,33$ with identity supplied.

For each separation claim against all responses, the verifier enumerates all ordered response tuples up to permutations checked to be genuine automorphisms. It constructs cycle flips by binary elimination and lifts base permutations, moving the defect along a path by toggling two bits at each shared endpoint. Before pruning, it checks bijectivity and every adjacency row. Even a proper subgroup suffices since every orbit is visited. No degree restriction is imposed on responses. A disagreement on adjacency between pins is itself a composition test. The independent treewidth calculation minimizes maximum later degree over filled elimination orders. Eliminating a vertex cliques its surviving neighbors. The filled graph on survivors depends only on the eliminated set, since a filled edge means a path with eliminated internal vertices in the starting graph. This justifies subset memoization. The width characterization follows by attaching the eliminated vertex to a bag containing that clique in reverse order. Conversely, in a reduced tree decomposition a leaf bag has a vertex exclusive to that bag, whose elimination and fill stay within it. Iteration yields the converse inequality. Testing deleted sets by size gives $m=\operatorname{mod}_{\mathrm{tw}\le2}(G)$.

### Twin obstruction and boundary audit

For symmetric $A$,
$$
E=\neg(A;\neg A)\cap\neg(\neg A;A)
$$
tests the two inclusions of open neighborhoods. Hence $E=I$ precisely in the twin-free case. In the presence of distinct twins and no pins, every bare relation is constant on products of open-neighborhood classes. This holds for $A$ and survives Boolean operations and existential composition, proving genuine undefinability of $I$. The mere failure of a particular candidate formula would be insufficient. For a simple base of minimum degree at least two the incidence construction is twin-free. A vertex label's neighbors recover its incident edges and bits. Two distinct base vertices cannot have the same incident edge set of size at least two. Each edge vertex sees both endpoint fibers because either bit is locally possible, and its paired vertex has disjoint neighbors. The two sides of the bipartition have nonempty neighborhoods in opposite parts.

| Base | Compact size | Unordered twin pairs, even / odd | Bare unpinned stable atoms | With $I$, first refinement | Incidence size and bare separation |
|---|---:|---:|---:|---:|---:|
| $K_{2,4}$ | 24 | 8 / 0 | 5 = 5 | 5 vs 4 | 40, 26 vs 30 |
| $K_{2,6}$ | 76 | 32 / 0 | 5 = 5 | 5 vs 4 | 100, 26 vs 30 |

In each compact example pinning ID 0 defeats every single response. Thus $k^*=1>0=m$, and both proposed repairs give $k^*=0$ here. The unequal twin counts do **not** provide a counting primitive. With $I$ one can directly test $E\setminus I$. With $I$ the unpinned compact tests also separate for the triangle, square, diamond, $K_{2,3}$, three length-three paths between two endpoints, five-vertex fan and triangle with an added degree-two vertex on each edge retaining the triangle.

| Compact base | $(\mathrm{tw},m)$ | Bare unpinned tie | Pinning result |
|---|---|---:|---|
| Two $K_4$ sharing vertex 0 | $(3,1)$ | 13 | Both cut groups of size 16 defeat all 56 responses. All 24 labels over the six other vertices admit matches. |
| Two $K_4$ joined by $04$ | $(3,2)$ | 18 | All three single-pin groups fail. The zero labels over $(0,1)$ tie against IDs $(20,28)$ with 317 atoms. Those over $(0,4)$ defeat all 1,560 ordered distinct responses. |
| Wheel with four rim vertices, triangular prism | $(3,1)$ | 13, 8 | Every single-pin group separates. |
| $K_4$ with one edge or all edges subdivided once | $(3,1)$ | 20, 10 | Every single-pin group separates, including the new vertex 4. |
| Octahedron, opposite pairs $i+j=5$ | $(4,2)$ | 5 | One pin fails. Zero labels over adjacent $(0,1)$ separate. Opposite $(0,5)$ tie against two labels over vertex 0, IDs $(0,1)$, at 209 atoms. |
| Wagner $V_8$ | $(4,2)$ | 5 | One pin fails. Zero labels over $(0,4)$ separate. |

For single pins on the bridge, the two endpoint groups must be tested separately. Each group consists of labels over both ends of the base edge. Representatives 0 and 4, each covering eight labels, match 4 and 0 respectively on the odd side. Representative 8 for the other 24 matches 8. The different tie sets rule out an automorphism merging any of these three groups, since definable tests are invariant under automorphisms. The cross test includes all $16\cdot15=240$ responses using bridge endpoints. The 209-atom tie is therefore a failure of separation for the specified pair of pins, even though the compact octahedral graphs are twin-free. The octahedral incidence repair defeats all $72\cdot71=5112$ ordered distinct responses to the opposite pins, including those using edge vertices. All compact bases in this second table are twin-free on both sides.

### Compiler theorem with explicit inputs

**Theorem.** On the incidence construction of a finite simple base of minimum degree at least two, supply the unary fibers $F_v$ and unary labels for one chosen pin in each $F_s$, $s\in S$. If $\mathrm{tw}(G-S)\le2$, a circuit with only NOR and composition gates decides whether these choices extend to one label per vertex satisfying every edge. Thus zero labels in the untwisted instance pass, while every choice on the one-defect instance fails. Indeed summing all local even parities forces $\sum_e t_e=0$ in $\mathbf F_2$. The extension test also works for arbitrary twists. With actual fiber diagonals supplied, the reduction needs no minimum-degree hypothesis.

**Language audit.** The specified terminal list contains identity, adjacency, a diagonal per base vertex, a diagonal per base edge and the pin diagonals. A gate list alone therefore understates the language. Even deleting the identity terminal while retaining all the color diagonals leaves identity as their union. These are extra inputs compared with bare adjacency. In the new compiler each unary input is only a row cylinder $U\times V$ on the incidence universe $V$. Intersecting with $E$ gives its diagonal. Between two distinct adjacent base fibers $A;A$ already tests exactly the required edge since a simple base has a unique common incident edge. Thus the new gates need neither an identity terminal nor edge colors nor a transpose primitive. Both orientations are emitted explicitly. The loops over labels in the audit and the counting of test cases occur outside the circuit. These circuits respect relabelings carrying the named predicates along. They require **base colors**. In particular a rotation of the unpinned untwisted cycle can move one whole fiber to another, so those individual predicates cannot generally be defined in the uncolored language or by naming only automorphism orbits. This construction supplies no general uncolored pinning law.

**Proof of reduction.** Keep diagonal domains $D_v$ of surviving labels. Check each pinned-pinned edge directly and restrict each unpinned neighbor of a pin by its edge test. Every active edge is read within its current endpoint domains by composing with the two diagonals. Record an independent check $R$ as $J;R;J$ and conjoin all checks.

The invariant is that each live edge end represents a nonempty group of original incidences at its vertex, with bit equal to their XOR. Groups at a vertex are disjoint. The domain projects onto *all* bit tuples with a prescribed total parity on the remaining groups, provided at least one group remains. With no groups the domain may be empty. Initially every unfixed incidence is its own group and the even parity equation gives this assertion. Each live binary constraint equates the XOR of the two endpoint bits to a fixed bit. The reduction preserves existence by the following steps.

1. **LOOP** intersects the domain with the loop on its diagonal. This fixes the sum of the two local bits and consumes them. Every assignment of remaining bits with the adjusted parity extends, whenever there are remaining groups.
2. **PAR** replaces two constraints between the same distinct vertices by their truth-value XNOR, restricted to the current domains. This sums the two equations and merges the two groups at each end. Each merged bit can split arbitrarily subject to its sum. If both old equations fail, flip both constituent bits at one endpoint, preserving the merged bit, local parity and all other active constraints. The domain projection guarantees a realizing label there. Thus XNOR is exact for **existence**, although it can accept individual pairs violating both constraints. Generic binary constraints would not justify this step.
3. **ROOT** records nonemptiness of an isolated domain.
4. **D1** eliminates a leaf whose sole group has a forced bit. Intersect its neighbor's domain with $R;J$ for the relation directed toward the leaf. This fixes one group and preserves the invariant.
5. **D2** composes the two directed relations through the removed vertex. Its two bits realize every pair with the prescribed sum. Composition therefore produces exactly one XOR equation with the appropriately adjusted constant. Equal outer endpoints give a loop.

Each reduction decreases the number of active vertices or edges. With loops and parallel pairs processed first, a nonempty simple residual graph of width at most two has a vertex of degree at most two. Suppression of a degree-two vertex with distinct neighbors is a minor operation by contraction, so the width bound persists. This proves termination and the theorem. The description "four rules" groups operations differently. There are five named actions, and eager PAR means LOOP is normally unreachable on simple inputs. A second triangle schedule suppresses a vertex incident with two parallel edges before merging them, genuinely testing LOOP.

**Independent truth table.** The verifier enumerates every global edge-bit assignment, reconstructs the local labels from it, discards odd local parities, and collects feasible pin tuples. It compares the emitted circuit on **every** in-fiber tuple on both sides. The 17 specified positive cases plus the square, fan, $K_{2,6}$ and singly subdivided $K_4$ give 21 bases with 48 to 159 gates under the normal schedule. These include all nine width-two examples above with no pins. The other tests pin 0 for $K_4$, $K_{3,3}$, the wheel, wedge and prism, pin 4 for both subdivisions of $K_4$, pin $(0,1)$ for the octahedron, cube and Wagner graph, pin $(0,4)$ for the bridge and pin the nonadjacent pair $(0,2)$ for Petersen. All 482 evaluations agree, with 129 of 241 even assignments and 0 of 241 odd assignments accepted. In particular only 16 of 32 even wedge choices and 16 of 64 even bridge choices extend. A claim of acceptance for arbitrary even pins would be false. The alternative triangle uses 41 gates. The wedge with $S=\{1\}$, bridge with $S=\{0,1\}$, and Petersen graph with adjacent $S=\{0,1\}$ leave explicit $K_4$ minors on surviving indices $(0,4,5,6)$, $(4,5,6,7)$ and $(3,7,8,9)$ respectively. These obstructions certify failure of the width hypothesis only.

## Pillar 4. Arcs, syndromes and rank colorings

### Exact minimum in the order-17 plane

Represent each projective point and dual line by its unique vector whose first nonzero entry is 1. Incidence is zero dot product. The verifier constructs every line from its equation, checks its 18 points and records the line of every pair. A complete arc is an arc whose secants cover every exterior point. Up through size five even $k+16\binom{k}{2}$ is at most 165, below 307.

Four ordered arc points form a frame. For a frame $(a,b,c,d)$ the coordinate change with rows $(b\times c)/((b\times c)\cdot d)$ and its two cyclic analogues carries it to the coordinate points and $(1,1,1)$. The rows are independent, the denominators nonzero, and only a scalar fixes this ordered target. In the fixed frame 210 points avoid the six joins. The setwise frame stabilizer gives 11 orbits on these points. The computation retains **all** 16,485 compatible unordered pairs of extras. For each first unmarked six-set, every one of its $6\cdot5\cdot4\cdot3$ ordered frames is normalized, recording the unordered complementary pair. Any equivalence between normalized sets arises this way by taking preimages of the standard frame. The resulting 74 disjoint orbits are checked to partition the original pairs.

Write $U(A)$ for points off the secants. Each extension selects $x\in U(A)$ and removes from $U(A)$ all joins $xa$ with $a\in A$. The search orders **only the new points** by increasing index. Any completion has such an ordering after transporting its initial six-set to one representative. At size eight, for each $y\in U(A)$ intersect the candidate set with $\bigcup_{a\in A}ya$. This tests all possible ninth points simultaneously. Membership means that $y=x$ or $y$ is covered on a new join. Thus the intersection is precisely the complete extensions. Stopping when empty cannot remove a solution.

| Size | Nodes or final candidates | Minimum free points |
|---|---:|---:|
| 6 | 74 | 100 |
| 7 | 7,703 | 54 |
| 8 | 233,312 | 20 |
| 9 | 2,308,831 | At least 1, zero complete |

For the proposed cap at seven, put $g(x)=|U(A)\cap\bigcup_{a\in A}xa|$. The two single additions cover at most $g(x)+g(z)$ points, including both endpoints. Their mutual line contributes at most $q-1$ further points. Hence a strict shortfall against $|U(A)|$ safely excludes the pair. When sorted by decreasing gain the largest remaining gain bounds every later choice. This proof assumes the same set $U(A)$ throughout each comparison. The replay measures this inequality independently and **never uses it to prune**. In the replay's fixed order all 2,308,831 compatible pairs pass that loose necessary condition, and all fail the exact intersection test. Counts of pruned partial states depend on ordering and eligibility. The standard frame followed by $(1,y,z)$ for $(y,z)=(13,5),(15,16),(11,13),(2,8),(12,11),(16,7)$ supplies the upper bound by the direct test below. Thus $t_2(2,17)=10$.

### Direct point and subgroup checks

All 15 reconstructed point sets agree with the supplied coordinates. At 43 and 71 the fixed points come first in the reconstruction. For each supplied arc the verifier computes every join by a cross product, verifies exactly two arc points lie on it and tests all exterior points. Every exterior degree $d_x$ is positive. The identities
$$
 \sum d_x=(q-1)\binom{k}{2},\qquad
 \sum\binom{d_x}{2}=3\binom{k}{4}
$$
follow by counting incidences and pairs of secants with disjoint endpoints. Upon deleting point $i$, the new uncovered count is one for $i$ plus the number of degree-one exterior points whose only secant uses $i$. Indeed at most one secant through any exterior point uses $i$.

| $q$ | $k$ | Exterior points | Uncovered after deleting one, min to max | Verified cyclic orbit lengths |
|---:|---:|---:|---:|---|
| 29 | 13 | 858 | 31 to 31 | 13 |
| 37 | 16 | 1,391 | 8 to 22 | No subgroup claimed |
| 41 | 16 | 1,707 | 25 to 31 | $3(5)+1$ |
| 43 | 16 | 1,877 | 22 to 38 | $2(7)+2(1)$ |
| 47 | 18 | 2,239 | 14 to 33 | $8(2)+2(1)$ |
| 53 | 20 | 2,843 | 9 to 28 | $9(2)+2(1)$ |
| 59 | 22 | 3,519 | 8 to 20 | No subgroup claimed |
| 61 | 20 | 3,763 | 33 to 53 | $4(5)$ |
| 67 | 22 | 4,535 | 32 to 36 | $2(11)$ |
| 71 | 22 | 5,091 | 51 to 61 | $2(10)+2(1)$ |

At 29 the unique projectivity shifting the first frame to the next cycles the supplied arc in order, and every plane point has period 13. No invariant point means its three-dimensional representative has irreducible characteristic polynomial. Identifying the resulting field algebra with $\mathbf F_{29^3}$ puts this action inside its multiplicative group modulo scalars, a Singer group. The seven other cyclic examples use diagonal maps $(1,a,b)$ reconstructed with the seeds in the verifier. Distinct generated points and return after the claimed period certify orbit sizes and exact order. Thus **eight** examples have certified cyclic symmetry. These constructions prove upper bounds in the ten larger planes. No novelty, record priority or lower bound in those planes follows from witness verification.

### Exact decoding and rational spectrum

With the arc as columns of a parity check matrix, all triples are independent and any four are dependent. Thus the code has dimension $k-3$ and minimum weight four. The replay forms sets of nonzero one-column multiples and sums on two distinct columns, then classifies every nonzero vector in $\mathbf F_q^3$. The remaining vectors have minimum weight three since any triple spans. It repeats after **each** deletion, comparing the weight-three count with $(q-1)$ times the projective uncovered count.

| $q$ | $k$ | Counts at minimum weights 1, 2, 3 | Weight 3 after last deletion | All deletion gaps in points, min to max | $\mathrm{tr}(W^2)$ before and after adding last point |
|---:|---:|---:|---:|---:|---|
| 11 | 7 | 70, 1,260, 0 | 190 | 19 to 19 | $798$ to $791$ |
| 13 | 8 | 96, 2,100, 0 | 180 | 15 to 17 | $7663/6$ to $3487/3$ |
| 17 | 10 | 160, 4,752, 0 | 176 | 8 to 14 | $57827/24$ to $95194/45$ |
| 19 | 10 | 180, 6,678, 0 | 252 | 13 to 22 | $14737/4$ to $77555/24$ |
| 23 | 10 | 220, 11,946, 0 | 1,034 | 47 to 55 | $55943/8$ to $404803/60$ |

Hence the radii are two and three respectively. The precise order-17 deletion counts in supplied order are $(9,13,10,9,8,14,12,11,11,11)$. This corrects the map's 11 to 19 range. Only at 11 do all single deletions give the same number of minimum-weight-three syndromes. At 23 exactly three points have degree five.

Let $M$ be the exterior point by secant incidence matrix, $D=\mathrm{diag}(d_x)$ and $D^+$ invert the positive entries while preserving zeros. Each nonzero row contributes one to the trace of $W=M^tD^+M$, so $\mathrm{tr}(W)=E-U$ for exterior count $E$ and uncovered count $U$. Every row sum is $q-1$ because $D^+M$ sends the all-ones vector to the indicator of covered exterior points, and each secant has exactly $q-1$ exterior points. On all five complete and last-deleted arcs, exact positive leading minors of $\mathrm{lcm}(1,\ldots,\lfloor k/2\rfloor)W$ give full rank $\binom{k}{2}$ for the current size $k$. Symmetry and row sums bound the spectrum by $0<\lambda\le q-1$. For $v=e_0-e_1$ in lexicographic secant order, the leading minors through size three of
$$
 [v^t W^{i+j}W((q-1)I-W)v]_{i,j=0}^2
$$
are strictly positive on each complete example. Using the integer multiple of $W$ scales this matrix by positive diagonal congruence and a positive scalar. This finite test alone does not establish a general spectral bound.

At 11 put $S=M^tDM$. The exact minimal polynomials **on the sum-zero subspace**, up to scalar, are
$$
 (x-22)(x^3-55x^2+947x-4897),\qquad
 (2x-13)(108x^3-1854x^2+10455x-19303)
$$
for $S,W$ respectively. The replay checks annihilation on every $e_0-e_j$ and independence of the first four Krylov vectors at $v$ by their Gram determinant. The constant eigenvalues 46 and 10 fail the displayed polynomials, so an unqualified matrix identity is false. The cubic reductions have no root modulo 17 and 31 respectively, with leading coefficient preserved, and discriminants 389200 and 743711220 are positive nonsquares. Both cubics are irreducible with group $S_3$. In each full characteristic polynomial the constant-vector factor occurs once, the other linear factor twice and the monic cubic to power six. Indeed the remaining dimension is 20, and traces 420 and 126 give these multiplicities uniquely.

### Erdos #1183(i) for rank colorings

For $A\subseteq\{0,\ldots,n\}$ let $F(A)$ be the maximum cardinality of a union- and intersection-closed family of subsets of an $n$-set using ranks in $A$, with $F(\varnothing)=0$. For the two color supports $A_0,A_1$ of a length-$n+1$ word, write $P_w(n)=F(A_0)+F(A_1)$. The minima of the sum and of the larger term over words are $\mathrm{prk}(n)$ and $f_{\rm rank}(n)$. This is the rank-coloring restriction of [Erdos and Ulam problem 1183, part (i)](https://www.erdosproblems.com/1183). A lower bound over this restricted set of colorings need not hold over arbitrary colorings of individual subsets.

**Representation.** Remove always-absent coordinates, take always-present coordinates as a base, and group the rest by identical membership columns. Give each group its positive cardinality as weight. Order groups by reverse containment of the families of members containing them. Every member is then an ideal. Intersecting all members containing a given group realizes its principal ideal. Unions realize every nonempty ideal, and intersection of all members realizes the empty ideal. Conversely a base and disjoint blocks of the given sizes realize any weighted ideal model. Ranks are the base size plus ideal weight. An optimum on nonempty $A$ uses both extrema, since an omitted low or high endpoint permits adding a new comparable bottom or top set. Translate the minimum to zero. A chain realizes $|A|$, and a linear extension gives $|Q|+1$ strictly increasing ideal weights for a poset $Q$, so $F(A)\le 2^{|A|-1}$.

**Exact computation.** For every interior allowed rank $j$ combine the optima below and above $j$ including $j$ on both sides, subtracting one. This realizes their ordinal sum and covers every nontrivial ordinal cut. For a model with no cut and at least two elements, take a linear extension in increasing order of the triple
$$
 (|\operatorname{Pred}(x)|,\ \text{mask of }\operatorname{Pred}(x),\ \operatorname{wt}(x)),
$$
where predecessors are strict. This is possible by sorting first by predecessor cardinality. The masks in a tie use only earlier cardinality classes. There must be two or more minima, so the first weight is at most half the total. No subsequent element can have the entire current prefix as predecessors. If it did, every remaining minimum outside that prefix would by sorted cardinality also cover the prefix, yielding an ordinal cut.

The replay therefore tries each allowed first weight up to half-span and each proper ideal $D$ of the current prefix as predecessor set, enforcing the sorted triples and allowing ties. On adjoining an element of weight $r$, existing ideals persist and exactly those $I\supseteq D$ acquire a second version at rank $\mathrm{wt}(I)+r$. Intersecting the allowed shifts for all such $I$ tests every positive $r$. Each ideal retains its own mask, even in a rank collision. This proves coverage and soundness. The full ideal is always last in the list by induction. A branch reaching total weight equal to the span records the number of ideals. An earlier dead end cannot be an optimum with both required extrema. Positive weights force termination. Clipping exact values at population plus eight is safe for the threshold search. In an ordinal split, one saturated child and the other child's chain already saturate the parent. The two final upper witnesses use the full search without this clipping.

**Lower filter.** The replay computes $LB_{\rm cap}$ using population, shared-endpoint ordinal sums, and the product bound
$$
 F(A)\ \ge\ 2 F(A\cap(A-j)),\qquad j>0,
$$
realized by adding a disjoint block of size $j$ independently. Testing this product only when $j$ and $\max A-j$ belong to the translated support keeps both endpoints available. Other shifts can also be realized inside a shorter interval followed by endpoint extensions. For an additional bound use the poset with relations $a<b,c<b,c<d$ and weights $(1,2,1,3),(2,1,2,3),(1,3,1,4)$ or its dual. Its eight ideals have ranks $0,a,c,a+c,a+b+c,c+d,a+c+d,a+b+c+d$ using the same letters for weights. Containment of the rank set suffices. Each construction is feasible, so maxima and downward clipping give $LB_{\rm cap}\le F$. Enlarging a support within its endpoints preserves each construction by induction. Adding exterior endpoints permits a chain extension by a shared cut, and the population cap grows with the support. For an independent small-case control, all 65,536 families on a four-element ground set are tested directly for closure under both operations. Their maxima agree with the weighted-poset solver for all 32 rank supports. The verifier also checks the inequality and one-bit monotonicity on all six-bit masks and all 256 odd nine-bit masks.

**Exhaustiveness.** Appending or prepending one rank adds at least one to the corresponding color optimum by an endpoint extension, including an absent color. Thus excess $P_w(n)-(n+1)$ cannot decrease under either extension. Define $F_7(n)$ as the number of words up to color exchange with excess at most seven. Start with one fixed first color. At each step try both new bits, requiring both the old prefix and the color-normalized suffix to survive the preceding step. Any true survivor has these properties. The changed support is scored in reverse order, valid by complementing subsets, and the unchanged support retains its translated score. Discard only when the sum of lower scores exceeds $n+8$.

The live replay uses all 214 survivors at dimension 38 without a reversal quotient. At dimensions 34 through 38 the candidate counts are 7,914, 3,949, 1,758, 640 and 214. For each remaining word, strengthen the lower score by the clipped exact calculation on intervals of length at most $L$ and all shared-endpoint splits on longer intervals, also retaining the original bound on longer intervals. This yields

| $L$ | 13 | 23 | 29 | 35 |
|---|---:|---:|---:|---:|
| Survivors | 62 | 12 | 2 | 0 |

Consequently $F_7(38)=0$ and $\mathrm{prk}(38)\ge47$. Extension gives $\mathrm{prk}(39)\ge48$. The following exact maxima certify equality and $f_{\rm rank}(38)=f_{\rm rank}(39)=24$ by rounding half the sum up.

| $n$ | Rank word | $(F(A_0),F(A_1))$ |
|---|---|---|
| 38 | 010110011100101101000111011010001100100 | $(24,23)$ |
| 39 | 0101100111010010001110100111000101101001 | $(24,24)$ |

At a cut rank shared by two subwords, concatenate the extrema for its color with one common set. The other color has a gap, so its two families can be placed in disjoint rank intervals ordered by containment with no shared set. This also covers an absent color. Hence $\mathrm{prk}(n)-1$ is superadditive. For $\Gamma=\sup_n\mathrm{prk}(n)/(n+1)$, iteration at 38 gives $\mathrm{prk}(38t)\ge46t+1$ and
$$
 \Gamma\ge 23/19>47/39>6/5.
$$
The second ratio is the direct finite test.

**Periodic boundary.** Let $u$ have positive length $p$ and $k\ge1$ be integral. For each color present choose one residue $i$ of that color. A base of size $i$ and $k-1$ independent blocks of size $p$ fit since $i+(k-1)p\le kp-1$. All $2^{k-1}$ unions have that color. With both colors present, $P_{u^k}(kp-1)\ge2^k$, even if $p$ is not the least period. For a constant block the exact score is $2^{kp-1}$, still sufficient for $p\ge2$ and insufficient for $p=1$. This identifies the sharp exception among nonempty binary blocks. For example at repetition counts 1 through 4 the replay obtains $(2,4,8,16)$ for 01, $(5,11,22,44)$ for 00101, $(1,2,4,8)$ for 0 and $(2,8,32,128)$ for 00.

## Replay and integrity

The file is self-contained. It uses only `fractions`, `functools`, `itertools` and `math`. The verifier accepts no problem input and uses no I/O except stdout. No import reaches a project module. An independent source and syntax-tree inspection found zero floating or complex literals, zero true-division nodes or single-slash tokens, zero negative exponent expressions, zero assertion statements and zero external input calls. Modular inverses use nonnegative exponents or explicit rational arithmetic. Neither artifact contains a Unicode en or em dash.

The tested interpreter was CPython 3.14.8. From the repository root the replay commands are

```sh
v=studies/certified_w37_qldpc_b83_s6_cfi_compiler_pg2q_erdos1183/verify_w37_ibm72_2adic_b83_s6_sp_compiler_pg2q_erdos_certified.py
python3 -I -B "$v" >normal.out 2>normal.err
python3 -I -O -B "$v" >opt.out 2>opt.err
python3 -I -B -W error "$v" >warning.out 2>warning.err
cmp normal.out opt.out
cmp normal.out warning.out
wc -c normal.err opt.err warning.err
sha256sum "$v" normal.out opt.out warning.out normal.err opt.err warning.err
```

All three executions reached the final pass line. Direct byte comparison succeeded for both pairs. File digests include the final line feed.

| Mode | Exit | Stdout bytes | Stderr bytes |
|---|---:|---:|---:|
| `python3 -I -B` | 0 | 13546 | 0 |
| `python3 -I -O -B` | 0 | 13546 | 0 |
| `python3 -I -B -W error` | 0 | 13546 | 0 |

### SHA256

```text
2a91fd90689da78427bca06e5bab37235d85371d1d3346107527d813f40f8fe7  verify_w37_ibm72_2adic_b83_s6_sp_compiler_pg2q_erdos_certified.py
0f9a75dbe8f41435cef6210c1dd7469625b5c6520f8db790737781183d81c02e  normal.out
0f9a75dbe8f41435cef6210c1dd7469625b5c6520f8db790737781183d81c02e  opt.out
0f9a75dbe8f41435cef6210c1dd7469625b5c6520f8db790737781183d81c02e  warning.out
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  normal.err
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  opt.err
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  warning.err
```
