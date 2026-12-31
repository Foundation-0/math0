# Higher Pisot clocks and rational greedy orbits

## Executive verdict

| Tag | Question | Result |
|---|---|---|
| N1 | Exact count for every integer denominator | A finite determinant in §1 counts states. A second determinant classifies **all** zero defects. For degrees 3, 4 and 5 the matrices have explicitly bounded size and integer entries. |
| N2 | Ehrhart law, even eventually | Impossible in each of the three degrees. Even the indicator of zero defect fails to be eventually periodic. |
| N1 | Infinite zero families | For every $e\ge0$, $\Delta_3(3^e)=\Delta_4(5^e)=\Delta_5(5^e)=0$. The Pentanacci certificate begins with 3,440 configurations and ends at step 131. |
| N0 | First carry | The number of fixed residue vectors at age $\pi(p)$ modulo $p^2$ is $p^{2d-r}$. |
| N1 | Tribonacci census | Among all 303 primes through 2000 only 2 and 11 lose rank. Their ranks are 2 and 1. No rank-zero prime occurs in the range. |
| N1 | Norm-positive quadratics | §5 gives all cases, including the ramified exception at 3 and a separate rule at 2. |
| N2 | Proposed rational equation and denominator sufficiency | The equation lacks a factor $b$. Divisibility by $a^k-b^k$ alone is insufficient. |
| N1 | Rational classification | An orbit of least residues decides each denominator. For $3722/2705$ the first positive period is 5, with one positive cycle each at 5 and 6. |

**Scope of tags.** N0 marks standard facts or supplied starting results. N1 marks a derivation, construction or computation given here, without claiming historical priority. N2 marks a refuted statement. A heading's tag covers its argument and tables unless superseded. The Python program checks the finite certificates, including exhaustive finite exclusions. The quantified conclusions use the proofs below. This is not a formal proof-assistant development.

## 1. A finite closed formula and a zero-set decision theorem

### N0. Residues and boundedness

Let $R=\mathbb Z[\beta]$ for a real Pisot unit $\beta>1$ of degree $d$. Use the power basis in ascending order, column vectors and the matrix $M$ of multiplication by $\beta$. Write
$$
 T x=\beta x-\lfloor\beta x\rfloor,\quad
 L_q=q^{-1}R\cap[0,1),\quad
 P_d(q)=\#\{x\in L_q:T^n x=x\text{ for some }n>0\}.
$$
The subscript refers to the chosen clock. The residue of $x$ is $qx\bmod qR$. Every residue occurs by subtracting the floor of a representative. Under $T$ the residue advances by $M$, a permutation modulo every $q$.

For any other embedding $\sigma$, the recurrence with digits at most $D=\lfloor\beta\rfloor$ gives
$$
 |\sigma(T^n x)|\le |\sigma(\beta)|^n |\sigma(x)|+
 D/(1-|\sigma(\beta)|).
$$
The real coordinate is bounded too. Inverting the embedding matrix bounds every coefficient, so each forward orbit is finite. Its eventual cycle visits every residue of the original residue orbit. Consequently there is at least one periodic lift per residue. Periodic points satisfy the same bound with the first term deleted, by taking arbitrarily large multiples of their period. The same argument bounds the difference of two periodic points since the difference digits have absolute value at most $D$.

### N1. Explicit matrices, valid for every $q\ge1$

For a general Pisot unit take any integer $C$ strictly above the coefficient bounds just obtained. For example, multiply the vector of embedding bounds (1 at the real place) by the entrywise absolute value of the inverse embedding matrix and exceed its largest entry. For the three Multinacci clocks below **use $C=8$ for the nonconstant coefficients**. Define the finite vertex list
$$
 V_q=\left\{\frac{c_0+\sum_{i=1}^{d-1}c_i\beta^i}{q}:
 |c_i|<Cq\ (i>0),\quad
 -s\le c_0<q-s,\quad s=\sum_{i=1}^{d-1}c_i\beta^i,\quad c_i\in\mathbb Z\right\}.
$$
Its size is $N=q(2Cq-1)^{d-1}$. Put $A_{xy}=1$ if $\beta x-y$ is an integer and 0 otherwise, for $x,y\in V_q$. Each row has at most one 1. Let $B_h$ act on unordered $h$-element subsets in a single residue, with a 1 from $S$ to $S'$ exactly when $\{Tx:x\in S\}=S'$. An exit or a merge gives a zero row. Write $F(J)=\deg_z\det(I-zJ)$, including $F(\varnothing)=0$.

Then the finite formulas and the classification are
$$
 \boxed{P_d(q)=F(A),\qquad \Delta_d(q)=F(A)-q^d,\qquad
 \{q:\Delta_d(q)=0\}=\{q\ge1:\det(I-z B_2)\equiv1\}.}
$$
In particular this is a test using only $q$, fixed algebraic constants and finite arithmetic. Equivalently build pairs in each residue and delete vertices with no surviving successor for $\dim B_2$ rounds, where $\dim B_2$ denotes matrix dimension. Zero defect means nothing remains. The dimension is at most $N((2C)^{d-1}-1)/2$, since each nonconstant coordinate has at most $2C$ choices in a specified class and the constant has one. Thus the decision uses a bounded graph of size $O_d(q^d)$ for these clocks. Section 4 gives a second classification by divisibility.

**Proof.** Order a partial functional graph by distance to cycles or exit. Its determinant factors as $\prod_{\mathcal C}(1-z^{|\mathcal C|})$ over cycles, by triangular elimination of transient vertices and the cyclic permutation blocks. Its degree counts vertices on cycles. All periodic points belong to the list. A periodic subset has periodic elements because a return permutes its elements. Conversely any subset of distinct periodic elements in one residue returns under a common multiple of their periods. Thus if $m_u$ is the periodic multiplicity above $u$, then $F(B_h)=\sum_u\binom{m_u}{h}$. Since $m_u\ge1$, the classification follows, as does the signed formula
$$
 \Delta_d(q)=\sum_{h=2}^{H}(-1)^h F(B_h)
 \quad(H\ge\max_u m_u).
$$
One can take $H=3,6,10$ respectively by §2. In degree 3 the correction is exactly the pair count minus the triple count. All formulas are finite determinant expressions, with no unknown orbit periods in the inputs.

## 2. Exact enclosures and the finite counts

### N0. The Multinacci ring

Here $f=X^d-\sum_{j=0}^{d-1}X^j$, with a unique positive root $1<\beta<2$ by the decreasing inverse-power sum. Its roots satisfy $z^d(2-z)=1$. If $|z|\ge1$, the triangle inequality gives $|z|\le\beta$ with equality only at $\beta$. For $1<r<\beta$, $r^d(2-r)>1$ by $(X-1)f(X)=X^{d+1}-2X^d+1$. This rules out $|z|=r$ since $|2-z|\ge2-r$. On the unit circle equality would require $z=1$, excluded. A nontrivial monic integer factor omitting $\beta$ would have nonzero constant term of absolute value below one. Hence $f$ is irreducible, and the constant term makes $\beta$ a unit. Here
$$
 M(c_0,\ldots,c_{d-1})=(c_{d-1},c_0+c_{d-1},\ldots,c_{d-2}+c_{d-1}).
$$

### N1. A uniform coefficient certificate

For a periodic point or a difference of two periodic points write its real value as $x$ and its nonconstant coefficient column as $y$, in actual units before clearing denominators. Under one simultaneous step
$$
 y'=Ay+e_1 x,\qquad
 Ay=(y_{d-1}-\textstyle\sum_{i=1}^{d-1}y_i\beta^i,
 y_1+y_{d-1},\ldots,y_{d-2}+y_{d-1}).
$$
Here $A$ is local to this bound. The digit affects only the constant. Let $s_i=\sum_{j=0}^{99}|(A^je_1)_i|$ and $r=\|A^{100}\|_\infty$ (maximum absolute row sum). The following are strict upper bounds multiplied by $100000$.

| $d$ | bounds for $s_i$ | bound for $r$ |
|---|---|---|
|3|600667, 327697|1|
|4|699715, 635019, 363368|1|
|5|766612, 751259, 653618, 388424|3|

Taking the maximum $Y$ of $\|y\|_\infty$ around the cycle gives $Y\le rY+\max s_i$, hence $Y<8$. The routine `contraction` applies the displayed linear map to interval columns of the identity 100 times. It rounds lower endpoints down and upper endpoints up at each product.

**Exact comparisons.** Put $B=2^{512}$. Integer bisection of $(2B-l)l^d-B^{d+1}$ brackets $B\beta$ between consecutive integers $l,l+1$. The weights $w_0=B$, $w_i=\lfloor l^i/B^{i-1}\rfloor$ obey $w_i\le B\beta^i<w_i+64$ for $i>0$, checked at the upper endpoint. Use the linear code $E(c)=\sum c_iw_i$. For coefficients of magnitude at most $10^6$, the scaled error is less than $10^9$. A nonzero algebraic integer here has integer norm of magnitude at least one and every other conjugate is bounded by $5\cdot10^6$. Thus its scaled absolute value is at least $B/(5\cdot10^6)^4>10^9$. Signs, equality, sorting and the divisions into real unit intervals are exact.

The program limits direct evaluations to coefficients at most $10^4$ in magnitude. For seed and state floors the multiple subtracted is bounded by $31\cdot10^4+19$, since $\sum_{i=0}^4 2^i=31$. In the configuration routine codes are refreshed by a multiplication table on each step. Entries are direct evaluations or their negatives, possibly scaled by at most 5. Intermediate comparisons involve at most four such terms and two shifts by $p$. These bounds stay within the separation margin. In particular a code difference used as a lookup key agrees exactly with the underlying vector difference.

### N1. Gap enumeration and multiplicities

For a nonzero signed difference $g=x-y$ of periodic points, $|g|<1$. Distinct periodic points cannot merge. The possible next differences are
$$
 \beta g\quad\text{and}\quad \beta g-\operatorname{sgn}(g),
 \qquad 0<|g'|<1 .
$$
Indeed the larger input has a digit at least as large and the alphabet is binary. The search allows every indicated successor, which can overestimate the feasible set.

For denominator $p$ and residue $u$, enumerate nonconstant numerator coefficients in $(-8p,8p)$ congruent to $u$. For each tail choose the at most two constant coefficients congruent to $u_0$ giving $0<|g|<1$. These are the two neighboring shifts in `seeds`. If the residue cycle has length $k$, replace this section by its full $k$-step image until equality. Every periodic difference persists, since it has an equally periodic predecessor $k$ steps back. Equality is checked by actual set comparison. For the integral section $p=1$, also discard any gap with no remaining successor, to stability. For nonzero residues the program checks forward closure cyclically. Only containment of the true gaps is needed.

The integral positive gaps number 4, 14 and 42. For degree 3 they are
$$
 2-\beta,\quad 1-2\beta+\beta^2,\quad 2+\beta-\beta^2,\quad 2\beta-\beta^2 .
$$
Translate a possible fibre to have minimum zero. Each further point must be a positive integral gap and differ from every earlier point by such a gap. The counts of increasing lists, starting with the singleton, are
$$
 (1,4,2),\qquad(1,14,30,19,6,1),\qquad
 (1,42,264,590,674,502,260,92,20,2).
$$
In each case the next list is empty. These are upper bounds on shapes, with no assumption that all occur.

For the numerical counts the verifier works one residue cycle of length $k$ at a time. It iterates $T^k$ from a representative reduced into the interval until a point repeats. This gives a periodic base point. Add every allowed signed integral gap and retain points in the interval, including the base point. This finite set contains all periodic lifts of the representative. Apply full $T^k$ images until equality. All periodic lifts persist, and equality means a permutation, so the survivors are exactly those lifts. Termination follows from eventual periodicity of each starting point and inclusion of the whole periodic fibre. Multiply by $k$, since $T$ bijects successive periodic fibres.

| $q$ | $P_3$ | $\Delta_3$ | $P_4$ | $\Delta_4$ | $P_5$ | $\Delta_5$ |
|---:|---:|---:|---:|---:|---:|---:|
|1|1|0|1|0|1|0|
|2|10|2|26|10|71|39|
|3|27|0|89|8|243|0|
|4|70|6|286|30|1346|322|
|5|125|0|625|0|3125|0|
|6|218|2|1334|38|7815|39|
|7|343|0|2401|0|16807|0|
|8|518|6|4186|90|35168|2400|

**N2.** The first failure of $P_d=q^d$ is at 2 in each degree. In degree 3 the sole multiple residue $(1,0,1)$ has three numerator vectors $(-3,0,1),(1,-2,1),(1,2,-1)$. The next three degree-3 totals at $9,10,11$ are $729,1002,1341$, so 11 is its first odd failure. In degree 5 an explicit odd failure is at 19. The distinct numerator vectors $(-5,-16,-6,16,-4)$ and $(-5,22,13,-3,-4)$ agree modulo 19 and both return after 18 steps.

## 3. N1. A prime-power collision exclusion

**Theorem.** For $(d,p)=(3,3),(4,5),(5,5)$ the periodic lifts over $p^e$ are in bijection with the residue vectors for every $e\ge0$. The bijection intertwines the two clocks. In particular the exact number returning at any positive age $n$ is
$$
 \prod_{j=1}^d \gcd(p^e,s_j),\qquad
 s_1,\ldots,s_d=\text{Smith invariants of }M^n-I .
$$
Indeed a diagonal congruence $s_j x=0$ has precisely that many solutions and unimodular transformations preserve cardinality. Exact least periods follow by subtracting counts for proper divisors.

**Base and carry data.** The count at 1 is one. The nonzero residues at $p$ decompose as below. All have one periodic lift by §2. The last column specifies the first column of $W=(M^k-I)/p\bmod p$, which determines the full matrix since column $j+1$ is $M^j$ applied to the first. The ranks checked by elimination are $d$.

| $d,p$ | nonzero cycles | length $k$ | first column |
|---|---:|---:|---|
|3, 3|2|13|1, 0, 0|
|4, 5|2|312|3, 0, 1, 0|
|5, 5|4|781|2, 4, 1, 4, 3|

This explains the base zero at $d=4,q=5$ directly. The stable lift count is one at zero and one over a representative of each of the two cycles, giving $1+312+312=625$. It is important to check the stable lifts. Residue cycle lengths alone do not imply uniqueness.

**Reduction to simultaneous pairs.** If uniqueness fails, take the least failing exponent $e\ge2$. There are two distinct periodic points over a common residue $v\bmod p^e$. Their common reduction $\bar v\bmod p$ is nonzero, since otherwise both points belong to the previous lattice with equal residue there. For odd $p$, binomial expansion gives
$$
 M^{k p^{e-2}}\equiv I+p^{e-1}W\pmod {p^e}.
$$
In fact raising $I+p^s U$ to the $p$-th power gives $I+p^{s+1}U$ modulo $p^{s+2}$ for $s\ge1$, by divisibility of the intermediate binomial coefficients and $sp\ge s+2$.

Apply the indicated iterate zero through $p-1$ times to both points. The resulting $p$ pairs have respective residues
$$
 v+i p^{e-1}u,\qquad u=W\bar v\ne0,\quad i\in\mathbb F_p.
$$
All $2p$ points are distinct. Within pairs the differences are integral, and between pairs $i,j$ the differences (second pair minus first) belong to $p^{-1}R$ with numerator residue $(j-i)u$. The points are periodic, so all their simultaneous forward images retain these properties with direction $M^t u$ after $t$ steps. Relabeling by nonzero scalar multiples of the pair indices also multiplies the direction by any nonzero scalar. The verifier checks that the scalar multiples of the forward orbits of the following representatives cover **all** nonzero vectors. Invertibility therefore lets every hypothetical collision reach one of the listed directions.

**Finite exclusion.** Work in numerator units of denominator $p$. Let $H$ be $p$ times the positive integral gaps, and $U_v$ the allowed signed numerator gaps over $v\ne0$ from §2. Their total positive counts $|H|+\frac12\sum_{v\ne0}|U_v|$ are 122, 6,975 and 87,887 respectively. Negation gives the opposite section. For a chosen direction $u$, cyclically relabel so the least point occurs in pair 0. Translate this point to zero and sort within each pair. Differences determine all data used below. Translation need not commute with $T$.

Start with $(0,h)$, $h\in H$. At stage $i>0$ append $(z,z+h)$ with $z>0$, $h\in H$, both entries in $U_{iu}$. For every earlier entry $x$ of pair $j$, require both differences from $x$ to be in $U_{(i-j)u}$. This is an exhaustive necessary test on every pair of points. The widths after each appended pair, including the starting pair, are as follows.

| $d$ | direction $u$ | successive widths | sizes after steps 1 onward |
|---|---|---|---|
|3|(1,0,0)|4, 6, 6|0|
|4|(1,0,0,0)|14, 145, 605, 1796, 5415|961, 70, 0|
|4|(4,1,0,0)|14, 126, 382, 657, 1119|170, 24, 15, 0|
|5|(0,2,0,4,4)|42, 361, 1294, 2774, 3440|4747, 4394, 5642, …, 8, 2, 0|

For clarity, the degree-5 sizes at steps $0,10,20,\ldots,130,131$ are
$$
 3440,541,108,48,207,157,177,22,80,12,38,16,27,2,0.
$$
The full list is printed. Here and throughout, an empty layer is an exclusion even if earlier layers contained unrealizable states.

**Transition justification.** Multiply each translated coordinate by $\beta$, obtaining numbers $r_j$ with minimum zero and maximum below $2p$. The unknown common translation before taking digits preserves their order. Either all digits agree (retain $r$ if its span is below $p$), or there is a cut at a value $t>0$, with a subtraction of $p$ exactly on $r_j\ge t$. For a cut, the unshifted maximum must be below $p$ and $\max r-t<p$. The new minimum before renormalizing is $\min(0,t-p)$. Subtract it, sort within pairs, keep only internal gaps in $H$, and cyclically move the pair containing zero to the front. These operations are exactly `advance`, with the code for $p$ equal to $pB$. Cross differences still lie in the appropriate sections by forward closure. In particular whenever two old entries straddle a cut their difference advances with a subtraction of the appropriate sign. The tests and normalization keep the span below $p$. No assumptions about the discarded common translation can exclude a true image.

Every true collection would survive at every step. All four searches become empty, a contradiction. This proves the theorem at **all** exponents, including the asserted return law.

## 4. N1. Arithmetic classification and the obstruction to an Ehrhart law

For a binary word $a=a_1\ldots a_n$ set $D_a(X)=\sum_{j=1}^n a_j X^{n-j}$. Call it allowed if its infinite repetition has no run of $d$ ones and is not a rotation of the infinite repetition of $1^{d-1}0$. Here $1^{d-1}$ denotes a string of ones.

**Digit lemma.** A periodic digit word is greedy on $[0,1)$ precisely when allowed. The associated point is $D_a(\beta)/(\beta^n-1)$. In any suffix the first $d$ digits cannot all be ones, since $\sum_{j=1}^d\beta^{-j}=1$. Conversely, partition a repeated suffix into blocks of $d$ digits. Each block contributes at most the value of $1^{d-1}0$ in its positions, and equality in the full sum requires equality block by block. The maximal geometric sum is $(1-\beta^{-d})/(1-\beta^{-d})=1$. The rotation exclusion makes all suffixes strictly below one. Shifting then gives the greedy recurrence and summing gives the formula.

**Divisibility form of the zero set.** For every pair of distinct allowed words $a,b$ of equal length $n$, put
$$
 J=M^n-I,\quad v_a=D_a(M)e_1,\qquad
 h(a)=\frac{|\det J|}{\gcd(|\det J|,(\operatorname{adj}J\,v_a)_1,\ldots,(\operatorname{adj}J\,v_a)_d)} .
$$
Here $e_1$ is the constant basis vector and $J$ is invertible over the rationals by the conjugate moduli. Retain $h(a)$ exactly when $J^{-1}(v_b-v_a)$ is integral. Write $\mathcal D_d$ for these retained positive integers. Then
$$
 \boxed{\Delta_d(q)=0\quad\Longleftrightarrow\quad
              \text{no }h\in\mathcal D_d\text{ divides }q.}
$$
For a finite test at $q$ one may limit $n$ to $H(H-1)q^d$ with the three $H$'s from §1, or use the smaller graph criterion there. Indeed the adjugate gives exactly the least denominator in the power basis. An integral difference is precisely equal residue once the points are in $L_q$. Distinct allowed words of the same length give distinct points by deterministic greedy coding. Conversely an ordered colliding pair returns inside a set of at most $H(H-1)q^d$ ordered pairs by periodicity, yielding such words. In particular positive defect persists at all multiples.

**Collisions coprime to any prescribed modulus.** In each degree put $g=2\beta-\beta^2$. The following pairs are loops. Start with $g$, and for corresponding digits $i,j$ of the two words replace the gap by $\beta g+i-j$ at each step. Reduction modulo $f$ returns exactly the original gap.

| $d$ | length | first word | second word |
|---|---:|---|---|
|3|6|010010|100100|
|3|17|01101011010010010|10110100101100100|
|4|8|10100010|11000100|
|4|11|01110101010|10011011100|
|5|10|1101000010|1110000100|
|5|17|10110111001000010|11001000110110100|

The program checks each identity, the terminal zeros, the absence of $d$ consecutive ones, the divisibility of both digit sums by $d-1$, and a proportion of ones strictly less than $(d-1)/d$. These properties persist under arbitrary concatenation of the two loops for that degree. Hence both resulting words are allowed and their periodic points differ by $g\ne0$, since the loop equation is $(\beta^n-1)g=D_b(\beta)-D_a(\beta)$.

Fix any modulus $L\ge1$. In the finite ring $R/LR$, the affine permutation $x\mapsto1+\beta x$ has some order $t$. For $n\equiv1\pmod t$, its $n$-th iterate at zero gives
$$
 S_n=1+\beta+\cdots+\beta^{n-1}\equiv1\pmod{LR}.
$$
The two loop lengths are coprime in each degree. All sufficiently large $n$ are nonnegative combinations, since multiples of one length cover every residue modulo the other using bounded multipliers. Choose such an $n\equiv1\pmod t$. Evaluation at 1 gives $R/(\beta-1)R\cong\mathbb Z/(d-1)\mathbb Z$, so the digit sums give $D_a(\beta),D_b(\beta)\in(\beta-1)R$. Dividing by $\beta^n-1=(\beta-1)S_n$ therefore puts both points in $S_n^{-1}R$. Multiplication by $S_n$ has integer determinant of absolute value $Q$ coprime to $L$, since its matrix is the identity modulo $L$. Its adjugate puts both points in $L_Q$. This gives a denominator with positive defect coprime to every prescribed modulus.

**N2.** If the zero set were eventually periodic with period $L$, some residue class would contain infinitely many zeros by §3. The multiples of the resulting $Q$ hit that class arbitrarily far out, all with positive defect. This is impossible. An eventual quasi-polynomial has an eventually periodic zero set because a nonzero polynomial has finitely many zeros on its progression. This refutes every proposed eventual Ehrhart, linear, quadratic or periodic law for the defect, and also an eventual quasi-polynomial for $P_d$ by subtracting $q^d$. It refutes such a universal law for Pisot units as well.

## 5. Carry ranks, prime powers and actual returns

### N0. The exponent and the algebraic test

For an integral matrix invertible modulo $p$, take its **matrix order** $n=\pi(p)$ over $\mathbb F_p$ and let $W=(M^n-I)/p\bmod p$, $r=\operatorname{rank} W$. A vector modulo $p^2$ returns at age $n$ iff its reduction belongs to $\ker W$. There are $p^{d-r}$ reductions and $p^d$ lifts per reduction. Thus
$$
 \boxed{\#\operatorname{Fix}_{p^2}(M^n)=p^{2d-r}.}
$$
The dimension being counted is the vector dimension. Counting arbitrary matrices would be a different problem. The order upstairs is $n$ for rank zero and $pn$ otherwise, since $(I+pW)^j\equiv I+jpW\pmod{p^2}$. More generally if the Smith entries of $M^n-I$ are $s_i$, the count modulo $p^e$ is $p^{\sum_i\min(e,v_p(s_i))}$, with infinite valuation for zero. For odd $p$, §3's binomial argument gives $p^{ed-r}$ at age $np^{e-2}$ for $e\ge2$. This last shortcut fails at 2 already for the one-dimensional matrix $(-1)$. Its order modulo 2 is 1 and its first carry rank is 1, but its square fixes all eight residues modulo 8.

For a companion matrix with monic polynomial $f$, define $w$ by taking the degree-below-$d$ remainder of $X^n-1$ modulo $f$ over the integers, dividing its coefficients by $p$, then reducing modulo $p$. The first column is its coefficient vector. Equivalently multiply by $w$ in $\mathbb F_p[X]/(\bar f)$. Consequently
$$
 \boxed{r=d-\deg\gcd(w,\bar f).}
$$
Indeed the kernel consists of multiples of $\bar f/\gcd(w,\bar f)$ modulo $\bar f$. This includes repeated factors. One may use any order multiple $n h$ with $p\nmid h$, as it scales the carry by $h$. For determinant one, expanding $\det(I+pW)$ modulo $p^2$ gives $\operatorname{tr} W=0$ in the residue field.

### N1. Tribonacci criterion and full census

The cubic discriminant is $-44$ by the discriminant formula. For $p\ne2,11$, the factors are distinct. The following table specifies which exponent to use to form the carry polynomial and how to test deficiency. In each unramified row the exponent is a multiple of the order and is prime to $p$.

| factor degrees | exponent | rank criterion | primes through 2000 |
|---|---:|---|---:|
|3|$p^2+p+1$|rank 0 if the entire carry vanishes, otherwise 3|98|
|1, 2|$p^2-1$|rank 0 for zero carry, rank 2 for a nonzero carry vanishing at the linear root, otherwise 3|157|
|1, 1, 1|$p-1$|rank 0 for zero carry, rank 2 for exactly one zero component, otherwise 3|46|
|triple at 2|4|rank 2|1|
|double and simple at 11|110|rank 1|1|

To justify the exponents, a root of degree $j$ in a finite field has multiplicative order dividing $p^j-1$. In the irreducible cubic its three Frobenius conjugates multiply to 1, giving the smaller exponent. The Chinese remainder decomposition makes multiplication componentwise. In the mixed case vanishing of the quadratic component alone would leave a nonzero trace from the linear component. In the split case two zero components force the third to vanish too. These arguments give the exact test, with the arithmetic modulo $p^2$ included. Splitting alone supplies the component structure.

At 2 the reduction is $(X-1)^3$, and at 11 it is $(X-7)^2(X-9)$. The nilpotent part adds a factor 4 at 2 and 11 at 11 to the necessary root order, since $(1+u)^{p^j}=1+u^{p^j}$ in characteristic $p$. At 11 the simple root has order 5 and 7 has order 10. Direct lifting gives

| $p$ | $\pi(p)$ | rows of $W$ | $r$ | fixed mod $p^2$ | $\pi(p^2)$ |
|---:|---:|---|---:|---:|---:|
|2|4|(0,1,0), (1,1,1), (1,0,1)|2|16|8|
|11|110|(10,4,6), (2,3,10), (4,6,9)|1|161051|1210|

For every prime in the table the script counts roots by substitution, starts with the displayed exponent bound, divides out prime factors whenever the reduced exponent still gives identity, and checks the final order and every remaining prime-factor removal. It exponentiates modulo $p^2$ by squaring and checks rank by elimination and polynomial gcd independently. **All 301 unramified primes tested have rank 3.** None of the 303 has rank zero. No assertion about absence beyond the bound is needed.

### N1. Complete rank rule for $X^2-mX+1$, $m\ge3$

Let $D=m^2-4$, $U_0=0,U_1=1,U_{j+2}=mU_{j+1}-U_j$. For odd unramified $p$, let $\chi=1$ when $D$ is a square modulo $p$ and $-1$ otherwise.

| condition | rank |
|---|---|
|odd, $p\nmid D$|0 if $U_{p-\chi}\equiv0\pmod{p^2}$, otherwise 2|
|$p\ge5$, $p\mid D$|1|
|$p=3$, $3\mid D$|0 if $m^2\equiv1\pmod9$, otherwise 1|
|$p=2$, $m\equiv0,1,2,3\pmod4$ respectively|2, 2, 1, 0|

**Proof.** In the split case the roots lie in the prime field. In the nonsplit case Frobenius interchanges the two inverse roots. Therefore the order divides $p-\chi$. A nonzero trace-zero carry is invertible, since in a field any nonzero element is invertible and in the split algebra the two components are negatives. The identity $M^j=U_j M-U_{j-1}I$ follows by induction. At the stated exponent the coefficient of $M$ in the carry vanishes exactly under the displayed congruence. A scalar carry of trace zero is zero for odd $p$.

For odd ramified $p$ calculate with denominators prime to $p$. Put $s=m/2$, $N=M-sI$, $N^2=\delta I$, $\delta=D/4$. Modulo $p$, $s=\pm1$ and $N$ is a nonzero square-zero matrix. The order is $p$ or $2p$ according to this sign. In $M^p$ the coefficient of $N$, divided by $p$, is
$$
 s^{p-1}+\sum_{3\le j<p,\ j\ \mathrm{odd}}
 \frac{\binom pj}{p}s^{p-j}\delta^{(j-1)/2}
 +\frac{\delta^{(p-1)/2}}p .
$$
Modulo $p$ this is 1 for $p\ge5$, and $1+D/12$ at 3. At 3 it vanishes exactly for $D\equiv6\pmod9$. Squaring when the order is $2p$ multiplies the reduced coefficient by a unit. The scalar part of the carry vanishes by trace zero since $\operatorname{tr}N=0$. Hence the only remaining ranks are 1 and 0 as given.

At 2 with even $m$ the order is 2 and $W=(m/2)M-I$ modulo 2. With odd $m$ the order is 3 and $M^3=(m^2-1)M-mI$, so only the scalar $-(m+1)/2$ survives in the carry. This proves the final line.

**N2.** Ramification does not by itself imply rank one in this family. At 3, $m=4,8$ have ranks 1, 0 respectively, and $m=3,9$ both have the same irreducible reduction with ranks 2, 0. The verifier checks the rule on $3\le m\le40$ at all primes through 100. For comparison, in the supplied norm-negative examples the last column of the companion is $(1,m)$. The program rechecks rank zero and respective orders $28,30,484$ for $(2,13),(2,31),(3,241)$.

**N0. Norm-negative comparison.** For $X^2-mX-1$, odd unramified primes again give rank zero or two. The determinant forces the order to be even at odd primes, so the trace argument applies. An odd ramified prime divides $m^2+4$ and cannot be 3. Write $s=m/2$ and $N=M-sI$ as above, now with $\delta=(m^2+4)/4$. Modulo the prime the repeated root satisfies $s^2=-1$, hence has order 4, and the matrix has order $4p$. The same binomial coefficient calculation gives 1 for the coefficient of $N$ in $M^p$ divided by $p$, modulo $p$. Taking the fourth power multiplies this by a unit, so the carry has rank one. At 2 with even $m$ the carry is $(m/2)M$, and with odd $m$ it is $M+((m-1)/2)I$ because $m^2\equiv1\pmod8$. The latter is invertible since the polynomial is irreducible modulo 2. This recovers the supplied rank-one criterion. The program tests it through $m=20$ and primes through 50.

### N0. Why the norm-positive clock adds one actual state

For completeness let $\alpha=1/\beta=m-\beta$, $g=1-\alpha$. In a periodic digit string two occurrences of $m-1$ must have a digit below $m-2$ between them. After a top digit the state is below $g$, and any following digit $m-2$ preserves this strict inequality since $\beta g-(m-2)=g$. A top digit there is impossible.

The conjugate of a periodic point is minus the sum of past digits with successive weights $1,\alpha,\alpha^2,\ldots$, by backward substitution. Compare with constant digits $m-2$. Reading into the past, every surplus 1 except possibly the first can be matched with a distinct earlier, more heavily weighted deficit. Thus the absolute value is at most $(m-2)/(1-\alpha)+1=\beta$. The conjugate lies in $[-\beta,0]$. For an integral positive difference $z=s+t\beta<1$, this gives $|t|<(1+\beta)/(\beta-\alpha)<2$, the last inequality using $\beta\ge(3+\sqrt5)/2$. Thus $z=\alpha$ or $g$. Gap $\alpha$ merges in one step since $\beta\alpha=1$. Gap $g$ must advance to $g$ or $-\alpha$, as $\beta g=m-1-\alpha$. Only $g$ can persist. The smaller point then always lies below $\alpha$, so every digit is zero and that point is 0. Both 0 and $g$ are fixed and integral. Thus exactly one extra lift occurs at zero, giving $q^2+1$ states and the Smith return count plus one at every age. In particular the carry count for actual returns modulo $p^2$ is $p^{4-r}+1$.

## 6. Rational nonintegral greedy maps

### N1. Word theorem and the missing factor

Take coprime integers $a>b\ge2$. Let $D_k=a^k-b^k$. For a digit string $d_0,\ldots,d_{k-1}$ with $0\le d_i\le\lfloor a/b\rfloor$, define cyclically
$$
 N_i=b\sum_{j=0}^{k-1} d_{i+j\bmod k}\,a^{k-1-j}b^j .
$$
Then the string is the greedy itinerary of a point fixed by $T^k$ iff $0\le N_i<D_k$ for every rotation. Its states are exactly $x_i=N_i/D_k$, and its least period is the least rotational period of the string. Cycles identify strings modulo rotation.

Indeed, iterating $b x_{i+1}=a x_i-bd_i$ gives $D_k x_i=N_i$ on return. Conversely the cyclic sums give $aN_i-bN_{i+1}=bD_k d_i$. The interval test gives precisely the required floors. It also proves uniqueness, and shifting a word shifts its point, proving the least-period assertion. In particular every periodic point is rational.

**N2.** Omitting the outer $b$ already fails for $a/b=5/2$, $k=1$, digit 1. The fixed point is $2/3$, not the proposed $1/3$.

### N1. Denominator dichotomy and classification of every denominator

For $x=r/q$ in lowest terms, $0\le r<q$, write $q'$ for the next reduced denominator. Subtracting an integer preserves the denominator. Coprimality gives
$$
 \boxed{q'=\frac q{\gcd(q,a)}\,\frac b{\gcd(r,b)}.}
$$
In fact $\gcd(ar,bq)=\gcd(a,q)\gcd(r,b)$, since primes in the two factors are disjoint. With $v_\ell(0)=+\infty$ this yields

* For $\ell\mid a$, the exponent drops by $v_\ell(a)$ down to a floor of zero.
* For $\ell\nmid ab$, it is unchanged.
* For $\ell\mid b$, it increases by $\max(0,v_\ell(b)-v_\ell(r))$. Once positive, the exponent increases by exactly $v_\ell(b)$ at every further step, since the current numerator is then an $\ell$-unit.

Thus every $q>1$ dividing $b$, and more generally every $q$ sharing a prime with $b$, forces unbounded growth. An initially coprime denominator can acquire such a prime as soon as the current numerator fails divisibility by $b$. If this never occurs, the denominator only loses factors of $a$ and eventually stabilizes. Only finitely many states then remain, so the orbit is eventually periodic. Conversely any such acquisition precludes eventual periodicity. The test terminates for each input by following states until repetition or acquisition, since before acquisition the denominators divide the initial denominator.

**Exact denominator test.** Denominator 1 gives 0. For $q>1$, periodicity forces $\gcd(q,ab)=1$, by either the valuation law or $q\mid D_k$. Under this condition let $c=ab^{-1}\bmod q$, $h=\operatorname{ord}_q(c)$, and $[\cdot]_q$ denote the least nonnegative residue. The complete list of periodic numerators is
$$
 \boxed{\{r:1\le r<q,\ \gcd(r,q)=1,\quad
 b\mid[c^j r]_q\text{ for every }0\le j<h\}.}
$$
Thus $q$ occurs iff this finite set is nonempty. Equivalently some coset of $\langle c\rangle$ among the units has every least representative divisible by $b$. Each such coset is one cycle of **least** length $h$. Indeed a safe step requires $b\mid r$, after which the new numerator is $[a(r/b)]_q=[cr]_q$. All safe steps around the coset suffice, and a unit numerator returns exactly when $c^j=1$. This proves necessity and sufficiency, including the complete denominator obstruction.

**N2.** For $3/2$, $q=5$ divides $3^2-2^2$, but $c=-1$ modulo 5, and $r,5-r$ cannot both be even. Coprimality, even together with divisibility, is insufficient. A prime outside $a$ need not force growth either, as every positive periodic example below shows.

### N1. Exact classification for $3722/2705$

Here $b=5\cdot541$ with 541 prime, $a$ is even and $\gcd(a,b)=1$. Starting at $1/2$ gives $1861/2705$ after one step. Both primes have entered, and no other factors remain. The valuation law gives denominator $2705^n$ for every $n\ge1$.

Write $\lambda=a/b$. A positive binary period-$k$ orbit has a 1. Rotate it to start with a 1. Its value is at least $\lambda^{k-1}/(\lambda^k-1)$ by the word theorem, so $\lambda^{k-1}(\lambda-1)>1$ is necessary. The exact signs at $k=4,5$ are
$$
 a^3(a-b)-b^4=-1100379110809,\qquad
 a^4(a-b)-b^5=50353404332654527 .
$$
The expression in $\lambda$ increases with $k$. Hence 1 through 4 are excluded. A single 1 suffices at every $k\ge5$, since placing it first maximizes the cyclic numerator and passes the same strict bound. Such a word is primitive. For $k\le6$ two or more ones force a cyclic spacing at most 3, so the suffix starting at the earlier one has value at least $\lambda^{-1}+\lambda^{-4}>1$ by the first sign above. This proves uniqueness up to rotation.

| $k$ | points fixed by $T^k$ | cycles of least period $k$ | digits from least point |
|---:|---:|---:|---|
|1|1|1|0|
|2|1|0|-|
|3|1|0|-|
|4|1|0|-|
|5|6|1|00001|
|6|7|1|000001|

The complete positive cycles in increasing time order from the minimum have
$$
 x_j=\frac{a^j b^{k-j}}{a^k-b^k},\qquad 0\le j<k .
$$
These fractions are reduced by coprimality. For $k=5$ the common denominator is 569479361199149007 and for $k=6$ it is 2266886768994479219679. The verifier enumerates every binary word of each length, uses exact floors, and prints every reduced numerator. Thus 5 is the **strictly minimal positive period**.

## 7. Reproduction

The program is `verify_higher_clocks.py`. The single embedded listing below is byte-identical to that file. It uses only integer arithmetic and `Fraction`. As a cross-check the program constructs $V_q$ independently for $d=3, q\le4$, $d=4,q\le2$ and $d=5,q=1$. It deletes vertices of zero indegree repeatedly, computing the determinant degree by the cycle factorization. On these graphs with unique lifts it also compares residue and point returns at ages 1 through 8. Finite searches establish the numerical input to the arguments, including the last nonempty layer of the collision exclusion. They do not extrapolate a prime census or a list of small denominators to infinity.

### verify_higher_clocks.py

```python
"""verify_higher_clocks.py: exact certificates."""
from fractions import Fraction


def check(test, detail):
    if not test:
        raise RuntimeError(detail)


def power(a, n):
    z = 1
    while n:
        if n & 1:
            z *= a
        a *= a
        n //= 2
    return z


def gcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)


def grid(ranges):
    if not ranges:
        yield ()
        return
    for x in grid(ranges[:-1]):
        for a in ranges[-1]:
            yield x + (a,)


def mul(x):
    return (x[-1],) + tuple(t + x[-1] for t in x[:-1])


def mod(x, q):
    return tuple(t % q for t in x)


def scale(x, p):
    return tuple(t * p for t in x)


def shift(x, k):
    return (x[0] + k,) + x[1:]


def cycles(d, q):
    seen = set()
    for u in grid([range(q)] * d):
        if u in seen:
            continue
        v, k = u, 0
        while v not in seen:
            seen.add(v)
            v = mod(mul(v), q)
            k += 1
        check(v == u, 'permutation')
        yield u, k
    check(len(seen) == power(q, d), 'coverage')


B = 1 << 512


def isolate(d):
    def f(x):
        return (2 * B - x) * power(x, d) - power(B, d+1)
    l, h = B, 2 * B
    while h - l > 1:
        m = (l + h) // 2
        if f(m) > 0:
            l = m
        else:
            h = m
    check(f(l) > 0 > f(h), 'root')
    w = [B] + [power(l, i) // power(B, i-1) for i in range(1, d)]
    for i in range(1, d):
        check(power(h, i) < (w[i]+64)*power(B, i-1), 'root precision')
    check(B > power(5000000, 4)*1000000000, 'norm separation')
    return w


def contraction(w):
    # Scaled interval columns of A^n. Each pair encloses B times an entry.
    m = len(w)-1
    cols = [[(B*int(i == j),)*2 for i in range(m)] for j in range(m)]
    total = [0]*m
    for _ in range(100):
        total = [s + max(-l, h) for s, (l, h) in zip(total, cols[0])]
        new = []
        for c in cols:
            a, b = c[-1]
            for (l, h), t in zip(c, w[1:]):
                vals = (l*t, h*t, l*(t+64), h*(t+64))
                a -= -(-max(vals)//B)
                b -= min(vals)//B
            new.append([(a, b)] + [(l+c[-1][0], h+c[-1][1]) for l, h in c[:-1]])
        cols = new
    r = max(sum(max(-l, h) for l, h in row) for row in zip(*cols))
    check(r < B and max(total) < 8*(B-r), 'contraction bound')
    return [100000*t//B+1 for t in total], 100000*r//B+1


def value(x, w):
    if max(map(abs, x)) > 10000:
        raise RuntimeError('coefficient bound')
    return sum(i*j for i, j in zip(x, w))


def seeds(u, p, w):
    ranges = [range(a-8*p+(p if not a else 0), 8*p, p) for a in u[1:]]
    for tail in grid(ranges):
        x = (u[0],)+tail
        v = value(x, w)
        k, r = divmod(v, p*B)
        if r:
            yield shift(x, -k*p)
            yield shift(x, -(k+1)*p)


def children(x, p, w):
    y = mul(x)
    v = value(y, w)
    if abs(v) < p*B:
        yield y
    if abs(v) != p*B:
        yield shift(y, -p if v > 0 else p)


def tube(u, p, k, w):
    # One seed section, then k steps per return.
    S = set(seeds(u, p, w))
    while True:
        T = S
        for _ in range(k):
            T = {y for x in T for y in children(x, p, w)}
        if T == S:
            return S
        S = T


def integral(d, w):
    S = tube((0,)*d, 1, 1, w)
    while True:
        T = {x for x in S if any(y in S for y in children(x, 1, w))}
        if S == T:
            return S
        S = T


def counts(d, w, gaps, q):
    def step(x):
        y = mul(x)
        v = value(y, w)
        check(0 <= v < 2*q*B, 'state')
        return shift(y, -q) if v >= q*B else y

    hist = {}
    for u, k in cycles(d, q):
        # Find a periodic base point over this representative.
        x = shift(u, -(value(u, w)//(q*B))*q)
        seen = set()
        while x not in seen:
            seen.add(x)
            for _ in range(k):
                x = step(x)
        S = {x}
        for g in gaps:
            y = tuple(a+q*b for a, b in zip(x, g))
            if 0 <= value(y, w) < q*B:
                S.add(y)
        # Any periodic point in the fibre has its entire return orbit in S.
        while True:
            T = S
            for _ in range(k):
                T = {step(y) for y in T}
            if T == S:
                break
            S = T
        check(bool(S), 'empty fibre')
        hist[len(S)] = hist.get(len(S), 0) + k
        if d == 3 and q == 2 and len(S) > 1:
            check((u, k, sorted(S)) == ((1, 0, 1), 1,
                  [(-3, 0, 1), (1, -2, 1), (1, 2, -1)]), 'triple')
    check(sum(hist.values()) == power(q, d), 'residue counts')
    return sum(i*j for i, j in hist.items()), sorted(hist.items())


def build_gaps(d, p, w, G, reps):
    U, mv = {}, {0: 0}
    H = {p*value(x, w) for x in G if value(x, w) > 0}
    for x in G:
        mv[p*value(x, w)] = p*value(mul(x), w)
    for u, k in reps:
        if u in U:
            continue
        S = tube(u, p, k, w)
        for _ in range(k):
            R = set()
            for x in S:
                v, z = value(x, w), value(mul(x), w)
                R.add(v)
                mv[v], mv[-v] = z, -z
            if u in U:
                check(U[u] == R, 'overlap')
            U[u] = R
            U[mod(scale(u, -1), p)] = {-i for i in R}
            S = {y for x in S for y in children(x, p, w)}
            u = mod(mul(u), p)
    check(all(mv.get(-x) == -v for x, v in mv.items()), 'signed table')
    check(len(U) == power(p, d)-1, 'all directions')
    # Check closure, including the wraparound section for every direction.
    for u, R in U.items():
        V = U[mod(mul(u), p)]
        for x in R:
            z = mv[x]
            check((abs(z) >= p*B or z in V) and
                  z-(p*B if z > 0 else -p*B) in V, 'gap closure')
    return U, H, mv


def configurations(U, H, u, p):
    # The globally least point is zero after translation; its pair is first.
    V = [None]+[U[mod(scale(u, i), p)] for i in range(1, p)]
    S = {(0, h) for h in H}
    widths = [len(S)]
    for i in range(1, p):
        choices = [(z, z+h) for z in V[i] if z > 0 for h in H if z+h in V[i]]
        good = {}
        for j in range(2*i):
            D = V[i-j//2]
            for x in {s[j] for s in S}:
                good[j, x] = {t for t in choices if t[0]-x in D and t[1]-x in D}
        S = {s+t for s in S for t in set.intersection(
            *(good[j, x] for j, x in enumerate(s)))}
        widths.append(len(S))
    return S, widths


def advance(S, H, mv, P):
    T = set()
    for s in S:
        r = tuple(mv[x] for x in s)
        a = sorted(r)
        # Either no cut, or threshold t with r >= t shifted by -P.
        for i, t in enumerate(a):
            if i == 0:
                if a[-1] >= P:
                    continue
                y = r
            else:
                if a[i-1] >= P or a[-1]-t >= P or t <= a[i-1]:
                    continue
                base = min(t, P)
                y = tuple(x-base if x >= t else x+P-base for x in r)
            z = []
            for j in range(0, len(y), 2):
                b, c = y[j], y[j+1]
                if abs(c-b) not in H:
                    break
                z.extend((b, c) if b < c else (c, b))
            else:
                j = z.index(0)
                T.add(tuple(z[j:]+z[:j]))
    return T


def identity(d):
    return tuple(tuple(int(i == j) for j in range(d)) for i in range(d))


def companion(c):
    return tuple(row[1:] + (a,) for row, a in zip(identity(len(c)), c))


def product(A, C, q):
    cols = list(zip(*C))
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) % q
                       for col in cols) for row in A)


def mp(A, n, q):
    Z = identity(len(A))
    while n:
        if n & 1:
            Z = product(Z, A, q)
        A = product(A, A, q)
        n //= 2
    return Z


def rank(A, p):
    rows = [list(row) for row in A]
    r = 0
    for col in range(len(A)):
        for j in range(r, len(A)):
            if rows[j][col] % p:
                rows[r], rows[j] = rows[j], rows[r]
                a = rows[r][col]
                for i in range(r+1, len(A)):
                    b = rows[i][col]
                    rows[i] = [(a*y-b*x) % p for x, y in zip(rows[r], rows[i])]
                r += 1
                break
    return r


def carry(A, n, p):
    Z = mp(A, n, p*p)
    I = identity(len(A))
    check(tuple(mod(row, p) for row in Z) == I, 'order bound')
    W = tuple(tuple((v-e)//p % p for v, e in zip(row, eye))
              for row, eye in zip(Z, I))
    return W, rank(W, p)


def factors(n):
    t = 2
    while t*t <= n:
        if n % t == 0:
            yield t
            while n % t == 0:
                n //= t
        t += 1
    if n > 1:
        yield n


def order(A, bound, p):
    I = identity(len(A))
    n = bound
    for t in factors(bound):
        while n % t == 0 and mp(A, n//t, p) == I:
            n //= t
    check(all(mp(A, n//t, p) != I for t in factors(n)), 'minimality')
    return n


def prime(p):
    return p >= 2 and next(factors(p)) == p


def census():
    # Cubic discriminant for x^3 + a x^2 + b x + c.
    a, b, c = -1, -1, -1
    check(a*a*b*b-4*b*b*b-4*a*a*a*c-27*c*c+18*a*b*c == -44, 'disc')
    A = companion((1, 1, 1))
    stats = {}
    exceptions = {}
    for p in range(2, 2001):
        if not prime(p):
            continue
        roots = [i for i in range(p) if (((i-1)*i-1)*i-1) % p == 0]
        case = 'ram' if 44 % p == 0 else len(roots)
        bound = {'ram': 4 if p == 2 else 110, 0: p*p+p+1, 1: p*p-1, 3: p-1}[case]
        n = order(A, bound, p)
        W, r = carry(A, n, p)
        check(sum(W[i][i] for i in range(3)) % p == 0, 'trace')
        check((mp(A, n, p*p) == identity(3)) == (r == 0), 'lift')
        c = tuple(row[0] for row in W)
        check(gcd_degree((-1, -1, -1, 1), c, p) == 3-r, 'gcd')
        if r < 3:
            check(mp(A, p*n, p*p) == identity(3), 'lifted order')
            exceptions[p] = n, r, c
            print('deficient', p, roots, n, W, r, power(p, 6-r))
        key = (str(case), r)
        stats[key] = stats.get(key, 0)+1
    check(stats == {('0', 3): 98, ('1', 3): 157, ('3', 3): 46,
                    ('ram', 1): 1, ('ram', 2): 1}, 'census')
    check(exceptions == {2: (4, 2, (0, 1, 1)), 11: (110, 1, (10, 2, 4))},
          'exceptions')
    print('census', sum(stats.values()), sorted(stats.items()))


def orbit(a, b, digits):
    k = len(digits)
    N = 0
    for i, v in enumerate(digits):
        N = N*a + v*power(b, i+1)
    D = power(a, k) - power(b, k)
    x = Fraction(N, D)
    out = []
    for v in digits:
        if not 0 <= x < 1:
            return ()
        out.append(x)
        z = x * Fraction(a, b)
        if z.numerator//z.denominator != v:
            return ()
        x = z-v
    check(x == out[0], 'word closure')
    return tuple(out)


def rational():
    a, b = 3722, 2705
    check(gcd(a, b) == 1 and b == 5*541 and prime(541), 'ratio')
    x, den = Fraction(1, 2), 1
    for _ in range(100):
        x = Fraction(a, b)*x
        x -= x.numerator//x.denominator
        den *= b
        check(x.denominator == den, 'escape')
    check([power(a, i)*(a-b)-power(b, i+1) for i in (3, 4)] ==
          [-1100379110809, 50353404332654527], 'minimality')
    for k in range(1, 7):
        total, primitive = 0, []
        for w in grid([range(2)]*k):
            x = orbit(a, b, w)
            if x:
                total += 1
                if len(set(x)) == k and x[0] == min(x):
                    primitive.append((''.join(map(str, w)), x))
        expected = ['0'] if k == 1 else ['0'*(k-1)+'1'] if k >= 5 else []
        check([z[0] for z in primitive] == expected and
              total == (1 if k < 5 else k+1), 'enumeration')
        for word, orbit_points in primitive:
            D = power(a, k)-power(b, k)
            if k > 1:
                check(all(x.denominator == D and x.numerator ==
                          power(a, j)*power(b, k-j) for j, x in enumerate(orbit_points)),
                      'rational certificate')
            print('primitive', word, orbit_points[0].denominator,
                  [x.numerator for x in orbit_points])
        print('fixed', k, total)
    check(gcd(3*2, 5) == 1 and all(any((r*t % 5) % 2 for t in (1, 4))
          for r in range(1, 5)), '3/2 denominator 5 obstruction')
    for a, b in ((3, 2), (7, 3), (3722, 2705)):
        for q in range(2, 60):
            for r in range(1, q):
                if gcd(r, q) != 1:
                    continue
                z = Fraction(a*r, b*q)
                check(z.denominator == (q//gcd(a, q))*(b//gcd(r, b)), 'denominator')
                if gcd(a*b, q) == 1:
                    inv = next(i for i in range(1, q) if b*i % q == 1)
                    t, x = r, Fraction(r, q)
                    for _ in range(q):
                        y = x*Fraction(a, b)
                        x = y - y.numerator//y.denominator
                        if t % b:
                            check(gcd(x.denominator, b) > 1, 'failure')
                            break
                        t = t*a*inv % q
                        check(x == Fraction(t, q), 'residue action')
                        if t == r:
                            break
                    else:
                        raise RuntimeError('residue order')


def gcd_degree(f, g, p):
    def trim(x):
        while x and not x[-1]:
            x.pop()
        return x
    x, y = trim(list(mod(f, p))), trim(list(mod(g, p)))
    while y:
        while len(x) >= len(y):
            x = trim([(y[-1]*a-x[-1]*b) % p for a, b in
                      zip(x, [0]*(len(x)-len(y))+y)])
        x, y = y, x
    return len(x)-1


def metallic():
    for p in range(2, 101):
        if not prime(p):
            continue
        for m in range(3, 41):
            A = companion((-1, m))
            n = order(A, p*(p-1)*(p+1), p)
            W, r = carry(A, n, p)
            D = m*m-4
            if p == 2:
                expected = [2, 2, 1, 0][m % 4]
            elif D % p == 0:
                expected = int(p != 3 or m*m % 9 != 1)
            else:
                e = p-1 if any((i*i-D) % p == 0 for i in range(p)) else p+1
                a, b = 0, 1
                for _ in range(e):
                    a, b = b, (m*b-a) % (p*p)
                expected = 2*int(a != 0)
            check(r == expected, ('metallic', m, p, n, W))
    for m in range(1, 21):
        A = companion((1, m))
        for p in range(2, 51):
            if not prime(p):
                continue
            n = order(A, p*(p-1)*(p+1), p)
            check((carry(A, n, p)[1] == 1) == (p != 2 and (m*m+4) % p == 0),
                  'minus rank one')
    for m, p, n in ((2, 13, 28), (2, 31, 30), (3, 241, 484)):
        A = companion((1, m))
        check(order(A, n, p) == n and carry(A, n, p)[1] == 0, 'minus unit')
    for m, p, n, r in ((4,3,6,1), (8,3,3,0), (3,3,4,2), (9,3,4,0)):
        A = companion((-1, m))
        check(order(A, n, p) == n and carry(A, n, p)[1] == r, 'examples')
    print('metallic ranks checked, 3 <= m <= 40 and primes <= 100; minus witnesses OK')


LOOPS = {
    3: [('010010', '100100'), ('01101011010010010', '10110100101100100')],
    4: [('10100010', '11000100'), ('01110101010', '10011011100')],
    5: [('1101000010', '1110000100'), ('10110111001000010', '11001000110110100')]
}


def words(d):
    g = (0, 2, -1)+(0,)*(d-3)
    for a, b in LOOPS[d]:
        check(len(a) == len(b) and set(a+b) == {'0', '1'}, 'word alphabet')
        for s in (a, b):
            check(s[-1] == '0' and '1'*d not in s and
                  s.count('1') % (d-1) == 0 and
                  d*s.count('1') < (d-1)*len(s), 'loop digits')
        h = g
        for i, j in zip(a, b):
            h = shift(mul(h), int(i)-int(j))
        check(h == g, 'loop closure')
    check(gcd(*(len(a) for a, b in LOOPS[d])) == 1, 'coprime lengths')


DATA = {
    3: (3, 13, (1, 0, 0), [1, 10, 27, 70, 125, 218, 343, 518, 729, 1002, 1341],
        [1, 4, 2], 122, [((1, 0, 0), [4, 6, 6], [0])]),
    4: (5, 312, (3, 0, 1, 0), [1, 26, 89, 286, 625, 1334, 2401, 4186],
        [1, 14, 30, 19, 6, 1], 6975,
        [((1, 0, 0, 0), [14, 145, 605, 1796, 5415], [961, 70, 0]),
         ((4, 1, 0, 0), [14, 126, 382, 657, 1119], [170, 24, 15, 0])]),
    5: (5, 781, (2, 4, 1, 4, 3), [1, 71, 243, 1346, 3125, 7815, 16807, 35168],
        [1, 42, 264, 590, 674, 502, 260, 92, 20, 2], 87887,
        [((0, 2, 0, 4, 4), [42, 361, 1294, 2774, 3440], None)])
}


def certify(d):
    p, k, col, numbers, shapes, ng, tests = DATA[d]
    w = isolate(d)
    G = integral(d, w)
    H = {value(x, w) for x in G if value(x, w) > 0}
    check(G == {scale(x, -1) for x in G}, 'symmetry')
    if d == 3:
        check({x for x in G if value(x, w) > 0} ==
              {(2,-1,0), (1,-2,1), (2,1,-1), (0,2,-1)}, 'four gaps')
    C = [()]
    for count in shapes:
        check(len(C) == count, 'shape counts')
        C = [s+(x,) for s in C for x in H if all(x-y in H for y in s)]
    check(not C, 'shape cutoff')
    print('degree', d, 'bounds', contraction(w), 'shapes', shapes)
    words(d)
    if d == 5:
        pair = [(-5, -16, -6, 16, -4), (-5, 22, 13, -3, -4)]
        check(mod(pair[0], 19) == mod(pair[1], 19) and pair[0] != pair[1], 'odd pair')
        for x in pair:
            y = x
            for _ in range(18):
                check(0 <= value(y, w) < 19*B, 'odd pair interval')
                y = mul(y)
                if value(y, w) >= 19*B:
                    y = shift(y, -19)
            check(x == y, 'odd return')
    for q, target in enumerate(numbers, 1):
        n, hist = counts(d, w, G, q)
        check(n == target, ('count', d, q, n))
        print('q, total, defect, histogram', q, n, n-power(q, d), hist)
    reps = list(cycles(d, p))[1:]
    check(all(t == k for u, t in reps), 'lengths')
    W, r = carry(companion((1,)*d), k, p)
    check(r == d and tuple(row[0] for row in W) == col, 'lift rank')
    print('prime', p, 'nonzero cycles', len(reps), 'length', k, 'W', W)
    covered = set()
    for u, widths, expected in tests:
        for _ in range(k):
            for i in range(1, p):
                covered.add(mod(scale(u, i), p))
            u = mod(mul(u), p)
    check(len(covered) == power(p, d)-1 and (0,)*d not in covered, 'lines')
    U, H, mv = build_gaps(d, p, w, G, reps)
    check(len(H)+sum(map(len, U.values()))//2 == ng, 'positive gaps')
    print('positive gaps', ng)
    for u, widths, expected in tests:
        S, stages = configurations(U, H, u, p)
        check(widths == stages, 'initial configurations')
        L = []
        while S and len(L) < 131:
            S = advance(S, H, mv, p*B)
            L.append(len(S))
        check(not S, 'extinction')
        if expected is None:
            check(len(L) == 131 and L[:3] == [4747, 4394, 5642]
                  and L[-3:] == [8, 2, 0], 'pentanacci')
        else:
            check(L == expected, 'layers')
        print('direction', u, 'widths', widths, 'steps', len(L), 'layers', L)


def box_test(d, w, q, expected):
    # Independent computation of the degree of the functional-graph determinant.
    tails = [range(1-8*q, 8*q)]*(d-1)
    V = set()
    for tail in grid(tails):
        v = value((0,)+tail, w)
        low = -(v//B)
        for i in range(q):
            V.add((low+i,)+tail)
    check(len(V) == q*power(16*q-1, d-1), 'list size')
    edges = {}
    incoming = dict.fromkeys(V, 0)
    for x in V:
        y = mul(x)
        if value(y, w) >= q*B:
            y = shift(y, -q)
        if y in V:
            edges[x] = y
            incoming[y] += 1
    stack = [x for x in V if not incoming[x]]
    while stack:
        x = stack.pop()
        V.remove(x)
        if x in edges:
            y = edges[x]
            incoming[y] -= 1
            if not incoming[y]:
                stack.append(y)
    fibres = {}
    for x in V:
        u = mod(x, q)
        fibres[u] = fibres.get(u, 0)+1
    check(len(fibres) == power(q, d) and len(V) == expected, 'determinant degree')
    for n in range(1, 9):
        M = mp(companion((1,)*d), n, q)
        fixed_res = sum(all((sum(a*b for a, b in zip(row, u))-v) % q == 0
                            for row, v in zip(M, u)) for u in fibres)
        if len(V) == len(fibres):
            total = 0
            for x in V:
                y = x
                for _ in range(n):
                    y = edges[y]
                total += y == x
            check(fixed_res == total, 'age count')


def cross_checks():
    for d, limit in ((3, 4), (4, 2), (5, 1)):
        w = isolate(d)
        for q in range(1, limit+1):
            box_test(d, w, q, DATA[d][3][q-1])
    check(orbit(5, 2, (1,)) == (Fraction(2, 3),), 'missing b')
    check(mp(((-1,),), 2, 8) == ((1,),), 'binary exception')
    for p, n in ((2, 4), (11, 110)):
        A = companion((1, 1, 1))
        W, r = carry(A, n, p)
        kernel = sum(all(sum(x*y for x, y in zip(row, v)) % p == 0
                         for row in W) for v in grid([range(p)]*3))
        check(kernel*power(p, 3) == power(p, 6-r), 'kernel count')
    print('independent finite graph, age and kernel checks OK')


if __name__ == '__main__':
    cross_checks()
    for degree in (3, 4, 5):
        certify(degree)
    census()
    metallic()
    rational()
    print('PASS')
```
