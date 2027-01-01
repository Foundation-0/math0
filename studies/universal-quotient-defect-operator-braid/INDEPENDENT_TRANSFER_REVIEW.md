# Independent review of quotient laws

The [atlas](RELATIONAL_OPERATOR_ATLAS.md) has **16 typed comparisons, four obstructions and one unsupported analogy**. The [report](UNIVERSAL_DEFECT_REPORT.md) supplies the hypotheses for the three main transfers. The [independent program](verify_universal_defect_independent.py) takes no files as input. It rebuilds witnesses from the stated parameters using integers and rational numbers. The arguments below delimit what the finite checks establish.

## Testing the common claim

**T1. Selection.** Computability on finite tables explains why counts, ranks and weights occur together. A many-to-one map need not give a nonzero residual. Addition commutes with reduction modulo two even at $1+1$, where the normalized section has carry one.

**T2. Descent.** For a surjection $u$, a rule $h=Hu$ exists exactly when $h$ is constant on each fibre. The program enumerates all binary outputs on three points and counts every possible $H$. Missing colours destroy uniqueness. Within fibres, subtraction gives a telescoping identity. Composition of residuals also needs the next outer map to be additive. Squaring fails already at the pair $2,1$.

**T3. Removed hypotheses.** The following restrictions on the short summary are essential.

* **B1.** Use the multiplicative prime section and distinct projective directions in dimension at least three for the stated minimum. In lower dimensions there is no nonempty cancellation. Repeated directions cancel in pairs. In the ternary chart $(1,a,b)$ replace $(1,0,0)$ by $(-1,0,0)$ with weight $-1$. The tensor still vanishes. Ordinary carry at $e_1,e_1$ becomes $2$ modulo three.
* **B2.** Use one fixed scalar linear row, include time zero and take all returning states. At $a=1,n=3,q=2$ with times $0,3$, fixed rows hide at least two states. Switching from the first coordinate to the second identifies all four. At times $1,4$ the same ambiguity persists, although the gcd with the absolute time $U_1$ is one. Shift the schedule to include zero before applying the theorem.
* **B3.** Both systems must be observable on one initial space. For the cyclic shift in dimension three the row $(1,-1,0)$ hides the constant vector forever. Stacking an observable sensor continues to add rank at each depth beyond three. For observable sensors $e_1$ and $(e_1,e_2)$ the changes are $(-1,-1,0)$ and the two gains are $2,0$. This checks which signed part is used.

**T4. Composition.** A raw residual need not be an additive two-cocycle. Take $F(x,y)=x+y$, $G(x,y)=x$ on the binary field with identity comparison. The residual $y$ fails the cocycle equation at $(0,0,1)$. Even genuine position labels lose the matching of coordinates between steps, as pair 1-2 demonstrates.

## Tests for the 21 pairs

The pair numbers follow the atlas. Each row strips the names from the proposed map, specifies the data needed for the calculation and tests a stronger interpretation. A **T** records only the restricted map. An **S** identifies an impossible determination. The **L** row has no candidate equation to test.

| Pair | Type | Bare calculation and retained data | Boundary or counterexample |
|---|---|---|---|
| 1-2 | S | Compare successive multisets of coordinate changes along $(1,0)\to(1,1)\to R$. | Both $R=(1,0)$ and $(0,1)$ give the same two step labels. The endpoint labels differ. One coordinate cannot lose the matching. |
| 1-3 | T | On fixed residues solve $Jh=-K$ for the allowed perturbations. | $p$ scalar ones have divided error one, cleared by changing one to $1-p$. Three zero factors cannot lift target $p$ even though its residue is zero. |
| 1-4 | T | For $B=pW$, $B(x+ph)=0\bmod p^2$ iff $Wx=0\bmod p$. Count $p^{4-\mathrm{rank}\,W}$ lifted points in two coordinates. | At $a=n=1,p=2$ the derivative is invertible. Only the zero point returns modulo four. |
| 1-5 | T | Translate by one in $z=s(x)+by$. The increment is $C_s(x,1)+(1-s(1))/b$. | For $s=(0,4,2)$ the increment at zero is $-1$ modulo three although the raw carry there is zero. |
| 1-6 | T | Restrict to $(b/q)u$ for an exact prime power $q$ and reduce modulo its prime. Binomial differences give a unit antidiagonal of size $q-1$. | Using $b$ in place of $q$ would predict five in base six. The componentwise section needs only two products. |
| 1-7 | T | On $x+z=2y\bmod p$, the chosen lifts have divided error $C_s(x,z)-C_s(y,y)$. | At $p=3$, $(1,0,2)$ fails for ordinary lifts. Replacing $1$ by $-2$ clears it. |
| 2-3 | T | For a diagonal coordinate of valuation $\nu$, the position against zero is $\min(2,\nu)$ and its image length is $2-\min(2,\nu)$. | Unit multiples have the same flag. Multiplication by one and by two modulo nine give different maps with that flag. |
| 2-4 | S | Compare the characteristic polynomial with the integral cokernel of $A^n-I$. | The polynomial $z^2-4z-1$ permits Smith pairs $(2,2)$ and $(1,4)$. At modulus four both fixed counts are four and risks differ. |
| 2-5 | T | If $P$ pulls back cell values, the projection is $P(P^tP)^{-1}P^t$ for uniform states. | Cells of sizes two and one give an invertible trace Gram even though two states are indistinguishable. $PP^t$ doubles the first cell's constant. |
| 2-6 | T | Keeping time slots, a nonnegative carry path lifts precisely if $v\ge\lfloor u/b\rfloor$ at every step $u\to v$. | The path $0,b,0$ is closed and nonnegative. Its final step is impossible. |
| 2-7 | T | For $d^2$ rank-one unit projectors with squared overlaps $1/(d+1)$ the trace Gram is $(dI+J)/(d+1)$, with $J$ all ones. | The exact three-dimensional example has rank nine. Repeating one line in place of another drops the rank to eight. |
| 3-4 | S | A nonempty path of size-preserving contractions decreases total leaf depth by the sum of positive subtree sizes. | A period-five cycle cannot map edgewise to such paths. Allowing a duplicated two-leaf argument destroys the descent. |
| 3-5 | T | A linear divided increment $L$ on a fibre of dimension $n$ has $p^{n-\mathrm{rank}\,L}$ preimages per realized value. | The increment $u^2$ on the ternary line has fibres of sizes one and two. |
| 3-6 | S | Multiplicative sections combine over distinct primes. Repeated prime factors obstruct any such section. | Already modulo four, $2^2=0$ while every lift of two squares to four modulo sixteen. |
| 3-7 | T | For odd $p$, midpoint preservation with the central value subtracted forces doubling and then additivity. | At two the product of two input bits passes every midpoint test and fails additivity. |
| 4-5 | T | On the full grid, the first two readings of $e_2^t B$ give $Bx$ in reverse order. Uniform cosets give the squared error on ordinary representatives. | Restricting to $\ker B$ makes every reading zero. On the full grid the trace twins give errors $2$ and $5/2$. |
| 4-6 | L | No argument map is specified from a mesh denominator to a raw digit budget. | There is no defined equivalence of zero sets. Even a fixed digit budget permits different carry outcomes. |
| 4-7 | T | The period-five digit word is a cyclic point mass. Over the field of five elements $(T-I)^4$ sends it to the constant one and the next difference vanishes. | The fifth difference of the same word survives in characteristic two. |
| 5-6 | T | The high-coordinate history determines cyclic increment windows for a specified section. | In base twelve ordinary delay is twelve. Changing the section gives delay three. Keeping only two readings would require an impossible increment permutation. |
| 5-7 | T | For a known erased pair, use the inverse trace of the surviving frame operator, with centred identity-covariance noise for the error interpretation. | On surviving identity rows a unit shift of independent signs preserves covariance and raises loss from two to three. Tightness alone permits $13/12>31/29$. |
| 6-7 | T | For digits at most $h$, the first nonzero residual of $x+z-2y$ cannot be divisible by $b$ when $2h<b$. | At $k=\lceil b/2\rceil$ the integer progression $b-k,b,b+k$ has residual $b$ in the low column. Base two already suffices. |

## An independent count at the sharp support threshold

For fixed normalized representatives of the projective plane over $\mathbb F_p$, **the number of minimum nonzero weight vectors for $p\ge5$ is**
$$
(p-1)(p^2+p+1)\binom{p+1}{p-2}.
$$
Here $p$ is prime and scalar multiples count separately. This is a plane calculation. It gives no lower bound for unrestricted tensor lifting.

By the cone argument in B1 every relation is the evaluation of a homogeneous form of degree $e=p-2$. Conversely each such form gives a relation. Multiply it by any degree-$p$ monomial and sum over the whole affine three-space. The total degree $2p-2$ is below $3(p-1)$, so a coordinate power sum vanishes in each term. Each projective direction contributes $p-1$ times its representative's value to this sum, and the origin contributes zero. Evaluation is injective by interpolation on the affine cone.

Equality in the support bound requires $ep+1$ projective zeros. Without a full zero line, counting from any zero gives at most $1+(p+1)(e-1)<ep+1$. Remove a line factor and take its line as infinity. The residual affine polynomial of degree $r=e-1$ has $rp$ zeros. Without a full affine zero line, counting from a zero gives at most $1+(p+1)(r-1)<rp$. In a direction with $m\ge1$ full parallel zero lines, factor those lines out. On the remaining lines the count is at most
$$
mp+(p-m)(r-m)=rp-m(r-m).
$$
Thus $m=r$. The original form is a scalar times the product of $e$ distinct lines through one point. Such products attain the bound. The full lines are determined by their union since any other line meets that union in at most $e<p+1$ points. Their centre is unique. Counting the centre, the lines through it and the nonzero scalar gives the formula.

The program checks the homogeneous evaluation spaces against the moment kernels and enumerates the line unions for $p=5,7$. It gets **2,480** vectors of weight 15 and **19,152** of weight 21. At five it also counts all $5^{10}$ relations independently by splitting the coefficients into two groups and using common rescaling. At seven it checks the construction and the space dimensions without exhausting $7^{21}$ vectors.

## Scope of the numerical evidence

The program constructs all 26 ternary plane lifts and checks a free lift of the fifteen-direction example coordinate by coordinate modulo nine. Finite perturbations give ranks $16,17$ with tied factors and $60,60$ independently. It also checks all 840 fixed-set schedules and 1,800 full grids, the five greedy fixed-point counts, 1,298 powers, all 45 erasures of the equality example and 630 repeated-coordinate controls. The erasure calculation recovers elementary symmetric functions from power traces.

The dimension-six bound holds for every family of 36 unit sensing rows. Attainment requires the stated equiangular tight frame. The review does not construct a six-dimensional fiducial or rerun prior searches cited for context. The rational greedy test and the bounded return counts concern their specified maps alone. No map between geometric categories follows from finite flag calculations.
