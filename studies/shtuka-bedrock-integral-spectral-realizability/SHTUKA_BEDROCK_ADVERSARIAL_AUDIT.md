# Adversarial audit of the finite flag and lattice results

The finite criteria survive the independent tests below. The scope is essential. The jet argument uses the full small-dilation rule with trivial tails. The lattice argument uses a specified interval and a specified action. No global arithmetic object is constructed. **NO_FORCED_LINK** applies to the proposed arithmetic, Langlands, Hodge and Gestalten interpretations.

## A stronger obstruction with a genuine algebra automorphism

Take $R=\mathbb Z_{(2)}$ and $t=2c\in R$. In $A=\mathbb Q[w]/(w^2-w+c)$ take
$$
 L=R+Rw,\quad B=2R+Rw,\quad C=R+R(w/2),\qquad F(w)=1-w,\quad F(1)=1.
$$
Here $F$ is an algebra involution since $1-w$ satisfies the same relation. It preserves regular trace. The terms $w$ and $1-w$ generate $L$, so $B+FB=L$. If $x+yw\in C$ and its conjugate also lies in $C$, both $x$ and $x+y$ are integral. Thus $C\cap F^{-1}C=L$. Both bounds are strict, and $L$ is the unique stable answer. The interval has length two. In rank one every unit operator fixes every lattice, and any strictly interior answer needs length at least two.

The trace Gram on $L$ is
$$
 G=\begin{pmatrix}2&1\\1&1-t\end{pmatrix},\qquad \det G=1-2t\in R^\times.
$$
Consequently $L=L^\#$ throughout the family. Since $L\subset C$, its dual $C^\#$ lies in $L$. For $x,y\in R$ the only further condition is $x+(1-t)y\in 2R$ by pairing with $w/2$. Hence
$$
 B=C^\#\ \Longleftrightarrow\ 1-t\in 2R
 \ \Longleftrightarrow\ c\notin R
 \ \Longleftrightarrow\ LL\not\subseteq L .
$$
The middle equivalence uses the two-element residue field. At $c=1/2$ even **dual bounds, a trace isometry, uniqueness and a self-dual lattice containing the unit** leave $w^2=w-1/2$ outside. Changing only $c$ to zero preserves the selector and perfect trace and restores multiplication. The dual-bound equality changes. This is a statement about this family alone. The independent test uses all integers $-12\le t\le12$, with 13 closed cases and 12 dual-bound failures of multiplication.

## What was independently computed

The companion verifier was written from the mathematical statements. It imports only standard-library arithmetic, counting and iteration routines. It reads no files, imports no other verifier and uses no saved outputs. Every failure branch raises an exception under optimization too. The finite enumerations test the arguments and their edge cases. The general proofs are in the theory.

### 1. Intersections, signed exponents and complete walks

Represent a subspace by its projective points, with intersection implemented by set intersection. Include every decreasing flag with weights in $\{0,1,2\}$, allowing repeated levels. Over $\mathbb Q$ enumerate all primitive directions of sup norm at most three up to sign. A bounded list of directions suffices to represent these particular plane flags and their intersections.

| Field | Rank | Flags | Ordered pairs | Ordered triples | Distinct closed words of lengths 2, 3, 4 |
|---|---:|---:|---:|---:|---:|
| $\mathbb F_2$ | 2 | 12 | 144 | 1,728 | 5, 29, 200 |
| $\mathbb F_3$ | 2 | 15 | 225 | 3,375 | 5, 29, 200 |
| $\mathbb Q$ bounded | 2 | 51 | 2,601 | 132,651 | 5, 29, 200 |
| $\mathbb F_2$ | 3 | 66 | 4,356 | 287,496 | 9, 136, 2,224 |
| $\mathbb F_3$ | 3 | 133 | 17,689 | 2,352,637 | 9, 136, 2,224 |

For each pair, compare the rectangle differences against Laurent minor orders. Choose adapted column bases $X,Y$ separately, with weights $a,b$. The minor with columns $I$ and rows $J$ has order $\sum_{j\in J}b_j-\sum_{i\in I}a_i$ exactly when the mixed basis $(X_I,Y_{J^c})$ is independent. This follows by expressing its determinant in the $Y$ basis. Successive differences of minimum orders recover the signed Smith entries. The independent graded kernel calculation for $L(Q)/(L(P)\cap L(Q))$ sums
$$
 \dim(Q^h\cap P^{\max(0,h-r)})-\dim(Q^h\cap P^h)
$$
over $h$ for the kernel of $z^r$. Swapping flags tests the opposite sign. Raising all target weights by two tests the shifted inclusion. The zero entries require the ambient rank.

The walk test compares two whole sets. One comes from actual flag transitions, the other from unordered collections of complete scalar paths between zero tails. All legs must be nonzero. Prefix block bounds are minimized over every allowed index budget. The exterior inequalities for arbitrary endpoints are checked on every triangle, compressing repeated triples of position lists. Rank-two labelled counts are recomputed by enumerating coordinate histories and compared with the signed-gap test. These checks give the following failure modes.

- Three distinct lines in a plane have pairwise splittings and no common splitting. Reassigning labels preserves adjacent data, with no claim to preserve nonadjacent intersections.
- The word $(0,2),(-1,1),(-2,0)$ passes the cyclic bounds. Both interior height profiles must be $(0,2)$, so the middle jump is zero or $(-2,2)$. Substituting the latter works. Its second elementary symmetric statistics sum to $-4$ despite degree conservation.
- The four rows $(0,1),(-2,2),(-1,1),(-1,0)$ have two labelled zero-total arrays when intermediate signs are ignored. Neither passes the second prefix. In rank four the two rows of §1.4 force the false inequality $4\le3$ on exterior squares.
- At the cuts $1,2,4$, check every endpoint and a point in every complementary interval for three rational dilations. A closed left endpoint at the first cut invents a jump. At $t=5/2,\ \mu=9/4$ two cuts are crossed. For a different rule with isolated point exceptions and fixed $t=2$, moving the compensating point from $4$ to $3$ destroys orbit balance. The staged crossing rule uses intervals.

### 2. Functoriality and loss of information

Over the binary plane at height one, every ordered pair of flags gives a quotient $Q^1/(P^1\cap Q^1)$. The verifier checks representative independence, pullback of every functional through every simultaneous filtered map, and 489,448 composable pairs. For 256 pairs of image maps, cardinalities verify the quotient of the invisible kernel by the realization kernel. A proper scalar image can have perfect restricted trace over $\mathbb Q$. On reducing the scalar action on two coordinates modulo two its ordinary trace vanishes. Neither trace test fixes an allowed target.

For primes two and three, exponents $0\le i\le j\le3$ and depths zero through four, the verifier enumerates the image and kernel of a mixed-basis integral map, and the generator values of all homomorphisms to the truncated ring. These 100 cases test precision and its sharpness. For $s,r\in\{1,2\}$ it compares all reductions of lifts with the functionals killing the actual $p^r$-torsion in 80 cases. The proof uses finite generation. A separate check compares the two equal-determinant Smith splits for $1\le k\le4$.

In the marked embedding test the same restricted map $p^h$ occurs with inclusions $p^t,p^{h-t}$. Evaluating the representative $x$ as $x/p^{h-t}$ modulo integers gives kernel size $p^t$ and image size $p^{h-t}$. This checks every $0\le t\le h\le4$ with $h>0$ for three primes. For $\operatorname{diag}(1,5)$ all 25 residue targets give a denominator depending on the second coordinate. Brute minimization of $m\mid24jd^2$ for $1\le m\le80,\ |j|\le m$ agrees with the prime exponents. The inverse-phase trace identification remains an input, separate from the integer minimization.

### 3. What uniqueness does and does not buy

Enumerate submodules by adjoining cyclic subgroups in $(\mathbb Z/4)^2$. For each of the 96 invertible actions and 69 comparable pairs of the 15 submodules, compare the set of invariant candidates with the sum and intersection of the endpoint orbits. There are 1,632 empty intervals of solutions, 2,784 singletons and 2,208 multiple answers. Volume one alone allows escape, as seen from $\operatorname{diag}(2,1/2)$ on the standard lattice.

The original swap box has five candidates for the identity and one for the swap at levels two and three. The two outer bounds pass displacement one. Tests of translates, annihilators, reduction and endpoint rounding use the ambient half-lattice and its dual basis. The box parameterizes lattices. Products and trace require their own integrality checks before intrinsic reduction.

For the original quadratic family take all $a=i/4,\ c=j/8$ for $-8\le i,j\le8$. Compute regular traces by multiplying basis vectors, test the dual by its inverse Gram, and compare containment of the dual and integrality of the adjoint against self-duality. Five singular cases have an explicit radical. Among the other 284 cases the counts for both properties, only multiplication, only perfect trace and neither are respectively 6, 6, 4 and 268. Equal rank-one bounds at $\tfrac12 R$ already give unique failure of both, since the square of $1/2$ lies outside and the trace dual is $2R$. Allowing the interval $[R,\tfrac12R]$ with identity gives the two possible answers.

There is a further trap in changing precision. For the swap on free lines over $\mathbb Z/2^a$, a stable line has a generator $(1,u)$ with $u^2=1$. The number of stable lines for $a=1,2,3$ is $1,2,4$. Under the dot product the self-annihilating counts are $1,0,0$, because the norm is $2$ modulo $2^a$. Only $u=1$ is closed under componentwise multiplication. These are free lines without the preceding box constraint. The independent graph test also enumerates 385 diagonal actions at powers of two and three, plus bounded rational directions. For blocks $1,4$ at three the rational slope must vanish but $3^{a-1}$ survives modulo $3^a$ for every $a\ge2$.

### 4. Marked actions and the stopping rule

The verifier checks 54 rational unit axes with common denominator at most five against all 27 vectors in $\{-1,0,1\}^3$. It compares the moment Gram through order six with the actual iterate Gram and span rank. The two marked axes of the theory give stationary masses $0,9/25$. Rotation about the marked vector itself and the zero action have identical moments on it. The vector $(1,1)$ for the form $\operatorname{diag}(1,-1)$ has zero square despite spanning a line. Thus positivity and a specified measured span do work in the reconstruction argument.

The scalar image and the full commuting algebra of a swap have different dimensions and give the same tests on the scalar image. One must specify the target and prove realization onto it. A positive Gram or perfect duality supplies neither that map nor global local-factor data, a period comparison or a comparison to cellular models. The examples establish non-determination in a finite language. They do not refute any global conjecture.

## Complementary control at three

For the second involution in §3.4, $w^2=d$ with $d=1$ or $3$, use coordinates in $M=\frac13 L$ modulo $9M$. The lower bound is generated there by $(3,3)$ and the upper bound requires equal coordinates modulo three. Of six candidates, exactly one is fixed by $(x,y)\mapsto(x,-y)$. It is the image of $L$. The integral relations give unital closure in both cases. Intrinsically on $L/9L$, computing trace as the trace of a multiplication matrix gives 81 distinct functionals for $d=1$ and 27 for $d=3$. Thus even after imposing a trace-preserving algebra action and unital closure, perfect trace still needs a separate check.

## Source and inference audit

I compared the bytes of each fenced quotation in theory §5 with its stated one-based inclusive range, retaining line endings. **14 of 14 blocks matched, 78 lines in total.** The following table records the scope check. The filenames under each Roman numeral are the supplied paper.tex files.

| Source | Inclusive lines | Limit checked in context |
|---|---|---|
| I | 2780-2785, 2797-2799, 574-576 | Rectangle measures for two flags. No common decomposition of three is assumed. Identifying classical local factors requires more information. |
| XI | 9030-9040 | Normalized surviving digits and loss for the nonzero elementary divisors. The congruence bound is separately derived. |
| Definition atlas | 38-39 | Secondary source for the finite-length convention. The increments here are counts, with no universal unit normalization. |
| XVIII | 229-238, 257-265 | The Kummer comparison and strict positivity belong to a calibrated setting. Rotating directions can change masses at fixed speeds. |
| XXV | 418-421, 432-435 | Continuous lifting and the unbounded-torsion warning. The elementary proof covers a finite direct sum. |
| XXIX | 255-259, 292-295, 789-793 | Matrix agreement, separate generation question, open simultaneous rational identifications. |
| GrothendieckElementaryExpansion.lean | 456-459, 465-472 | Bijections on components and based homotopy maps, with a coherator, cellular model and pushout in the challenge. The proof ends in a placeholder. |

The staged jet report at lines 118-127 requires the dense subgroup, compact support, left constancy, ordered cuts, nonzero types and the indicated half-open intervals. Lines 217-224 fix the sign. Line 113 lists low, scale, value, Frobenius, shortness, uniqueness and algebra separately. The finite selector is a chosen model. It neither proves nor disproves the corresponding arithmetic theorem. The supplied cyclotomic specification at lines 11-16 states the input used for the denominator.

### Recursive review

Each section of the recursive why-peel contains all four tests in order and an explicit **NO_FORCED_LINK** boundary. I checked the examples against the indicated theory sections and the independent controls.

| Section | T1 prototype | T2 change of representation | T3 falsifier | T4 stopping criterion |
|---|---|---|---|---|
| 1 | Three cuts | Rectangles to labelled paths | Parity and second exterior power | Integer matching for adjacent types |
| 2 | Cyclic quotient | Minor orders to truncated Hom | Equal total, different saturation | Finite profile and marked class |
| 3 | Swap interval | Reduction and graph slopes | Independent failures under involutions | Product hull and admissible dual |
| 4 | Trace and moments | Image and measured span | Same tests with different targets or directions | Specified realization and comparison required |

## Replay record

The three isolated runs used `-I -B`, `-I -O -B` and `-I -B -W error`. Additional runs used `-B`, `-O -B` and `-OO -B`. For each script all six standard outputs matched byte for byte. Every exit status was zero, every standard error stream was **0 B**, and **PYCACHE=0**. Syntax-tree inspection found no bare assertions, floating-point or complex literals or conversions. Arithmetic divisions have rational operands. The primary verifier also uses path joins.

| Script | Standard output bytes | Standard output SHA-256 |
|---|---:|---|
| verify_shtuka_bedrock.py | 803 | `3c4e0457e8bde6f46d1c182d569d466d3714caee6d60eb055e15f394791d7c9a` |
| verify_shtuka_bedrock_independent.py | 871 | `4bed1dd9684ec6583bcc123dca6f14c4962af90b5df6b8913bc068e65f41165c` |

The primary run reports 158,643 checks, including 3,638 matched controls. The independent output reports cases by family without adding overlapping tests into one count. The release integrity check is `sha256sum -c SHA256SUMS.txt` from this directory after the receipt and audit have been frozen.
