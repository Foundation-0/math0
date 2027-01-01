# Adversarial audit of finite defects and the price of positivity

## Finding

The finite theorem survives the tests below. Its optimum counts homogeneous rational observations, with arbitrary linear combinations available at each level. It also gives the price of an optimal list when the last silent space is safe. This qualification matters. One of the two policies in §8 leaves a negative line even after every available observation.

I checked the proofs separately from the finite computations. I wrote the [independent verifier](verify_math_unification_monograph_independent.py) from the mathematical specification and examples, without consulting or importing the companion implementation. The two programs share the example data and the mathematical statement.

Neither the source collection nor a generated table is an input to the independent calculation.

## The proof under stress

**Exact charge before inertia.** In the notation of §3, fix a level and write $K=K_i$, $N=K\cap\ker E$. Split $K=C\oplus N$. The charge is injective on $C$. Split $N$ by rational congruence into positive, negative and radical spaces $V_+,V_-,V_0$. Then $V_+\oplus V_0$ is safe and $C\oplus V_-$ has every nonzero vector unsafe. Their dimensions add to $\dim K$.

Every safe space meets every entirely unsafe space trivially, which proves both bounds. The annihilator of the safe space realises the minimum. Testing the signs of proposed basis vectors alone would be insufficient. The matrix with diagonal $-1,-1$ and off-diagonal $2$ has two negative coordinate squares and just one negative direction in its inertia.

**Border and degeneracy.** Choose coordinates in the charge space starting with the image of a basis of $C$. The active multiplier coordinates pair perfectly with $C$. Translating them by the mixed term and half the pure $C$ term leaves $H|_N$ and $\dim C$ hyperbolic planes. Unused multiplier coordinates are radical.

Thus dependent demands, zero observations and singular forms require no inverse of a singular block. Computing the negative index before restricting to $N$ would overcharge the example in §8 by one.

**A common optimum at every price.** For a safe subspace of $N$, adjoin $V_0$ and project to $V_+$. The kernel is precisely $V_0$, since a remaining pure negative part would have negative square. Adding the positive orthogonal complement of the projection gives maximal possible safe dimension. This argument preserves prescribed isotropic vectors.

Starting at the last silent space and extending backwards therefore gives nested maximal safe spaces $S_i$. The inclusion $S_i\subseteq S_0\cap K_i$ is equality by maximal dimension. In $K_0^\vee$, the restriction of $T_i$ is the full annihilator of $K_i$. Hence its intersection with $S_0^\circ$ has dimension $d_0-d_i$.

Lifting an adapted basis at the first available levels gives one list meeting every tail bound. Conversely earlier rows vanish on $K_i$, so later rows must be injective together on a $d_i$ dimensional entirely unsafe space there. Nonnegative successive price differences give the stated minimum. A positive last defect rules out success.

Separate grade charges cannot cancel and the squares add, so the grade calculation is valid.

A discrete menu would change this answer. For $H[x,y]=-(x-y)^2$ with no initial observations or charges, either coordinate observation alone fails. Their span supplies the single optimal row $x-y$. This also checks the scope of the price claim.

## Source ledger

The names below are the six bibliography keys in the monograph. Line numbers refer to the corresponding principal study in the supplied collection. All six local manifests passed strict verification, covering 41 entries. The ledger records the comparisons actually used.

| Study and source lines | Claim checked in the monograph | Limit of the comparison |
|---|---|---|
| Flags §§1.1 to 1.3, lines 9 to 50 | §4 uses the rectangle quotient, jump $j-i$, both trivial tails and nonnegative prefixes in each assigned column. | Marginals propagate labels. They need not give a common basis of the original chain. |
| Flags §§2.1 and 4, lines 69 to 79 and 184 to 193 | §4 expresses the incoming lattice in the outgoing basis. §5 restricts reverse tests to the image. | A kernel quotient and a missing target are different measurements. |
| Square §1, lines 11 to 52, and §4, lines 167 to 179 | §4 uses degree copies, measured elementary divisors, edgewise determinant units, equal path composites and both normalised adjoint identities. | The trace is on polynomials in the measured diagonal. Its positivity says nothing about ordering of multiple legs. |
| Cycles §1, lines 7, 106 to 112 | §9 reports the split globular comparison and bijectivity through degree $n+1$. | Higher surjectivity remains open in that study. There is no supplied cycle map. |
| Cycles §2, lines 118 to 156 and 165 | §5 uses codimension, the primitive sign, the string metric, complementary image tests and the rank four surface. | Hard Lefschetz and primitive definiteness are hypotheses. The fixed target is explicitly chosen. |
| Weil §§1.1 to 1.4, lines 15 to 67 and 93 to 103 | §6 uses the reciprocal polynomial, the squared coordinate, the inversion form with multiplicities and simultaneous approximation for all indices. | Opposite nodes can give the same squared coordinate. A short list of individual signs does not test a whole form. |
| Weil §§2.1 and 3.3, lines 200 to 224 and 377 to 381 | §§6 and 9 use the Hermite test on a positive rational window and the boundary on global transfer. | No window is inferred from the reciprocal polynomial. Finite sums involve no analytic completion. |
| Tensors, lines 15 to 26, 77 to 85 and 183 to 215 | §7 uses the trace convention, cyclic two-sided shear, nonzero output condition, merge distinction, restriction and slice pencil. | A marked finite library with no free rescaling is an explicit restriction. A move preserves length without proving optimality. |
| Operators, Stage A §§1 and 2, lines 13 to 50 | §§1 and 3 use the unrestricted observation quotient and the relative extension of a nonnegative space. | The source's capped decoder has its own rank budget. The arbitrary form, exact demand and simultaneous prices require the proof in §3. |
| Operators, Stage B §§4 and 5, lines 118 to 124 and 136 to 142 | §§4, 5 and 7 use integral assignments, the image quotient and component indicators for whole states. | Passing from whole states to atom counts can destroy the separating indicator. |

## Four realisations and their minimal failures

### 1. Ordered legs

The independent check propagates labelled heights, reconstructs adjacent types by taking differences of intersection dimensions, and separately counts nonzero terminal charges and negative proper prefix slots. In the chain with heights $(0,0),(1,0),(0,1),(0,0)$ the middle type is $(-1,1)$. Both paths of the stated square give $\operatorname{diag}(1/2,2)$ and every determinant is one.

The trace moments of orders one and two are zero and two. The polynomial $X^2-1$ is a nonzero null test.

For $(-1),(1)$ the charge vanishes and the first prefix has square $-1$. Reversal succeeds. Rank zero gives no slots. One step with zero column totals has no bad prefix and a nonzero integral jump has magnitude at least one. As a further check, $(0,2),(-1,1),(-2,0)$ has no legal assignment. Replacing its last row by $(-1,-1)$ gives exactly two labelled returns.

These are integer searches outside the fixed assignment calculation.

### 2. A missing fixed class

Multiplication of all basis triples checks associativity. The raw pairing has inertia $(2,2,0)$ in positive, negative, null order. The signed primitive norms are one and the weighted metric is $\operatorname{diag}(1,2,1,4)$. With this metric the lowering operator is adjoint to multiplication by $h$. Tests on the subalgebra generated by $h$ are perfect, yet the ambient middle row misses $e$.

The chosen operator acts on $e$ by three. Testing against $-e$ supplies exactly the missing row. Taking the whole algebra as image removes the defect.

The nonzero powers of the polarisation already occupy $n+1$ different grades. The two endpoints leave no omission for $n\le1$. For $n\ge2$ an extra direction requires at least four dimensions. This bound concerns the specified connected even model.

### 3. Reciprocal quartic

I formed the multiplication matrix of $X$ in the quotient and its rational inverse. Traces of products of powers of $2X^{-1}$ and $X$ give the Weil entries independently of the Newton recursion. The reduced second probe has coefficients $(2,-3/2,1,-3/4)$. The first two Li values are $7/2,-9/4$. The first three leading minors are $4,23,252$, while $f$ has square $-36$.

Thus observing the cubic coefficient is sufficient and one row is necessary. Replacing three by two in the first factor gives a positive definite control. A repeated circle node also passes with a radical.

In degree two, $q\lambda_1=4q-a^2=\det W_1$ and the first diagonal entry is two. Hence a positive first value cannot conceal a negative direction there. The next permitted degree is four, the least allowed integer $q$ is two and the earliest subsequent index is two.

A separate span check at $q=2$ with coefficients $(1,-6,16,-12,4)$ gives two positive probe squares $4,120$ but cross term $60$, so their Gram determinant is $-3120$.

### 4. Signed relations and actual paths

Testing all ordered source and target pairs against the shear identities gives exactly two undirected moves in the stated library. Their differences span the kernel of length and scalar evaluation. The difference of $XV$ and $U_2U_2$ is the second relation minus the first. Every attempted shear of identical terms kills one factor.

The indicator of $U_2U_2$ separates the states even though all invariant linear functions of counts agree. With one extra $X$, the two successive legal moves in §7.3 succeed. The scalar format has the smallest positive dimensions. At a fixed nonzero scalar target, length zero fails and length one has a unique canonical endpoint.

The canonical qualification is essential because $Y$ and $U_2$ have equal value.

The restriction of the matrix trace was checked at all eight coordinates. Each contraction has rank two. The slice determinant $-\alpha^2$ leaves a single projective point of rank-one matrices, excluding a two-term expression. Three displayed unit terms attain rank three. The cyclic flip preserves every coordinate. The three flattening bounds apply to the same rank.

## Combined test and transfer boundary

I checked transport by column relabelling, the primitive involution and inclusion, a changed polynomial basis with transported mark, and scalar factor transport of a library. In §8 the four specified maps have zero combined observation. The two nonzero charges both factor through $x$. The restricted graph retains only the first relation.

The coefficient of $X$ detects the class of the signed difference there. The two polynomial vectors have Gram matrix $\operatorname{diag}(-36,36)$ before division by six. Adding all four pulled back forms gives $-x^2-y^2+z^2$.

| Levels added in order | Defects, including the initial one | Result |
|---|---|---|
| $y-z$, then $x$ | $(2,1,0)$ | Price four. The line $(0,t,t)$ survives with square zero. |
| $z$, then $x$ | $(2,2,1)$ | Impossible. The $y$ axis is unseen and negative. |
| $z$, then $x$, then the full dual | $(2,2,1,0)$ | Price eight. Buy $x$ and $y$ at levels two and three. |

**Law 5, NO_FORCED_LINK.** The arrows into the common grade are chosen data. No canonical arithmetic comparison is asserted. Ordered finite types give no global Langlands correspondence. Image tests supply no geometric proof of the Hodge conjecture. Finite reciprocal signs settle no global Riemann hypothesis. A finite flip identity supplies no asymptotic exponent for matrix multiplication.

The globular comparison is kept separate throughout.

## Independent execution

The program obtains inertia from the coefficients of $\det(I+tM)$ and projects to silent spaces using the leading coefficients of the adjugate. For a symmetric matrix all roots of this determinant polynomial are real and nonzero. Sign variations at both signs are exact by Descartes' rule since their sum cannot exceed the degree and all roots are accounted for with multiplicity.

The padded border and the two restricted indices agree. Explicit safe rows and entire unsafe subspaces supply opposite bounds.

There are 27 symmetric plane forms with entries in $\{-1,0,1\}$ and six choices each of initial, demand and cheap row spaces. In all 5,832 cases direct enumeration of purchases agrees with the two tail minima simultaneously. Axes and diagonals suffice in this finite grid. If both diagonal entries are negative they equal $-1$, and a safe line then needs an off-diagonal entry of absolute value one.

An existing nontrivial line constraint already determines the only possible line. This grid supplements the proof for arbitrary rational dimensions.

Nine separate changes to temporary copies were rejected under optimisation. They altered the order of restriction and inertia, prefix order, primitive sign, negative polynomial, reflection scale, shear sign, pencil sign, cheap row and final price. The distributed file contains no such changes.

Copy the independent script alone to an empty directory and run the following commands there.

```sh
python3 -I -B verify_math_unification_monograph_independent.py
python3 -I -O -B verify_math_unification_monograph_independent.py
python3 -I -B -W error verify_math_unification_monograph_independent.py
```

All three runs returned zero with byte-identical standard output of 375 B, standard error of 0 B and PYCACHE=0. The output SHA256 was `2c213efc6adcef7815541a434d808476fad08e7a4247cb444abfb1c4f055b8bc`. The distribution manifest covers the audit itself. Check it separately with `sha256sum --check --strict SHA256SUMS.txt` from the directory containing the eight files.
