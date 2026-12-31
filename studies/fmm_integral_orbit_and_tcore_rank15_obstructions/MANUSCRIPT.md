# Exact tensor obstructions in 4 × 4 matrix multiplication

A fixed 48-term formula for 4 × 4 matrix multiplication has 32 terms with integer outer products. Within its rational change-of-basis orbit, at most 12 terms can be integral in a set drawn from both the original integral terms and the original fractional terms.

Subtracting the 32 original integral terms leaves a tensor with an 8 × 8 × 8 core. The short lower bound for this core rises from 14 to 15 over the two-element field and over the integers. The proof uses inverses of certain 8 × 8 contractions and one explicitly specified nonzero contraction.

## I. The mixed integral cap

### Tensor, formula and orbit

All indices start at zero. Write $E_{ij}$ for the $4\times4$ matrix with a 1 in row $i$, column $j$, and zeros elsewhere. Use three separate copies of this basis, ordered by $4i+j$. The cyclic tensor for matrix multiplication is

$$
T_{444}=\sum_{0\le i,j,k<4} E_{ij}\otimes E_{jk}\otimes E_{ki}.
$$

The third mode uses the transposed output convention. Contracting the first two modes against matrices $X,Y$, entry by entry, gives $(XY)_{ik}$ at third-mode index $4k+i$.

The first numerical table gives all 48 triples $(U^{(2)}_t,V^{(2)}_t,W^{(1)}_t)$, in label order $t=0,\ldots,47$. Each matrix is a list of 16 entries in row-major order. Define $U_t=U^{(2)}_t/2$, $V_t=V^{(2)}_t/2$ and $W_t=W^{(1)}_t$. Each factor is nonzero. The verifiers check all $16^3=4096$ entries of the scaled identity

$$
\sum_t U^{(2)}_t(i,j)V^{(2)}_t(k,\ell)W^{(1)}_t(h,g)
=4[j=k][\ell=h][g=i].
$$

Here $[D]$ is 1 when the condition $D$ holds and 0 otherwise. The unscaled sum of the 48 outer products is therefore $T_{444}$. A term is integral when all entries of $U_t\otimes V_t\otimes W_t$ are integers. This gives a partition into the original integral labels $A$ and fractional labels $B$.

For the orbit, choose any $P,Q,R\in\mathrm{GL}_4(\mathbb Q)$ and nonzero rational numbers $\alpha_t,\beta_t,\gamma_t$ with $\alpha_t\beta_t\gamma_t=1$ for every label $t$. The generators are arbitrary such basis changes and term rescalings. The resulting matrices are

$$
U'_t=\alpha_t P U_t Q^{-1},\qquad
V'_t=\beta_t Q V_t R^{-1},\qquad
W'_t=\gamma_t R W_t P^{-1}.
$$

These maps compose within the same family. In tensor coordinates the action preserves $T_{444}$: summing the products of the adjacent basis matrices against the three matched indices gives the three identities $P P^{-1}=Q Q^{-1}=R R^{-1}=I_4$.

A simultaneously integral set $S$ has an integer outer product at every selected label in one transformed scheme. It is mixed when $S\cap A$ and $S\cap B$ are both nonempty. Integrality of the three factors implies integrality of the outer product.

### Trace obstructions

For distinct labels in a list $I=(i_1,\ldots,i_m)$, let $\sigma,\tau$ be permutations of its labels. Use the trace

$$
\mathcal T(I,\sigma,\tau)=
\operatorname{tr}\!\left(\prod_{r=1}^{m} U_{i_r}V_{\sigma(i_r)}W_{\tau(i_r)}\right),
$$

where the factors are in increasing $r$ from left to right. The adjacent changes of basis cancel, leaving conjugation by $P$. Each label occurs once in each factor type, so the scalar multiplier is 1.

Each monomial in the entry expansion uses one entry of each of $U_t,V_t,W_t$ for each $t\in I$. Regrouping the entries by label shows that the trace must be an integer if all labels in $I$ are simultaneously integral.

The scaled trace uses $U^{(2)},V^{(2)},W^{(1)}$ in the same word. The rational trace is this integer divided by $4^m$. For $m=2$, use $I=(a,b)$ with $a\in A,\ b\in B$ and $\sigma$ the identity. Try both orders $(a,b)$ and $(b,a)$ for the W labels.

There are 256 pairs with exactly one scaled trace equal to 8. Every other trace in these 1,024 tests is divisible by 16. The two connected components of this pair conflict graph are $K_{16,8}$. Every label on one side conflicts with every label on the other side.

| Component | Integral side $A_s$ | Fractional side $B_s$ |
|---|---|---|
| 1 | 2, 5, 6, 7, 9, 10, 12, 15, 17, 19, 22, 35, 36, 38, 40, 42 | 3, 8, 16, 24, 27, 33, 34, 39 |
| 2 | 0, 1, 4, 13, 20, 23, 25, 26, 28, 29, 30, 32, 41, 44, 45, 46 | 11, 14, 18, 21, 31, 37, 43, 47 |

The original sets are $A=A_1\cup A_2$ and $B=B_1\cup B_2$. Choosing a label in each of $B_1,B_2$ excludes all of $A$. For a mixed set, the selected fractional labels thus lie in a single $B_s$, and the eligible integral labels lie in $F_s=A\setminus A_s$.

For each triple from $F_s\cup B_s$ that meets $B_s$, let $i<j<k$ be its labels. Use both U orders $(i,j,k)$ and $(i,k,j)$. Cyclic rotation leaves the trace unchanged, so these cover all U orders up to rotation. Assign the V and W labels independently in all $6\times6$ orders. A single scaled trace nonzero modulo 64 forbids the triple.

The following counts hold separately in each component. AAB denotes two original integral labels and one originally fractional label. ABB and BBB use the same convention. The number of forbidden triples counts each triple once. A witnessing word counts each permitted assignment that gives a nonzero residue.

| Type | Triples tested | Words tested | Forbidden triples | Witnessing words | Nonzero residue |
|---|---:|---:|---:|---:|---:|
| AAB | 960 | 69,120 | 384 | 576 | 32 |
| ABB | 448 | 32,256 | 256 | 576 | 32 |
| BBB | 56 | 4,032 | 0 | 0 | none |

For example, scaled words with the following U, V and W orders have integer trace 32. The factors alternate U, V and W as in the trace formula.

| Component and type | U order | V order | W order |
|---|---|---|---|
| 1 AAB | 0, 3, 1 | 0, 1, 3 | 0, 1, 3 |
| 1 ABB | 0, 3, 8 | 8, 3, 0 | 3, 8, 0 |
| 2 AAB | 2, 11, 5 | 2, 5, 11 | 11, 5, 2 |
| 2 ABB | 2, 11, 14 | 14, 11, 2 | 11, 14, 2 |

### Exhaustion of the surviving subsets

For each of the 255 nonempty choices $J\subseteq B_s$, discard any forbidden triple that contains an unselected B label. Remove $J$ from each remaining triple. An empty obstruction rejects $J$. A singleton deletes its label from $F_s$. A pair prohibits selecting both of its labels.

For a remaining set $L$ of A labels and $a\in L$, partition the admissible subsets according to whether they contain $a$. The branch that omits $a$ removes just $a$ from $L$. The branch that includes $a$ fixes that label and removes it and all its prohibited neighbours from $L$.

These branches are exhaustive and disjoint. Recursing down to the empty set yields the maximum size, the number of subsets at that size, and the total number of admissible subsets.

The results below hold in each component. The last column counts pairs $(J,K)$ where $|J|$ is fixed by the first column and $K\subseteq F_s$ reaches the row maximum. The preceding column counts all such pairs, including $K=\varnothing$.

| Fractional labels selected | Maximum integral labels | All surviving pairs | Pairs at row maximum |
|---:|---:|---:|---:|
| 1 | 10 | 10,208 | 8 |
| 2 | 8 | 6,148 | 24 |
| 3 | 8 | 4,136 | 16 |
| 4 | 8 | 1,090 | 4 |
| 5 | 0 | 56 | 56 |
| 6 | 0 | 28 | 28 |
| 7 | 0 | 8 | 8 |
| 8 | 0 | 1 | 1 |

Each mixed set therefore has size at most 12. Size 12 survives the necessary tests for four sets per component, each with four B and eight A labels. Passing these tests leaves attainment by an actual rational change of basis unresolved.

A B-only set has size at most 16, so an integral set with at least 17 labels lies wholly in $A$. The overall cap is 32, attained at the identity, and $A$ is the sole label set of that size. These conclusions apply to the displayed orbit.

## II. The elementary rank-14 obstruction

### Remainder, coordinate selection and target

Let $T_A=\sum_{t\in A} U_t\otimes V_t\otimes W_t$ and $T_B=T_{444}-T_A$, both over $\mathbb Z$. Each integer entry of $T_A$ is given by the corresponding entry sum of the scaled outer products divided by 4. The remainder has shape $16\times16\times16$. Its core has shape $8\times8\times8$, using the ordered selections

$$
s_0=(0,2,3,4,5,7,9,10),\quad
s_1=(0,1,3,4,5,6,8,9),\quad
s_2=(0,1,2,4,5,6,9,10).
$$

Use the standard basis $e_0,\ldots,e_7$ in each core mode and $e_0^*,\ldots,e_7^*$ for the corresponding dual basis. The core is

$$
(T_{\rm core})_{ijk}=(T_B)_{s_0(i),s_1(j),s_2(k)}
\qquad(0\le i,j,k<8).
$$

The numerical `core` table gives all eight first-mode slices in the order $0,\ldots,7$. Within each matrix, the row is the second-mode index and the column is the third-mode index. The numerical `embedding` table gives three integer $16\times 8$ matrices $D_m$, with $m=0,1,2$, whose rows are indexed by the ambient basis and columns by the core basis.

Let $L_m$ be the $8\times16$ matrix with entry $(L_m)_{ia}=[a=s_m(i)]$. The verifiers check $L_m D_m=I_8$, every entry of the core selection, and the 4,096 entries of

$$
T_B=(D_0\otimes D_1\otimes D_2)T_{\rm core}.
$$

Applying linear maps to the factors of a rank-one term yields a rank-one term or zero. The selection and embedding thus preserve the minimum length in both directions over $\mathbb Z$, and also after reduction modulo 2.

From now on the entries are reduced in $\mathbb F_2=\mathbb Z/2\mathbb Z$. A byte $n\in\{0,\ldots,255\}$ denotes the dual vector $x=\sum_{i=0}^7 x_i e_i^*$ with $n=\sum_i 2^i x_i$. The same encoding is used for primal vectors, replacing $e_i^*$ by $e_i$. The contraction $M_x$ has entry $(M_x)_{jk}=\sum_i x_i(T_{\rm core})_{ijk}$.

The target byte is $19=1+2+16$, so the target is $x_*=e_0^*+e_1^*+e_4^*$. Its contraction adds slices $0,1,4$. In the table the three contributing entries at row 0, column 2 are $0,1,0$. Thus $(M_{x_*})_{0,2}=1$. Encoding each row with column 0 at the least significant bit, the whole matrix has rows $132,122,98,24,132,24,55,156$.

### Equality at fourteen products

Rank over a ring means the smallest number of outer products of vectors over that ring whose sum is the tensor. Suppose the binary core is a sum of $r$ terms $a_t\otimes b_t\otimes c_t$, with all three factors nonzero. For every $x$,

$$
M_x=\sum_{t:\ a_t\cdot x=1} b_tc_t^{\mathsf T}.
$$

Here $a_t\cdot x=x(a_t)=\sum_i (a_t)_i x_i$. If $M_x$ is invertible, at least eight terms occur because each summand has matrix rank one.

The subspace $H=\operatorname{span}_{\mathbb F_2}(3,20,165)$, using the byte convention, has seven nonzero points with invertible contractions. Their labels are $3,20,23,165,166,177,178$. On a three-dimensional binary space a linear form is either identically zero or takes the value 1 at four points. Summing the support sizes on $H\setminus\{0\}$ gives $56\le 4r$, hence $r\ge14$.

At $r=14$ equality holds on every three-dimensional subspace whose seven nonzero points have invertible contractions. Every first factor $a_t$ must restrict to a nonzero linear form on each such subspace. Every contraction at a point of their union uses exactly eight terms.

For a point $x$ in that union, form the $8\times8$ matrices $B_x,C_x$ with the corresponding $b_t,c_t$ as columns in the same order. Since $M_x=B_x C_x^{\mathsf T}$ is invertible, both factors are invertible and $C_x^{\mathsf T}M_x^{-1}B_x=I_8$. In particular, a term active at $x$ must satisfy

$$
c_t^{\mathsf T}M_x^{-1}b_t=1.
$$

### Exhaustion of possible terms

The computation forms $M_x$ for all 255 nonzero $x$ and finds 72 invertible matrices. It builds every three-dimensional subspace of invertible nonzero points by testing triples among those 72 points. Check that the three pair sums and the triple sum are also invertible points, then identify repeated subspaces by their seven nonzero labels. There are 16 subspaces, with 52 distinct points in their union.

Of the 255 nonzero first factors, 89 restrict nontrivially to all 16 subspaces. For each of these $a$ and every $b\ne0$, solve $c^{\mathsf T}(M_x^{-1}b)=1$ at the union points with $a\cdot x=1$. The primary verifier intersects the sets of permitted $c$ as integer bitsets. The oracle solves an affine binary linear system and counts its $2^{8-d}$ solutions when it is consistent with coefficient rank $d$.

The check gives 6,216 triples $(a,b,c)$ satisfying these necessary conditions. Their 41 distinct first factors span a space of dimension 6. The nonzero vectors in the annihilator of this span are the dual vectors with bytes $19,167,180$. Thus all first factors in a putative 14-term decomposition vanish on $x_*$, and the sum for $M_{x_*}$ would be zero. This contradicts its $(0,2)$ entry.

Consequently the binary core has rank at least 15. Reducing an integer decomposition entrywise modulo 2 gives a binary decomposition of at most the same length, so the integer rank is also at least 15. The bounds carry to $T_B$ by selection.

This short argument ends at the rank-14 exclusion. A separate computation of exact rank 17 requires a search ruling out 16 terms and a length-17 decomposition.

## Replay data

The certificate records are derived from the numerical tables below. Under `orbit.components`, each `profiles` row is $[m,k,n,t]$. The mask $m$ selects $J$ using the displayed $B_s$ order, bit 0 first. The remaining entries are the maximum A size $k$, the number $n$ at that size, and the total $t$ including the empty A choice. A rejected mask would have $(k,n,t)=(-1,0,0)$.

The residue arrays index the scaled trace residue from 0 through 63, in type order AAB, ABB, BBB. The oracle derives pair components by graph traversal and counts surviving pairs by iterating A subsets first. The primary verifier derives neighbour lists and branches on A subsets for each B choice.

The primary verifier multiplies dense matrices. The oracle sums sparse closed walks in the trace expansion, with the factors grouped in blocks starting at V.

Under `core`, `spaces` lists the nonzero points in each subspace. `tight` is their union and `eligible_a` contains the first factors whose restrictions are nonzero on every subspace. Each `passing` row gives a first-factor byte and the number of compatible pairs $(b,c)$.

The formula is a row-major, integer-scaled transcription of the Sidebottom collection entry below. The table and proofs can be used offline. The upstream Apache 2.0 license follows the numerical data. [Upstream formula](https://github.com/gsidebottom/mat_mul/blob/a39a5b6cb900de9a6f461277a1b99b5418b37bcd/oblique/base/4x4x4_m48_201.json)

### Table keys

The keys `scheme`, `selection`, `embedding` and `core` use the conventions above. Each row of `blocks` is $[A_s,B_s]$. A row $[a,m]$ of `pair_flags` gives the witnessing order for each edge incident to $a$. Bit $j$ of $m$ is 1 if the witnessing W order is $(a,B_s[j])$ and 0 if it is $(B_s[j],a)$.

## Numerical tables

```json
{
  "scheme": [
    [[0,0,0,0,0,0,0,0,0,2,-2,0,0,0,0,0],[0,0,0,0,2,0,-2,-2,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,-1,0,-1,-1]],
    [[0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,-2],[0,0,0,0,0,0,0,0,-2,2,-2,0,2,-2,2,0],[-1,-1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0]],
    [[0,0,0,0,0,-2,2,2,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,-2,2,2],[0,0,0,0,1,-1,1,0,0,0,0,0,0,0,0,0]],
    [[2,-2,0,-1,-2,2,0,1,-2,2,0,2,0,0,0,0],[0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,2],[1,-1,1,0,1,-1,0,0,0,0,-1,0,1,-1,2,0]],
    [[0,0,-2,-2,0,0,-2,-2,0,0,0,0,0,0,2,2],[0,2,0,0,0,2,0,0,0,2,0,0,0,0,0,0],[0,-1,0,0,0,-1,0,0,0,-1,0,0,0,0,0,0]],
    [[2,0,0,-2,0,0,0,0,-2,0,0,2,-2,0,0,2],[2,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0],[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],
    [[0,0,0,0,0,2,-2,-2,0,2,-2,-2,0,-2,2,2],[2,-2,0,-2,0,0,0,0,0,0,0,0,2,-2,0,-2],[0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0]],
    [[0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0],[0,-2,2,2,0,-2,2,2,0,-2,2,2,0,0,0,0],[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0]],
    [[0,0,0,0,0,0,0,0,0,1,0,0,0,-1,2,2],[0,0,0,0,2,-2,2,0,1,-2,1,0,0,0,0,0],[0,-1,1,-1,-1,-1,0,-2,0,-1,1,-1,0,0,0,0]],
    [[0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,-2,0,0,0,2,0],[1,1,0,1,0,0,0,0,-1,-1,0,-1,1,1,0,1]],
    [[0,0,0,0,2,0,0,-2,2,0,0,-2,-2,0,0,2],[2,-2,0,-2,2,-2,0,-2,2,-2,0,-2,0,0,0,0],[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],
    [[2,-2,0,0,0,0,0,0,0,1,0,0,0,1,0,0],[0,1,0,-1,0,0,2,0,0,0,0,0,0,0,0,0],[0,0,0,0,1,0,1,1,0,0,1,1,-1,0,-1,-1]],
    [[0,0,2,2,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0],[1,-1,1,0,1,-1,1,0,1,-1,1,0,0,0,0,0]],
    [[-2,2,0,2,2,-2,0,-2,2,-2,0,-2,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2],[1,-1,1,0,1,-1,1,0,0,0,0,0,1,-1,1,0]],
    [[0,0,0,1,0,-2,2,1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,-1,2,-1,0,0,-2,2,2],[0,0,0,0,-1,1,-1,0,0,0,0,0,1,1,0,1]],
    [[2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,2,0,0,0,2,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0]],
    [[2,-2,0,-1,2,-2,0,-1,0,0,0,0,-2,2,0,2],[0,-1,0,-1,0,0,0,0,0,2,0,0,0,-2,0,0],[-1,-1,0,-1,-1,-1,0,-2,0,0,0,-1,-1,-1,0,0]],
    [[2,-2,0,-2,0,0,0,0,-2,2,0,2,-2,2,0,2],[0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0],[1,0,1,1,1,0,1,1,0,0,0,0,1,0,1,1]],
    [[2,-2,0,-2,0,0,0,0,-2,1,0,2,-2,1,0,2],[0,1,0,1,2,0,0,0,0,0,0,0,0,0,0,0],[-2,0,-1,-1,-1,0,-1,-1,0,0,0,0,-1,0,-1,-1]],
    [[0,0,0,0,-2,2,0,2,-2,2,0,2,2,-2,0,-2],[0,0,0,0,2,-2,0,-2,2,-2,0,-2,0,0,0,0],[0,1,-1,1,0,1,-1,1,0,0,0,0,0,1,-1,1]],
    [[0,0,0,0,0,0,0,0,-2,0,0,2,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,-2,0,2,2],[-1,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0]],
    [[0,0,0,0,-2,2,0,0,0,1,0,0,0,-1,0,0],[0,-1,0,1,0,-2,2,2,0,-2,2,2,0,0,0,0],[0,0,0,0,0,1,-1,1,0,2,-1,1,0,-1,1,-1]],
    [[0,0,2,2,0,0,0,0,0,0,-2,-2,0,0,-2,-2],[2,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0],[0,0,-1,0,0,0,-1,0,0,0,-1,0,0,0,0,0]],
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,2],[0,0,0,0,2,-2,2,0,2,-2,2,0,0,0,0,0],[0,1,-1,1,0,1,-1,1,0,1,-1,1,0,0,0,0]],
    [[0,0,-2,-2,0,2,-2,-2,0,1,0,0,0,-1,2,2],[0,-2,0,0,0,-2,0,0,1,-2,1,0,0,0,0,0],[0,-1,0,0,1,-1,0,0,0,-1,0,0,0,0,0,0]],
    [[0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0],[0,0,0,0,2,0,-2,-2,2,0,-2,-2,0,0,0,0],[0,-1,1,-1,0,0,0,0,0,1,-1,1,0,-1,1,-1]],
    [[2,-2,0,0,2,-2,0,0,0,0,0,0,-2,2,0,0],[0,-2,0,0,0,0,0,0,0,2,0,0,0,-2,0,0],[0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,-1]],
    [[0,0,0,0,0,0,0,0,0,1,-2,0,0,-1,0,0],[0,0,0,0,2,0,-2,-2,1,0,-1,-2,0,0,0,0],[0,-1,1,-1,0,0,0,0,0,1,-1,1,1,-1,2,0]],
    [[0,0,0,0,0,0,0,0,0,0,0,0,0,-2,2,2],[0,0,0,0,2,-2,2,0,0,0,0,0,0,0,0,0],[0,0,0,0,1,0,1,1,0,0,0,0,0,0,0,0]],
    [[2,-2,0,0,-2,2,0,0,-2,2,0,0,0,0,0,0],[0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,2],[0,0,0,0,0,0,1,0,0,0,1,0,0,0,-1,0]],
    [[0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0],[2,-2,2,0,0,0,0,0,-2,2,-2,0,2,-2,2,0],[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0]],
    [[0,0,0,0,2,-2,0,-2,2,-1,0,-2,-2,1,0,2],[0,-1,0,-1,2,-2,0,-2,2,-2,0,-2,0,0,0,0],[0,0,-1,1,0,1,-1,1,0,0,0,0,0,1,-1,1]],
    [[0,2,-2,-2,0,2,-2,-2,0,0,0,0,0,-2,2,2],[0,2,0,0,0,2,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0]],
    [[0,0,0,1,0,0,0,-1,2,0,0,-2,0,0,0,0],[-2,1,0,1,0,0,0,0,0,0,0,0,-2,0,2,2],[-1,1,-1,0,0,0,0,0,0,0,-1,0,0,0,0,0]],
    [[0,0,2,0,0,2,-2,0,0,1,-2,0,0,-1,0,0],[0,0,0,2,0,0,0,2,-1,0,1,2,0,0,0,0],[0,1,0,0,0,0,0,0,0,-1,0,0,1,1,0,0]],
    [[0,0,0,0,2,-2,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,-2,2,2,0,-2,2,2,0,0,0,0],[0,0,0,0,0,1,-1,1,0,1,-1,1,0,-1,1,-1]],
    [[0,0,2,0,0,0,0,0,0,0,-2,0,0,0,-2,0],[2,0,0,0,0,0,0,0,-2,0,0,0,2,0,0,0],[0,0,0,1,0,0,0,0,0,0,0,-1,0,0,0,1]],
    [[0,0,2,1,0,0,0,1,0,0,-2,0,0,0,-2,-2],[2,0,0,0,0,0,0,0,-1,0,-1,0,2,0,0,0],[0,0,1,-1,0,0,1,0,0,0,1,1,0,0,0,-1]],
    [[0,0,0,0,0,2,-2,0,0,2,-2,0,0,-2,2,0],[2,-2,0,-2,0,0,0,0,-2,2,0,2,2,-2,0,-2],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]],
    [[0,0,0,1,0,0,0,1,0,0,0,0,2,0,0,-2],[2,-1,0,-1,0,0,0,0,-2,2,-2,0,2,-2,2,0],[1,1,0,1,0,0,0,0,0,0,0,-1,0,0,0,0]],
    [[2,-2,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0],[0,0,0,0,-1,0,-1,-1,-1,0,-1,-1,1,0,1,1]],
    [[0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0],[2,0,-2,-2,0,0,0,0,0,0,0,0,2,0,-2,-2],[0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0]],
    [[0,0,0,0,0,-2,2,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,2,-2,-2,0,-2,2,2],[0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,0,-1]],
    [[0,0,-2,-1,0,0,0,-1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,-1,0,-1,0,0,0,2,0],[2,0,1,1,1,-1,1,0,0,-2,1,-1,1,1,0,1]],
    [[0,-2,2,0,0,2,-2,0,0,2,-2,0,0,0,0,0],[0,0,0,2,0,0,0,2,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0]],
    [[0,0,2,0,0,0,-2,0,0,0,-2,0,0,0,0,0],[0,0,0,2,0,0,0,2,0,0,0,2,0,0,0,0],[0,-1,0,0,0,0,0,0,0,1,0,0,0,-1,0,0]],
    [[2,-2,0,-2,2,-2,0,-2,0,0,0,0,-2,2,0,2],[0,0,0,0,0,0,0,0,0,2,0,0,0,-2,0,0],[1,1,0,1,1,1,0,1,0,0,0,0,1,1,0,1]],
    [[0,0,0,-1,0,2,-2,-1,0,2,-2,0,0,-2,2,2],[2,-2,0,-2,0,0,0,0,-1,2,-1,0,2,-2,0,-2],[0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,-1]]
  ],
  "blocks": [
    [[2,5,6,7,9,10,12,15,17,19,22,35,36,38,40,42],[3,8,16,24,27,33,34,39]],
    [[0,1,4,13,20,23,25,26,28,29,30,32,41,44,45,46],[11,14,18,21,31,37,43,47]]
  ],
  "pair_flags": [
    [0,226],
    [1,29],
    [2,90],
    [4,226],
    [5,165],
    [6,90],
    [7,165],
    [9,90],
    [10,165],
    [12,90],
    [13,29],
    [15,165],
    [17,165],
    [19,165],
    [20,29],
    [22,90],
    [23,226],
    [25,226],
    [26,29],
    [28,226],
    [29,29],
    [30,29],
    [32,226],
    [35,165],
    [36,90],
    [38,90],
    [40,165],
    [41,29],
    [42,90],
    [44,226],
    [45,226],
    [46,29]
  ],
  "selection": [
    [0,2,3,4,5,7,9,10],
    [0,1,3,4,5,6,8,9],
    [0,1,2,4,5,6,9,10]
  ],
  "embedding": [
    [[1,0,0,0,0,0,0,0],[-1,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,-1,-1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,1,0,0,-1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[0,0,-1,0,0,1,0,0],[0,-1,1,1,1,1,0,0],[1,0,0,0,0,0,-1,0],[-1,0,0,1,0,0,2,1],[-1,1,-1,0,-1,-1,2,1]],
    [[1,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,-1,1,0,1,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[0,-1,1,0,1,1,1,0],[0,-1,1,0,1,1,0,0],[1,0,0,0,0,0,0,0],[0,0,0,0,1,0,0,-1],[-1,1,-1,0,-2,-1,-2,0],[0,2,0,-1,-3,-1,0,1]],
    [[1,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[1,0,-1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,1,1,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[-1,0,1,1,1,0,0,0],[0,0,1,0,1,0,-1,-1],[0,0,0,0,1,0,-1,0],[0,0,1,0,0,0,0,-1],[1,-1,-1,-1,1,1,-1,-1]]
  ],
  "core": [
    [[0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,0,-1,0,-1],[-2,0,-1,-1,0,-1,0,0],[0,0,0,0,0,0,0,0],[0,0,0,1,0,1,0,1],[0,0,0,0,0,0,0,0],[-1,-1,0,-1,-1,0,0,0]],
    [[0,0,1,0,0,1,0,1],[0,-1,0,1,-1,0,-1,0],[0,1,0,0,0,0,-1,0],[0,0,0,0,0,0,0,0],[0,-1,0,1,-1,0,-1,0],[0,0,0,0,0,0,0,0],[1,0,0,0,0,0,0,0],[0,-1,0,1,-1,0,-1,0]],
    [[1,0,1,0,0,1,0,1],[0,-1,0,1,-1,0,-1,0],[0,0,0,0,0,0,0,0],[2,0,1,1,0,1,0,0],[0,-1,0,1,-1,0,-1,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[1,0,0,1,0,0,-1,0]],
    [[0,0,0,0,0,0,0,0],[0,1,0,0,1,0,1,0],[0,1,0,0,0,1,-1,1],[0,0,-1,0,1,-1,0,0],[0,0,1,0,0,0,2,-1],[0,0,0,0,-1,1,-2,1],[0,0,-1,0,1,-1,0,0],[-1,-1,1,-1,-1,0,2,-1]],
    [[0,0,0,0,0,-1,0,0],[0,0,0,-1,0,1,0,0],[0,0,0,0,0,0,0,-1],[0,0,1,0,-1,1,0,0],[0,1,-1,-1,1,0,-1,1],[0,0,0,0,1,-1,2,-1],[0,-1,1,0,-1,1,0,0],[1,2,-1,1,1,0,-1,1]],
    [[0,1,0,0,0,1,0,0],[0,-2,0,1,-1,-1,-1,0],[0,-1,0,0,0,-1,0,0],[0,0,1,0,-1,1,0,0],[0,-1,-1,1,0,-1,-1,0],[0,0,0,0,0,0,0,0],[0,0,1,0,-1,1,0,0],[1,0,-1,1,1,-1,-1,0]],
    [[0,0,0,0,0,-1,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,-1],[-1,-1,1,-1,-1,0,0,0],[0,1,-1,0,1,0,0,0],[0,0,0,0,0,0,0,1],[0,-1,1,0,-1,1,0,0],[0,1,-1,0,1,-1,0,0]],
    [[0,0,-1,0,0,0,0,-1],[0,0,0,0,0,-1,0,0],[0,-1,0,0,0,-1,1,0],[0,1,-1,0,0,0,-1,1],[0,0,0,0,0,0,0,0],[0,-1,1,0,0,0,1,-1],[0,1,0,0,0,0,-1,1],[0,0,0,0,0,1,0,0]]
  ]
}
```

## Upstream formula license

```text

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
```
