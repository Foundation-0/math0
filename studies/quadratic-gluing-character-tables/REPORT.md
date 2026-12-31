# Products on faces and integrality at a quadratic step

A table of odd integers has integral Walsh coefficients exactly when its products over coordinate faces through the origin obey a family of divisibility tests. Comparing these products one bit further gives an optimal colouring for joining two integral tables in the multiquadratic tower argument.

## Statement

Write $X=\mathbf F_2^n$ and $N=2^n$. Identify a vector with the subset of coordinates where it is one. For a table $u$ on $X$ use the unnormalised Walsh sums and the face products

$$
H_u(r)=\sum_{x\in X}(-1)^{r\cdot x}u(x),
\qquad
P_u(S)=\prod_{x\subseteq S}u(x).
$$

Call $u$ integral if $N$ divides every $H_u(r)$. Thus the Fourier coefficients $H_u(r)/N$ are integers. Call it normalised if each $u(x)$ is $1$ modulo four. All products here are unsigned. Only the coordinates in $S$ vary on the face, so it has $2^{|S|}$ entries.

**Relative product theorem.** Let $u,v$ be odd at every entry and assume $u$ integral. For every integer $k\ge0$,

$$
\begin{aligned}
& H_v(r)\equiv H_u(r)\pmod{2^{n+k}} \quad\text{for every }r\\
&\quad\Longleftrightarrow\quad
 P_v(S)\equiv P_u(S)\pmod{2^{|S|+k}}\quad\text{for every }S .
\end{aligned}
$$

Taking $u=1$ and $k=0$ shows that $v$ is integral exactly when $P_v(S)\equiv1\bmod 2^{|S|}$ for every $S$. When $v$ is normalised the conditions through dimension two hold automatically. In dimension three only the full product remains.

At degree sixteen the whole product can pass while a smaller face fails. Set the labels at the empty set and the first singleton to $5$ and $13$, respectively, and all others to $1$. The full product is $65\equiv1\bmod16$. The triple omitting the first coordinate has product $5\not\equiv1\bmod8$.

**Joining two halves.** On $\mathbf F_2\times X$ put $v$ on the zero half and $w$ on the one half. Suppose both halves are integral and normalised. For each $S$ with $d=|S|\ge2$, define

$$
b_v(S)=\frac{P_v(S)-1}{2^d}\bmod 2 .
$$

The joined table is integral if and only if $b_v=b_w$. A colour means any label assigned to a table before seeing its partner. Require that equal labels always imply integrality of the join. Among all such assignments, the least number of colours is

$$
2^{\,2^n-n-1}.
$$

This minimum holds on the full domain of normalised integral tables. No assumption on how colours are computed enters the lower bound.

## Why the relative test works

Let $L_k(n)$ denote the tables $a$ whose sums $H_a(r)$ are all divisible by $2^{n+k}$. Write $a_0,a_1$ for the halves, and $\Delta a=a_1-a_0$. Splitting the Walsh sums into sums and differences gives

$$
a\in L_k(n+1)
\iff a_0\in L_k(n),\quad\Delta a\in L_{k+1}(n).
$$

The two Walsh sums are $H_{a_0}+H_{a_1}$ and $-H_{\Delta a}$. Their sum gives $2H_{a_0}$. In the reverse direction use $2H_{a_0}+H_{\Delta a}$ and $-H_{\Delta a}$. Both halves belong to $L_k(n)$ whenever $a$ belongs to $L_k(n+1)$.

Suppress the dimension when it is fixed. These additive groups decrease with $k$, and $2L_k\subseteq L_{k+1}$. The following multiplication rules account for the extra bit.

1. $L_j L_k\subseteq L_{j+k}$ for pointwise products. Induct on the dimension using $\Delta(ab)=a_1\Delta b+b_0\Delta a$. In dimension zero this is multiplication of divisibilities.

2. If $a\in L_0$ is odd everywhere and $ab\in L_k$, then $b\in L_k$. First cancel $a_0$ by induction. Subtract $b_0\Delta a$ from the product difference, then cancel $a_1$ at level $k+1$. The scalar case uses cancellation of odd factors modulo powers of two.

3. If $t\in L_k$ is even everywhere, then $t^2\in L_{k+1}$. Multiplication proves this for $k\ge1$. For $k=0$ induct on dimension. The upper difference is $(\Delta t)(2t_0+\Delta t)\in L_2$. The lower square belongs to $L_1$ by induction, starting with an even scalar.

Induct on $n$ in the relative theorem, allowing every $k$ at once. At dimension zero the two tests coincide. In the induction step the faces omitting the new coordinate give $t=v_0-u_0\in L_k$. The other faces compare $v_0v_1$ with $u_0u_1$ at level $k+1$ by induction, since $u_0u_1$ is odd and integral.

The identity that connects the two tests is

$$
v_0v_1-u_0u_1
= v_0\Delta(v-u)+t(u_1+u_0)+t^2 .
$$

Here $u_1+u_0=2u_0+\Delta u$ belongs to $L_1$, and $t$ is even. The last two terms lie in $L_{k+1}$. The first factor $v_0=u_0+t$ is odd and integral, so cancellation leaves exactly $\Delta(v-u)\in L_{k+1}$. The splitting formula proves both directions.

The even square matters. With $u=(5,1,1,1,1,1,1,1)$ and $v=u+4$, the difference of the sums passes at $k=2$, but the full products differ by $9\cdot5^7-5\equiv16\bmod32$. Here $u$ fails integrality. Oddness also matters. The zero table and $(0,0,0,2)$ have identical face products and different integrality.

## The exact number of colours

The splitting formula says an integral first half $v$ joins $w$ exactly when $w-v\in L_1$. Apply the relative theorem at $k=1$. Each product of an integral half already equals one modulo $2^d$. Comparing the next bit gives the stated colour. Normalisation fixes that bit for $d=0,1$.

More generally, fix an integral normalised $u$ and consider normalised $v$ with $v-u\in L_k$. They are integral. Their next bits are

$$
b_{u,k}(v,S)=
\frac{P_v(S)-P_u(S)}{2^{k+|S|}}\bmod 2.
$$

For two such tables $v,w$, equality of these bits for all $S$ is equivalent to $w-v\in L_{k+1}$. Indeed the current residues agree, so the bits match exactly when the products agree modulo the next power. Apply the relative theorem with reference $v$.

**Independence.** Choose arbitrary bits $e(S)$ where $k+|S|\ge2$ and zero elsewhere. Prescribe

$$
P_v(S)\equiv P_u(S)+2^{k+|S|}e(S)
\pmod {2^{n+k+1}}
$$

simultaneously for every $S$. All targets are one modulo four. Such targets can always be realised. In order of increasing size of $S$, divide the target by the product of labels on the proper subsets of $S$ modulo the common modulus. Each divisor is odd and each quotient has a representative one modulo four.

The formal construction splits the target list into halves $p_0,p_1$. It constructs the first half from $p_0$ and the second from $p_1/p_0$. Starting with $i_0=1$, the iteration $i_{j+1}=1+(1-a)i_j$ inverts odd $a$ modulo $2^{j+1}$ because its error gains a factor $1-a$ at every step.

The resulting $v$ agrees at level $k$ and has exactly the chosen next bits. At $k=0$ with reference one this gives an explicit table for each colour. Any assignment merging two distinct colours would give equal labels to two representatives whose join fails. Counting subsets other than the empty set and singletons gives the minimum.

At $k=1$ only the empty set is excluded, leaving $2^n-1$ bits. At $k\ge2$ all $2^n$ positions are free. The proof of independence works around any integral normalised reference at each level.

## What changes in the subtower argument

The source is *Artin twists and the equivariant Birch and Swinnerton-Dyer conjecture*, 25 December 2026 edition, revision `0364b3e06d1c3b91010358658966a9ae79491f15`. Line references are to its manuscript source.

| Lines | Input from the paper |
| --- | --- |
| 14299–14322 | Under the Selmer and splitting hypotheses the point lattice is locally free of rank one. |
| 14468–14498 | Membership of the rational average can be tested by signed character sums. |
| 14530–14568 | Signs make the units one modulo four. The average generates a normal basis exactly when integral. The paper gives the product test at degree eight. |
| 14600–14624 | The choices can be made consistently across layers. |
| 14662–14717 | A quadratic step uses integrality on the new character coset. The induction colours a coset by all residues modulo twice the size of the old space. |

For a character space $W$ of dimension $n$, the induction has integral tables $v_z(x)=u_{z+x}$ on $W$ for every nonzero $z$ in an auxiliary space disjoint from $W$. Fix a basis of $W$ and colour each $z$ by $b_{v_z}$. Apply the same finite unions theorem used in the paper to get an infinite subspace monochromatic away from zero.

Split off a direction $y$ from that subspace. For each nonzero $z$ in its complement, the next table has halves $v_z$ and $v_{z+y}$. Both indices are nonzero and have equal colours. The join theorem gives integrality, which is the induction condition. No estimate for a finite version of the infinite subspace theorem is claimed.

The paper uses units in the ring of 2-adic integers. At level $k$ all congruences depend only on the entries modulo $2^{n+k}$. Use representatives modulo $2^{\max(2,n+k)}$ to preserve sign normalisation too. The arithmetic application therefore uses the finite theorem without a limiting argument.

**Sharpness of separate residues.** For $n\ge2$ and any integral normalised $u$, add $N$ at any one entry. All Walsh sums change by $\pm N$. The altered half stays integral and normalised but fails to join $u$. Reducing the modulus from $2N$ to $N$ at even one position can lose information needed for a join.

Conversely, adding four to every entry changes all residues modulo $2N$ and changes only the constant Walsh sum, by $4N$. The join succeeds. Thus the compressed colour strictly reduces the distinctions made by the full residue vector at every rank from two onward.

**Counting the old colours.** Modulo $2^{n+1}$ the map from normalised entries to face products is bijective by the division argument. Integrality restricts each product independently to one modulo $2^{\max(2,d)}$. For $n\ge1$ the number of bits in the set of possible integral residue tables is

$$
\sum_{d=0}^n\binom nd(n+1-\max(2,d))
=(n+2)(2^{n-1}-1).
$$

The identity follows by counting all subsets and the subsets containing each coordinate. Each free colour bit fixes one of the available bits of its product, so each colour has equally many preimages. This count concerns all integral inputs permitted by the induction condition.

## Prior work and verification boundary

**N0.** The signed sum test and tower construction are in the source. For the necessary product congruence, [Mossinghoff, Pigno and Pinner, Lemma 1.1 and equation (6)](https://arxiv.org/pdf/1805.05450) generalise De Silva and Pinner, Lemma 2.1. An odd group determinant of an elementary abelian group of order $2^d$ is one modulo $2^d$.

Indeed the Walsh inverse of an integral table supplies integer coefficients of a polynomial in signs. Fixing some signs to one gives such a polynomial on each face. Its product over the remaining signs is the corresponding group determinant. This gives the necessary direction without the relative argument.

**N1.** The absolute converse also follows by counting. The character matrix has Smith factors $2^d$ with multiplicities $\binom nd$ as in the paper, lines 14399–14410. Modulo $2^n$ the image has size $2^{\sum_d(n-d)\binom nd}$. For $n\ge1$ half of it is odd because all coordinates have the same parity and the constant one is in the image.

The odd tables satisfying the product tests have the same count. The empty face has $2^{n-1}$ choices. Each other face of dimension $d$ has $2^{n-d}$ choices. Odd labels are recovered uniquely by successive division. Necessity and equal counts give sufficiency. The formal proof uses the direct induction instead.

**N2 candidate.** The proposed contribution is the relative equivalence for all precisions with independent next bits and the resulting optimal colouring for the specified quadratic step. The general class group problem has a longer history, including [Fröhlich, 1969](https://doi.org/10.1112/S002557930000810X). Priority for the present formulation has not been established.

| Formal statements | Coverage |
| --- | --- |
| `walshMixed`, `foldStep`, `relativeWalsh` | Splitting, the product identity with cancellation, and the relative theorem |
| `productCriterion`, `joinNormalized` | Absolute test and joining rule |
| `prescribe`, `uniform`, `independentBits` | Construction, fixed modulus equivalence and independence |
| `precisionColour`, `sharpJoin`, `joinColour` | Higher precision and the exact pair test |
| `shadeRange`, `shadeOnto`, `optimalColour`, `sharpCount` | Available masks, explicit representatives, separation and bit count |
| `oneLabelSharp`, `strictGain` | Individual precision and strict reduction |

All 132 named theorems replay without axioms. The count includes arithmetic lemmas. The conversion from independent bits to a number of colours, the old residue count and the application of the paper's arithmetic and infinite subspace results are written deductions. The proof makes no claim that arbitrary input tables arise in a fixed tower.

The independent verifier sums a dense sign matrix and enumerates subsets directly. It builds examples by adding multiples of the indicators $1_{S\subseteq x}$, independently of the recursive division proof. Exact rational inversion checks the sampled integral inputs. The finite comparisons test the implementation and examples.
