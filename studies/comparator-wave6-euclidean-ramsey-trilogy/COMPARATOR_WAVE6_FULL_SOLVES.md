# Three exact-scale Euclidean Ramsey proofs

All three assertions below hold. The proofs are mathematical. The Lean 4 plans are
`uncompiled_source`. The finite computations exercise the constructions and their
failure modes. No finite test is used to infer a universal coloring theorem.

The transitive case uses §1 alone. The other two use §1 to remove the colors
of coordinate permutations, §2 to fix the scale, and §§3-5 to construct the
coordinates. Section 6 applies the results to the three declarations.

Upstream is [openai/math](https://github.com/openai/math). The algebra and
two-scale strategy draw on [A classification of finite Euclidean Ramsey
configurations, §§2-5 and 7](https://github.com/openai/math/blob/main/preprints/A-classification-of-finite-Euclidean-Ramsey-configurations-September-23-2026/paper.pdf).
The letter splitting and stabilizer construction come from
[Pálvölgyi, Transitive sets and Graham's radius conjecture, §3](https://hexagonmath.org/pdf/2611.00890v1#page=4).
We prove the needed implications below, including a direct induction on color
profiles, a finite lifting argument and a discrete convolution proof. Neither
the classification theorem nor a theorem on transitive configurations is
assumed.

## Source and conventions

The following are the theorem headers through `:= by`, with their original
line breaks. The following line in each source is its placeholder proof.
Paths are relative to `refs/ComparatorChallenges/`.

**EuclideanRamseyTransitive.lean:19-24**

```lean
theorem subset_of_finite_transitive_ramsey {s t D : ℕ}
    (a : Fin s → Space D) (y : Fin t → Space D)
    (hs : 0 < s) (ha : Function.Injective a) (_hy : Function.Injective y)
    (htrans : ∀ i j : Fin t, ∃ σ : Equiv.Perm (Fin t),
      (∀ k l : Fin t, dist (y (σ k)) (y (σ l)) = dist (y k) (y l)) ∧ σ i = j)
    (hsub : Set.range a ⊆ Set.range y) : Ramsey a := by
```

**EuclideanRamseyQuadratic.lean:31-37**

```lean
theorem spherical_quadraticIndependent_ramsey_all {s d : ℕ}
    (a : Fin s → Space d) (ha : Function.Injective a)
    (hspan : affineSpan ℝ (Set.range a) = ⊤)
    (hsphere : ∃ c : Space d, ∃ r : ℝ, ∀ i, dist (a i) c = r)
    (hrows : LinearIndependent (Coeff a)
      (fun i : Fin s => fun q : Option (Fin d) × Option (Fin d) =>
        augmented a i q.1 * augmented a i q.2)) : Ramsey a := by
```

**EuclideanRamseyCircle.lean:21-23**

```lean
theorem at_most_five_circle_points_ramsey {s : ℕ} (a : Fin s → Space 2)
    (hs : 0 < s) (hs5 : s ≤ 5) (ha : Function.Injective a)
    (hsphere : ∃ c : Space 2, ∃ r : ℝ, ∀ i, dist (a i) c = r) : Ramsey a := by
```

In all three files the ambient space is Euclidean with its real inner product.
The common definitions occur at Transitive lines 7-15, Quadratic lines 9-17
and Circle lines 8-16. For clarity, here they are from the first file.

```lean
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def Congruent {s d D : ℕ} (a : Fin s → Space d) (b : Fin s → Space D) : Prop :=
  ∀ i j, dist (b i) (b j) = dist (a i) (a j)

def Ramsey {s d : ℕ} (a : Fin s → Space d) : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ D : ℕ, 1 ≤ D ∧
    ∀ c : Space D → Fin r, ∃ b : Fin s → Space D,
      Congruent a b ∧ ∃ k : Fin r, ∀ i, c (b i) = k
```

Thus the dimension must precede the coloring. We concatenate vectors in
orthogonal coordinate blocks and can append one zero coordinate throughout.
An equality of squared distances gives the required equality by nonnegativity.
For zero or one label use dimension one, the all-zero map and the color of zero.

## 1. A finite orbit lemma

**Claim.** Let a finite group act by distance-preserving permutations on a
finite nonempty family of labels with vectors in a fixed Euclidean space.
For every positive number of colors there is a positive dimension in which
every coloring admits a distance-preserving image of the family colored
constantly on each orbit. Different orbits may have different colors.

### Words and independent slots

Write $U(G,X)$ for the following statement about a finite left action on a
finite nonempty alphabet. There is an integer $b>0$ such that for every
$r\ge1$ some length $N$ works for every coloring of $X^N$ with at most
$r$ colors. One can choose a word $F(x)$ of length $N$ with exactly
$b$ active places so that the color of $F(x)$ is constant on each orbit.
An active place is an expression $hx$ with $h\in G$, and other places
are constants in $X$. We count active expressions even for trivial actions.
We may also require constancy only on specified orbits.

Suppose the one-word result holds, possibly only on specified orbits.
In any prescribed number $L\ge1$ of consecutive slots we can choose such
fillings independently so that the concatenated color is unchanged by each
allowed replacement of a slot argument, with arbitrary other arguments.
For $j=1,\ldots,L$, reserve a length $N_j$ for
$$
 r^{\,|X|^{N_1+\cdots+N_{j-1}+L-j}}
$$
colors. Work backwards. Color each raw word in slot $j$ by its list of
colors over all earlier raw words and all later individual arguments passed
through their already chosen fillings. This list fits the reserved number
of colors. Applying the one-word result preserves all later invariances
because those held for arbitrary earlier words. Changing the slots one by
one proves the assertion for simultaneous changes. The activity in every
slot is the same $b$, regardless of the profile size. The lengths are
reserved before the coloring. The fillings may differ across slots.

Two consequences will be used repeatedly.

* **Combining orbits.** Suppose we have a filling result on some old orbits
  with count $b$, and one on a new orbit with count $b'$. Reserve the
  outer length $L$ for the new orbit at $r$ colors. Apply the old result
  in $L$ slots and give $X^L$ the resulting color. Choose the outer
  filling for the new orbit. Its fixed letters agree on old orbits and
  each active letter stays in the relevant old orbit. The composition
  works on all orbits considered, with count $bb'$. A result for the left regular action
  of $G$ gives the single-orbit result on $Gx_0$ by pulling
  colors back along $g\mapsto gx_0$, then changing constants accordingly
  and using $hx$ for $hg$. This formula is defined on all of $X$.
  Iteration gives $U(G,X)$.
* **Extensions.** If $H\triangleleft G$, use the quotient result on
  the alphabet of $H$-orbits to reserve an outer length. Use the
  $H$-result on $X$ in those slots. The induced color descends to
  the quotient alphabet in every slot. Lift the resulting outer constants
  and group elements to representatives in $X$ and $G$. Each lifted
  active expression projects correctly by normality. This proves the
  $G$-result with the product of the two counts. In particular a direct
  product of groups having the assertion for all actions has it too.

The trivial group uses one active place. For the order-two group with
generator $\tau$, treat a two-element orbit $\{a,b\}$ by coloring the
$r+1$ words having one $b$ among $a$'s. Two agree in color. In the
two exceptional places put $x,\tau x$, and keep $a$ elsewhere. This
uses exactly two active places. Singleton orbits need no condition. Combining
orbits proves the order-two result.

### Induction for symmetric groups

Assume all actions of $S_k$ have the property, where $m=k+1\ge2$.
The base $S_1$ is trivial. First prove an auxiliary assertion for
templates of length $m$. For a template $w$ on its alphabet of occurring
letters, there is a positive integer $b_w$, independent of the palette,
such that for every palette we can reserve an output length guaranteeing a
monochromatic substitution on **all rearrangements** of $w$. An ordinary
substitution uses constants and the variables $z_1,\ldots,z_m$, each
variable occurring exactly $b_w$ times. Here monochromatic means that
all the resulting output words get one color.

The constant template uses the identity. Build the desired template by
splitting one letter class at a time. Let $a,b$ be two letters of the
refined template $w$ identified by the merger $\eta$ to the preceding
template. Delete one occurrence of each to obtain a fixed word $v$ of
length $m-2$. For a rearrangement $z$ use the pair of length-$k$ words
$$
 L_j(z)=\big((z_1,\ldots,\widehat{z_j},\ldots,z_m),\ z_j v\big).
$$
The unordered pair of their multisets depends only on $\eta(z_j)$.
Indeed the cases $a,b$ give the multisets of $av,bv$ in opposite
orders. For any other letter the deleted letter is known. Choose one such
representative pair per merged letter.

Let $P=(S_k\times S_k)\rtimes C_2$ act on the alphabet $X$ of all pairs of
length-$k$ words over the refined alphabet by
permuting within each half and optionally swapping halves. Its orbits are
exactly the unordered pairs of multisets. The extension argument gives
$U(P,X)$ on this alphabet with a count $h>0$. Each active output pair,
when flattened, uses all $2k$ input positions once.

Reserve the old template's length $L$ for the given palette, then reserve
the $L$ pair slots above. The final ordinary word length is
$2k\sum_j N_j$. Given a color on that length, flatten the slots to
induce a color on their product and apply the slot argument. Pull the color
back to merged words of length $L$ by the representatives. Choose the old
substitution. At each old fixed letter feed its representative to that slot.
At each old occurrence of variable $j$ feed $L_j(z)$. The slot result
gives exactly the color of the old substitution at $\eta(z)$, hence one
color throughout. Each of the $m b_{\eta(w)}$ old variable occurrences
now uses **every** input variable once before the $h$ repetitions. Thus
$b_w=m b_{\eta(w)}h$. This proves the assertion, in particular for the
template of $m$ distinct letters.

To close the induction let $H$ fix $m$ in $S_m$ and act by left
multiplication on $S_m$. By induction this action has the property.
Its orbits are indexed by $\gamma^{-1}(m)$, since equal indices mean
$\gamma'\gamma^{-1}\in H$. Put $s_j=(j\ m)$, with $s_m=1$.
Reserve the distinct template's length, then the $H$-slots at that length.
Use representatives $s_j$ to color the words of orbit indices. In the
resulting monochromatic template substitution replace a fixed letter $j$
by $s_j$ and each occurrence of variable $j$ by $s_j\pi$, before
applying the slot fillings. Their indices are exactly the substitution on
$(\pi^{-1}(1),\ldots,\pi^{-1}(m))$. Thus all $\pi$ give the same color.
Every active inner position above a variable is left multiplication of
$\pi$ by a fixed permutation. Their count is $m b_w b_H>0$.
This proves the regular case and hence all actions of $S_m$.

For a general finite group enumerate its elements $g_1,\ldots,g_m$.
In the distinct template substitution relabeled by these elements use
$(g_1g,\ldots,g_mg)$ as input. These are rearrangements and give a
regular filling with $m b_w$ active positions. Transfer to all actions
as above. This step does not assume the property passes to subgroups.

**Geometric conclusion.** For vectors $y_x\in\mathbb R^d$ pull the
given coloring back to words via the concatenation of their vectors scaled
by $1/\sqrt b$, with one trailing zero. The dimension $Nd+1$ is fixed
before any coloring. In the resulting filling each active position
contributes $\|y_x-y_{x'}\|^2/b$ and each constant contributes zero.
This proves the claim.

## 2. Switching scales after finding a line

For every nonempty finite alphabet
and palette some length forces a monochromatic family of words with a
nonempty set of positions occupied by the same variable letter, all other
letters fixed. For one letter take length one. For more letters merge
$a,b$. With $R$ colors a slot of length $R$ permits a substitution
equalizing the colors at $a,b$ with an unspecified positive number of
ordinary occurrences of the variable. Compare the $R+1$ words
$a^j b^{R-j}$ and put the variable in the differing interval of two
equally colored words. Use the backwards profile argument in as many
slots as the merged alphabet's line length, allowing the counts to differ
here. The induced coloring descends through the merger. Lift its line by
representatives at fixed places and use the full variable in each variable
slot. At least one occurrence survives. This proves the fact by induction.

Suppose for arbitrarily small $q>0$ we have vectors $f_i,g_i$ of one
common finite length, with $g_i$ a coordinate permutation of $f_i$ for
each label separately, and
$$
 \|f_i-f_j\|^2=D_{ij},\qquad \|g_i-g_j\|^2=qD_{ij},
 \qquad D_{ij}=\|a_i-a_j\|^2 .
$$
Given $r$, choose a line length $n$ on the labels, then $q<1/n$.
Partition $[0,1]$ at the numbers
$$
 \alpha_t=(1/t-q)/(1-q),\qquad 1\le t\le n.
$$
They lie in $(0,1]$, with $\alpha_1=1$. For a word of length $n$
concatenate, for each position with letter $i$ and each interval of
length $l$, the block $\sqrt l\, f_i$.
Take the finite union of the orbits of these vectors under **independent**
coordinate permutations in every block. Apply §1 to this finite family
and color each word by the image of its initial vector.

Find a monochromatic line with $t$ variable positions. In each variable
position only, for every interval to the right of $\alpha_t$, switch to
$\sqrt l\,g_i$ using its allowed permutation. Each word stays in its
own orbit, so the images retain the common color. The squared distance of
two switched vectors is
$$
 t\big(\alpha_t+q(1-\alpha_t)\big)D_{ij}=D_{ij}.
$$
The orbit embedding preserves that distance. There is no post-coloring
rescaling, and the dimension was chosen for the full finite union before
the line was known.

## 3. From independent rows to a rational tensor

Assume from here through §5 that the points are on a common sphere, that
$s\ge2,d\ge1$, and that the rows $(p_{i\alpha}p_{i\beta})_{\alpha,\beta}$
are independent over the reals, where $p_i=(1,a_i)$. No spanning
assumption is needed.

Let $B=\mathbb R\otimes_{\mathbb Q}\mathbb R$, a commutative ring,
and write $m(x\otimes y)=xy$ for the multiplication homomorphism.
Let $D_{i,(\alpha,\beta)}=p_{i\alpha}\otimes p_{i\beta}$. The sphere
equations give a real column $h$ indexed by ordered pairs, the flattened
matrix
$$
 \begin{pmatrix}\|c\|^2-r^2&-c^T\\ -c&I_d\end{pmatrix},
 \qquad m(D)h=0.
$$
Choose an insertion matrix $J$ selecting $s$ columns such that
$M=DJ$ has $\delta=m(\det M)\ne0$, by real row rank. Lift $h$
entrywise to $b=h\otimes1$. Then
$$
 z=(\delta^{-1}\otimes1)\big((\det M)b-J\operatorname{adj}(M)Db\big)
$$
has $Dz=0$ by the adjugate identity and $m(z)=h$ because the
correction multiplies to zero. Only the real number $\delta$ was
inverted. The determinant in the tensor ring may be a nonunit.

Put $W=\mathbb R\times\mathbb R^d$ over the rationals, viewing
$(v,u)$ as the affine row $v+x\cdot u$, and let $e_i$ evaluate at
$a_i$. By distributivity over the finite direct sum, the array $z$
is a tensor in $W\otimes_{\mathbb Q}W$. Its images under
$e_i\otimes e_i$ are zero and its gradient matrix, defined by
$(v,u)\otimes(v',u')\mapsto u(u')^T$, is $I_d$. Averaging with
its flip preserves both identities because evaluation commutes with flip
and the gradient matrix transposes. Choose a rational basis $w_j=(v_j,u_j)$,
$1\le j\le k$, of the finite rational span of all factors in a finite
expansion. The resulting symmetric tensor has rational symmetric matrix
$C$, and for $U=[u_1\ \cdots\ u_k]$
$$
 UCU^T=I_d,\qquad
 \sum_{j,l} C_{jl} e_i(w_j)\otimes e_i(w_l)=0\quad(\text{all }i).
 \tag{1}
$$

## 4. Exact cancellation on the lattice

Write $w(x)=\sum_j x_j w_j$, $\Gamma=\mathbb Z^k$, and
$\Lambda_i=\{x\in\Gamma:e_i(w(x))=0\}$. We construct a finite signed
rational measure $\nu$ on $\Gamma$ with zero sum on each coset of
each $\Lambda_i$, mass and first moment zero and second moment
$\sum_x\nu(x)xx^T=C$.

In the Laurent ring $R=\mathbb Q[X_1^{\pm1},\ldots,X_k^{\pm1}]$
write $\mathfrak m=(X_j-1)_j$, $J_i=(X^x-1:x\in\Lambda_i)$.
The map to the group ring of $\Gamma/\Lambda_i$ has kernel $J_i$.
Indeed it sums coefficients on cosets, and within a coset a zero-sum
polynomial is a sum of differences from a single monomial there.
Let $\phi:R\to M=\bigoplus_i R/J_i$ be the simultaneous map and
$L=\phi(R)$.

**Finite lifting bound.** For some integer $c\ge0$,
$$
 L\cap\mathfrak m^{c+3} M\subseteq\mathfrak m^3 L.             \tag{2}
$$
The graded ring
$A=\bigoplus_{j\ge0}\mathfrak m^j t^j$ is generated over $R$ by
the finitely many $(X_l-1)t$, hence Noetherian. Indeed both rings
are finitely generated algebras over a field. To recall the basis argument,
fix a polynomial ideal over a Noetherian ring. For each $j$ take the
ideal of coefficients of degree $j$ among its elements of degree at
most $j$, including zero. These ideals increase by multiplication of
the polynomials by the variable, so the chain stabilizes. Lifts of generators through the stabilization
degree generate the polynomial ideal by subtraction of leading terms.
Induct on variables and take quotients. Finite modules are Noetherian by
induction on a finite free cover, projecting to the last coordinate.
Now $\bigoplus_j \mathfrak m^j M t^j$ is a finite $A$-module generated
in degree zero, so its graded submodule
$\bigoplus_j(L\cap\mathfrak m^j M)t^j$ has finitely many homogeneous
generators (split generators into components). Bound their degrees by
$c$. Every contribution in degree $c+3$ then has a coefficient in
$\mathfrak m^3$, proving (2).

Take $Y_j=\log X_j$ truncated at degree $c+2$ in $X_j-1$.
Modulo $\mathfrak m^{c+3}$, the logarithm adds on products of units
congruent to one, including negative powers. This follows by truncating
the rational exponential and logarithm identities on a nilpotent ideal
(the exponential product follows by binomial expansion and inverse series
by formal differentiation and constant terms). Hence $x\cdot Y=0$
modulo $J_i+\mathfrak m^{c+3}$ for $x\in\Lambda_i$.

The rational kernel of $x\mapsto e_i(w(x))$ is the span of
$\Lambda_i$ by clearing denominators. The quotient by that kernel
embeds in the reals over the rationals, and tensoring the embedding with
itself is injective by basis extension. By (1), the tensor with matrix
$C$ therefore dies in the tensor square of that quotient. Equivalently
it is a sum of tensors with at least one factor in the kernel, as is seen
in a basis extending a kernel basis. Thus $F=Y^TCY/2$ is zero modulo
$J_i+\mathfrak m^{c+3}$ for each $i$. By (2),
$\phi(F)\in\mathfrak m^3L=\phi(\mathfrak m^3)$. Subtract a preimage
there to get $f\in\ker\phi$ with the same terms through degree two.

Use the coefficients of $f$ as $\nu$. Under $X_j=\exp Z_j$
through degree two, $X^x$ becomes
$1+x\cdot Z+(x\cdot Z)^2/2$, and $f$ becomes $Z^TCZ/2$.
This proves all promised moments. We also use the converse below. Vanishing
of these three moments puts a Laurent polynomial in $\mathfrak m^3$,
since the change of variables is invertible to this order. In fact
$R/\mathfrak m^3$ is the truncated polynomial ring in $X_j-1$
with degree three and higher killed, as the inverses are finite geometric
series there.

## 5. Discrete smoothing and the two configurations

For every $\eta>0$ we will produce a signed rational measure $\mu$
with finite support, the same zero coset sums, second moment $n C$
for a positive integer $n$, and
$$
 \sum_x \mu^-(x)\|Ux\|^2 < n\eta,\qquad \mu^- = \max(-\mu,0).
 \tag{3}
$$
Only the last inequality is an estimate. Throughout, multiplication of
Laurent polynomials means convolution of measures.

**Two centered laws.** Choose a rational symmetric positive definite
matrix $S$ with $S+C$ positive definite and
$\operatorname{tr}(USU^T)<\eta/2$. To see existence, split real
coordinate space into $\operatorname{im} U^T$ and $\ker U$. On the
first subspace $C$ is positive definite by (1). Start with $S$
equal to a sufficiently small positive scalar times the identity on
the first space, with a large scalar on the second. Only the first
affects the trace. In $S+C$ the first diagonal block $A$ is positive
definite and the second can dominate the fixed correction
$B^TA^{-1}B$ for the off-diagonal block $B$, by completing the square.
Empty blocks are harmless. Approximate the resulting real symmetric matrix
by a rational symmetric one within these open conditions.

Realize $S+C,S$ respectively as second moments of centered finite rational
probabilities $P,Q$ on $\Gamma$. Rational elimination by completing
squares decomposes each into a sum of $d vv^T$ with $d>0$ rational
and $v$ rational. For each summand choose an integer $a$ clearing
denominators, large enough for the combined masses to be at most one.
Assign mass $d/(2a^2)$ to each of $\pm av$ and put the remainder at
zero. Consequently $E=\nu-P+Q$ vanishes through second moments,
so it is a finite rational sum of translates of
$(X_i-1)(X_j-1)(X_l-1)$, allowing repeated indices.

**Convolution.** Let $T$ grow through positive integers, put
$n=T^5, R_0=T^2$, and let $b$ be the uniform probability on
$[-R_0,R_0]^k\cap\Gamma$. Set
$$
 K=b*b*b,\quad D=\sum_{j=0}^{n-1} P^{*j}*Q^{*(n-1-j)},\quad
 \mu=\nu*K*D=(P^{*n}-Q^{*n})*K+E*K*D.                      \tag{4}
$$
The zeroth power is the point mass at zero. The equality telescopes.
Every coset pushforward is still zero because projection preserves
convolution. The mass of $K*D$ is $n$, so the zero mass and first
moment of $\nu$ give mass and first moment zero and second moment
$nC$ for $\mu$, by expanding $(x+y)(x+y)^T$.

Explicit orders control (3), with constants independent
of $T$. For a nonnegative measure $A$ write
$V(A)=\sum_x A(x)\|Ux\|^2$. For centered probabilities this adds under
convolution by expansion. Thus $V(K)=O(R_0^2)$ by support,
$V(D)=O(n^2)$ by summation. Write $A=|E*K|$ pointwise. Assign
one of each triple of differences to each of the three copies of $b$.
Each single difference has absolute mass $2/(2R_0+1)$ by the two
boundary faces of the box. Submultiplicativity of absolute mass and
the fixed finite decomposition give
$$
 \sum A=O(R_0^{-3}),\qquad V(A)=O(R_0^{-1})
$$
since the support lies in a box of radius $3R_0+O(1)$. By
$\|U(x+y)\|^2\le2\|Ux\|^2+2\|Uy\|^2$,
$$
 V(|E*K*D|)\le V(A*D)\le 2n V(A)+2(\sum A)V(D)
 =O(n/R_0+n^2/R_0^3).
$$
Pointwise $\mu^-\le Q^{*n}*K+|E*K*D|$. Therefore
$$
 V(\mu^-)/n\le\operatorname{tr}(USU^T)
 +O(R_0^2/n+1/R_0+n/R_0^3)
 =\operatorname{tr}(USU^T)+O(2/T+1/T^2).
$$
Take one sufficiently large integer $T$. This proves (3) with exact
rational coefficients. Increasing $T$ never changes the moment or
coset identities asserted at its own $n$.

**Coordinates.** Clear all masses by an integer $M>0$. Form the plus
and minus lists with $M\mu^\pm(x)$ copies of the affine row
$w(x)/\sqrt{Mn}$. The lengths agree by zero mass. At each label the
evaluation multisets agree by the coset sums, since equality of evaluations
is exactly equality modulo $\Lambda_i$. Write $B_\pm$ for the sums
of outer products of their gradients. Then
$$
 B_+-B_-=I_d,\qquad 0\preceq B_-,\qquad
 \operatorname{tr}B_-=V(\mu^-)/n<\eta .
$$
Append identical linear rows to both lists whose gradient outer products
sum to $\eta I_d-B_-$. This matrix is positive semidefinite because
every eigenvalue of $B_-$ is bounded by the trace. The rows exist by
orthogonal diagonalization with square roots. Divide both lists by
$\sqrt{1+\eta}$. Their Gram matrices are now $I_d$ and
$qI_d$ with $q=\eta/(1+\eta)$. Evaluating at the labels gives
$f_i,g_i$ of §2, since constants cancel in each difference and the
multisets are unchanged relative to one another. We can make $q$
arbitrarily small. This finishes the common argument.

## 6. Applying the proof and checking hypotheses

**Transitive.** By positive $s$ and range inclusion, $t>0$.
All distance-preserving permutations of the indices of $y$ form a
finite group, since the identity, compositions and inverses preserve every
distance. The witnesses in `htrans` make this action transitive. Use §1
on the labels of $y$. Choose for each $i$ an index with
$y_{j(i)}=a_i$ using `hsub` and restrict the resulting image along
$j$. It has one color and every labeled distance agrees. This handles
$D=0$ as well. Injectivity is consistent and need not be used.
For example the sign changes of the three-dimensional sign cube are
transitive and any nonempty selection of its eight vertices is allowed.
The whole cube has quadratic rank at most seven since every square is
constant, so an independence requirement would have lost this case.

**Quadratic.** By lines 19-29 the coefficients lie in the real subfield
generated over the rationals by the coordinates. The extra `none` index
is the constant one. The rows indexed by **ordered** pairs are exactly
those of §3. Their independence supplies a nonzero maximal row minor
over that subfield. Its determinant stays nonzero under inclusion into
the reals, giving precisely the required real independence. No inference
from arbitrary scalar restriction is used. The actual sphere center and
radius may remain real. Apply §§1-5. The full affine span is unnecessary
for this direction. For $d=0$ injectivity forces at most one point.
The three coordinate-simplex vertices $0,(1,0),(0,1)$ in the plane
have full affine span, common center $(1/2,1/2)$ and independent
constant and linear evaluations, verifying non-vacuity.

**Circle.** Handle the singleton directly. For at least two distinct
points the common radius is positive, since distances are nonnegative
and distance zero to the center identifies a point. No line contains
three of them. Parametrize a line as $u+tv$ with $v\ne0$ and the
sphere equation is quadratic with leading coefficient $\|v\|^2>0$.
For a fixed distinguished label, partition the at most four remaining
points into at most two groups of size one or two. For a pair take a
line through both, which misses the distinguished point. For a singleton
$z$ take the affine function $(a_i-z)\cdot(x-z)$, nonzero at
$a_i$. Multiply the corresponding affine functions, padding by ones.
This polynomial has degree at most two, vanishes on the other labels and
is nonzero at the distinguished label. Express it on the ordered products
of augmented coordinates. Testing any row relation against each such
coefficient vector kills every coefficient. Thus §§1-5 apply even to two
points without a full plane span. The rational unit-circle points
$(\pm1,0),(0,\pm1),(3/5,4/5)$ realize the upper cardinality. Adding a
sixth point defeats this rank argument because the six commutative
monomials obey the circle equation. That observation makes no negative
Ramsey claim.

## 7. Lean 4 proof blueprints: `uncompiled_source`

Use a separate source context for each challenge since their namespaces
redeclare the common abbreviations. Prove shared lemmas once in a fresh
namespace with the underlying Euclidean types. Use `classical` for finite
choices. The following names denote proposed local lemmas, with proof
obligations specified by the sections above.

1. `orbitFill`. Represent words as functions on finite index types.
   Encode each filling as a function into `Sum X G` with its active
   cardinality counted on the right summand. Prove `fillSlots` by
   induction on slot count, passing a palette of functions from the
   earlier raw words and later arguments. Use a sigma type for unequal
   lengths. In `fillCompose` flatten the sigma type, sum active
   cardinalities over the active outer slots and rewrite each inner
   count to the fixed constant. Prove transfer, normal extension and
   the two-letter pigeonhole case. For `templateSplit` store ordinary
   substitutions in `Sum A (Fin m)`, counting each variable fiber.
   Use the group of permutations of two blocks preserving the unordered
   partition, with kernel the two within-block symmetric groups.
   Permutation of equal-content words follows by bijections on the
   symbol fibers. Induct on the number of occurring letters inside
   induction on $m$, then use the inverse-image index of the stabilizer.
2. `orbitImage`. Reindex orthogonal blocks with `Fintype.equivFin`,
   include the trailing zero using `Option`, and prove the squared
   distance formula by a finite sum over blocks. Use `Real.sq_sqrt`
   and positivity of the active count. In `lineSwitch` reserve slots for
   the ordinary line lemma, take $\alpha_{n+1}=0$ as an **extra**
   endpoint and use lengths $\alpha_j-\alpha_{j+1}$, $1\le j\le n$.
   The intervals left of the cut have $j\ge t$. Telescope before
   taking square roots of distances.
3. `rowLift`. Embed a nonzero minor into the reals by mapping its
   determinant. Work in `TensorProduct ℚ ℝ ℝ` with multiplication induced
   by the rational bilinear real product. Use `Matrix.adjugate` and the
   determinant identity, tensor flip and a finite basis for the span of
   the finitely many factors. Prove (1) by checking pure tensors and
   extending by linearity.
4. `latticeJet`. Use `AddMonoidAlgebra ℚ (Fin k → ℤ)` with finite sums
   for the moments. Identify kernel membership by grouping support by
   quotient classes. Form the graded module of (2), use finite generation
   and take a maximum over the degrees in a finite generating set.
   Compute logarithms in the quotient by a finite ideal power and compare
   coefficients through degree two in truncated multivariate polynomials.
5. `smoothLists`. Represent finite laws by rational finitely supported
   functions. Prove the convolution identity by induction on the power,
   the moment formulas by distributing sums, and the difference bound
   by the two faces in one coordinate. Clear the displayed big-O bounds
   to fixed constants times $1/T,1/T^2$, then choose a positive natural
   $T$ by the Archimedean property. Clear denominators over the support.
   Index each list by pairs of a support element and an index below its
   multiplicity. Match evaluation fibers by equal cardinality. Factor
   the positive correction by real spectral decomposition.
6. `subset_of_finite_transitive_ramsey` introduces the palette, builds
   the subgroup, calls `orbitImage`, then uses `choose` on `hsub`.
   `spherical_quadraticIndependent_ramsey_all` splits the subsingleton
   case and composes `rowLift`, `latticeJet`, `smoothLists` and
   `lineSwitch`. `at_most_five_circle_points_ramsey` first constructs
   the two affine factors by cases on the number of remaining labels,
   applies the separating evaluations to `Fintype.linearIndependent_iff`
   over the reals, then uses that same real-row proof.
