# What positivity detects, and what a realization can miss

## Results and scope

* For a graded unital cycle image containing the Lefschetz class, perfect complementary testing is equivalent to symmetric dimensions, internal Hard Lefschetz and stability under lowering, assuming ambient primitive positivity. The smallest asymmetric example below has total rank six. Missing a fixed class takes only rank four.
* For a faithful rational correspondence algebra the ordinary trace radical is exactly its Jacobson radical. A positive adjoint internal to the algebra kills that radical. Semisimplicity of an individual operator is a separate test on its generated algebra. We give a rational criterion and exhibit the first possible Jordan block.
* The supplied challenge concerns globular sets. We prove that its map splits and is bijective on $\pi_j$ for $0\le j\le n+1$, without cellularity of the input. This is a paper proof of a range, with the unresolved part specified below.

All ranks and examples here are abstract. The finite calculations check examples. The proofs specify which conclusions hold for all dimensions. Upstream source provenance is `openai/math`.

## 1. The actual elementary expansion

`refs/ComparatorChallenges/GrothendieckElementaryExpansion.lean:465-472`
```
theorem elementary_expansion (C : GlobularTheory.{v}) (hC : C.IsCoherator)
    (X : C.Model) (hX : X.IsCellular) (n : ℕ)
    (a : GlobularTheory.Model.disk C n ⟶ X)
    (Y : C.Model) (i : X ⟶ Y)
    (b : GlobularTheory.Model.disk C (n + 1) ⟶ Y)
    (square : IsPushout a (GlobularTheory.Model.J C n) i b) :
    GlobularTheory.Model.WeakEquivalence hC i := by
  sorry
```

Here $D_d$ denotes a globe, or its free model when mapping into a model. Write composition right to left in the proof. Yoneda identifies a map out of the free model of a shape with a label of that shape. The source attachment is literal.

`refs/ComparatorChallenges/GrothendieckElementaryExpansion.lean:343-352`
```
noncomputable def freeShape (C : GlobularTheory.{v}) (S : Shape) : C.Model where
  presheaf := yoneda.obj ⟨S⟩
  sums T b h hl hr := ((C.sums T b h hl hr).op.map (yoneda.obj ⟨S⟩)).flip

noncomputable def disk (C : GlobularTheory.{v}) (n : ℕ) : C.Model :=
  freeShape C (Shape.globe n)

noncomputable def J (C : GlobularTheory.{v}) (n : ℕ) : disk C n ⟶ disk C (n + 1) :=
  show (disk C n).presheaf ⟶ (disk C (n + 1)).presheaf from
    yoneda.map (C.toTheoryData.arity.map (Shape.source n))
```

`refs/ComparatorChallenges/GrothendieckElementaryExpansion.lean:304-306`
```
def IsCoherator (C : GlobularTheory.{v}) : Prop :=
  Nonempty C.CellularPresentation ∧
  ∀ p : C.AdmissiblePair, ∃ z, Fills (Morphism.id C) p z
```

`refs/ComparatorChallenges/GrothendieckElementaryExpansion.lean:456-459`
```
def Model.WeakEquivalence {C : GlobularTheory.{v}} (hC : C.IsCoherator) {X Y : C.Model}
    (f : X ⟶ Y) : Prop :=
  Function.Bijective (componentsMap f) ∧
    ∀ (x : X.underlying.Cell 0) (n : ℕ), Function.Bijective (homotopyMap f hC x n)
```

Lines 9-40 define globularity, parallelism and joining. Lines 61-70 and 115-145 give the faces and tables. A table is a string of globes with the target $b$-face on the left identified with the source $b$-face on the right, $b$ strictly below both heights. The cells of the realized presheaf are covered by the entries, since these pushouts are pointwise. By 158-188 and 317-324, a model label is exactly a compatible list of globe labels. Equivalently it labels the geometric cells of the table respecting their faces. This follows by induction using the specified pullbacks, and is natural for base maps by restriction to cells. A geometric cell means one in the underlying table, as distinct from an arbitrary operation in the theory.

In the theory $C$, any parallel operations $D_d\to T$ with $\operatorname{ht} T\le d+1$ are joined by an operation $D_{d+1}\to T$ (261-279, 304-306). In particular there are units with both faces the identity (384-401). The unit gives a retraction of $J$. Use $1_X$ and $a$ after this retraction on the attached disk to get $r:Y\to X$ with $ri=1_X$. Write $e=ir$. Thus every map in 456-459 is split injective by naturality of the chosen base cells and the quotient maps (403-454). For surjectivity the following extra construction matters.

### Comparison lemma

For fixed $n\ge0$ and a model $Z$, form a groupoid whose objects are its $n$-cells and whose arrows $u\to v$ are $(n+1)$-cells from $u$ to $v$ modulo joining by $(n+2)$-cells. Arrows exist only between parallel cells. Here and below units can be the choices in 392-401.

To justify this, at every level $d$ joining is already an equivalence. Reflexivity uses the unit. Reversal uses the filler on $D_{d+1}$ for its reversed boundary. Transitivity uses the two-entry table glued at $d$, filling between the outer $d$-faces. These choices also supply inverses and composition for the proposed groupoid at $d=n$. Composition respects a join of either input by enlarging that entry to $D_{n+2}$ with the same seam at $n$. The two substitutions via its faces yield parallel composites, hence a filler by the height bound. Reversal respects joins by the same argument on one entry. Associativity, units and the two inverse laws compare parallel operations on a triple string, a single globe or a single edge with its reverse. Their heights are at most $n+1$, so all equalities hold in the quotient. Model maps preserve the groupoid operations because the choices are in $C$.

For a table $T$ let $G_Z(T)$ have objects $Z(T)$. An arrow $x\to y$ consists of

1. equality of the labels below $n$,
2. a groupoid arrow $p_v:x_v\to y_v$ at every geometric $n$-cell $v$,
3. for each geometric $(n+1)$-cell $a:v\to w$, the equation
   $$[y_a]p_v=p_w[x_a].$$

There is no further datum in higher dimensions. This defines a groupoid by pointwise composition. The base shape maps act by restriction. Table attachments go to strict pullbacks on both objects and arrows by cell coverage and gluing.

**Lemma.** One can extend this action to all of $C$ by functors having the given action on objects. In particular the arrow sets form a model $P(Z)$ with two endpoint maps and a diagonal from $Z$.

**Proof.** To avoid any size assumption, take the list indexed by the option type of Shape, consisting of the desired $Z$ and all free shapes. Define an auxiliary theory $E$ whose arrows $S\to T$ are an arrow $f$ of $C$ and functors $G_W(T)\to G_W(S)$ for every listed $W$, acting on objects by $W(f)$ and natural under all model maps between listed models. These data have the same hom universe as in 192-202. Composition is restriction in reverse order. The base acts as above. The required sums (223-231) hold because the $C$-arrows glue uniquely and the functors glue uniquely into the strict pullback, preserving the object rule and naturality. Projection $E\to C$ preserves base and composition.

Lift the stage inclusions of 290-302 to $E$. The initial lift exists and projects correctly by uniqueness. At each step the already lifted parallel pair and the prescribed $C$-filler $f:D_d\to T$ in the final theory must be extended by a functor over $f$ with those exact faces. Here $d\ge1$ and $\operatorname{ht}T\le d$ by 268-274. We verify this for every generator.

* **$d<n$.** Compared inputs coincide on the whole table. Use the identity arrow over the common output. Both prescribed faces agree with it because their comparisons have no data.
* **$d=n$.** Replace every height-$n$ entry of $T$ by $D_{n+1}$, leaving all seams unchanged, to form $T^+$. The simultaneous source and target inclusions $j_0,j_1:T\to T^+$ agree below $n$ on geometric cells. More importantly, $j_0 f,j_1 f$ are parallel in $C$. Indeed the boundaries of $f$ already act by the lifted functors into dimension $n-1$. In the free model of $T^+$ the two labels $j_0,j_1$ are compared by the new entries themselves, so the boundary outputs coincide. Choose a filler for $j_0 f,j_1 f$ of dimension $n+1$. Evaluate it on the input comparison by picking representatives for its arrows in the enlarged entries. Take its class as output. The lower faces are forced.

  Changing one representative by a join enlarges that entry once more to $D_{n+2}$. The two substitutions of the chosen filler have the very same ends by the face identities, and are joined since the new height is at most $n+2$. Thus the class is independent of all choices. For composition replace each enlarged entry by a pair glued at $n$. Substituting the chosen vertical composite in each pair gives one operation, and composing the outputs on the two successive selections gives another with identical ends. These substitutions exist by the sums in $C$, since the lower seams are unchanged. Coherence identifies their classes. Identity arrows now follow by idempotence in a groupoid. Evaluation on representatives proves naturality. If no entries require enlargement the same reasoning uses the original table.
* **$d=n+1$.** The two prescribed face functors determine the output comparison. We must check the square in item 3 for the edge $f$. For any comparison induced by a model map from a free table $U$ of height at most $n+1$, the square holds. In that free model its two routes are parallel $(n+1)$-operations into $U$ and hence equal as classes by a filler. Naturality of the face functors transports the equality. The square also survives composition and inversion of comparisons, by functoriality of the faces.

  Here is why these checks suffice. Partition the entries of $T$ of height $n+1$ into maximal runs glued along $n$, and include each height-$n$ entry as a run of length zero. Between runs, and next to shorter entries, every seam is below $n$. Each run is a string of edges between $n$-cells, with no other geometric $n$-cells in that run. For an object $x$, let $x^0$ replace each run by its first $n$-cell repeated with unit edges. There is a comparison $c_x:x^0\to x$ given by the successive prefix composites starting with the identity. It is induced from the free model of $T$ by doing this on the identity label and then evaluating at $x$.

  For $p:x\to y$, the comparison $c_y^{-1}p c_x:x^0\to y^0$ is constant on each run by its edge equations. It too comes from a free shape. Replace each run by a single $D_{n+1}$ and retain the shorter entries and seams. In this table the two constant labels of the original table use the source and target of that globe with unit edges, compared throughout the run by the globe itself. Evaluate at a representative of the first comparison in each run, with the common shorter labels. All seams match because the two endpoints agree below $n$. The new height is at most $n+1$. This factorization proves the square for $p$ even if some runs are empty of edges or $n=0$. The forced output is functorial and natural.
* **$d>n+1$.** All comparison data and square tests on a globe are covered by its two faces. They agree on overlaps by the lifted parallelism. The endpoint cells come from $f$. Hence there is a unique compatible output arrow, functorial and natural.

`refs/ComparatorChallenges/GrothendieckElementaryExpansion.lean:281-288`
```
def IsFreeExtension {C D : GlobularTheory.{v}} (f : Morphism C D)
    (G : Type v) (pair : G → C.AdmissiblePair)
    (filler : ∀ g, D.Hom (Shape.globe ((pair g).n + 1)) (pair g).arity) : Prop :=
  (∀ g, Fills f (pair g) (filler g)) ∧
  ∀ (E : GlobularTheory.{v}) (a : Morphism C E)
    (chosen : ∀ g, E.Hom (Shape.globe ((pair g).n + 1)) (pair g).arity),
    (∀ g, Fills a (pair g) (chosen g)) →
    ∃! b : Morphism D E, f.comp b = a ∧ ∀ g, b.map (filler g) = chosen g
```

Apply this universal property to the constructed lifts. Uniqueness after projection gives the prescribed inclusion at the next stage. The colimit property at 300-302 now gives a section $C\to E$, since its composite projects to the identity on all stages. This proves the lemma. In particular the diagonal is a model map since functors preserve identities.

### Apply the lemma to the pushout

Choose $Z=Y$. On $X$ use the diagonal of $i$. On $D_{n+1}$ compare the attaching cell $b:u\to v$ with $eb$, the unit on $u$. Use the identity class at $u$ and $[b]^{-1}$ at $v$. The comparison square is the inverse law. These agree on $D_n$ so the pushout gives a map $Y\to P(Y)$ with endpoints $1_Y,e$, diagonal on $iX$.

Below $n$ every cell is therefore fixed by $e$. At $n$ every cell is joined to its image under $e$. At $n+1$ every cell whose two $n$-faces are old has the same class as its image under $e$, since the comparison there is the identity at both ends. For loops based at an old vertex the iterated base cells are old. The joining relations just used are precisely the relations in 413-418, where the argument of `HomotopyGroup` is one less than the cell dimension. This proves the stated bijections, including components for $n=0$.

**Exact remainder.** For each $j\ge n+2$ and every old basepoint, surjectivity is equivalent to $[z]=[ez]$ on all based $j$-loops because $i_*r_*$ is the projection onto the image. The constructed comparisons impose no such equation there. The theorem at 465-472 has neither been fully proved nor refuted here. This proof is mathematical, without kernel verification. **NO_FORCED_LINK** to cycle positivity or a claim about motives follows from this globular challenge.

## 2. Stage A → B for a graded ring

### A. Data, units of degree and signs

Fix a commutative graded rational algebra $H=\bigoplus_{r=0}^n H^r$ of finite total rank, $H^0=\mathbb Q1$, with $\int:H^n\simeq\mathbb Q$, zero off the top. Assume $B(x,y)=\int xy$ is perfect. Take $h\in H^1$, $Lx=hx$. Here $r$ is **codimension**, representing cohomological degree $2r$. Out-of-range spaces are zero. Assume for $0\le 2r\le n$
$$
L^{n-2r}:H^r\simeq H^{n-r},\qquad
P^r=\ker(L^{n-2r+1}|_{H^r}),\qquad
Q_r(x,y)=(-1)^r B(x,L^{n-2r}y)
$$
with $Q_r$ positive definite on $P^r$. This is an even, diagonal-type model. In cohomological degree $k$ the primitive exponent is $n-k+1$, the pairing exponent $n-k$, and the sign $(-1)^{k(k-1)/2}$ becomes $(-1)^r$ at $k=2r$. Using that primitive exponent and sign with a pairing exponent $n-2k$ for the **same** $k$ mixes two conventions. In particular the middle of a surface needs the minus sign on primitive divisors. No claim here removes the Weil operator for other Hodge types.

### B. Decomposition, metric and operators

Write $m=n-2r$. There is an internal direct sum
$$H=\bigoplus_{2r\le n}\bigoplus_{j=0}^{m} L^jP^r.$$
Indeed for $1\le r\le n/2$, $L^{m+1}$ maps $LH^{r-1}$ isomorphically onto $H^{n-r+1}$ by Hard Lefschetz one degree down. Subtract this unique component to obtain a primitive vector. Degree zero starts the induction and Hard Lefschetz transports the lower decomposition to the upper half. In complementary degrees, strings with distinct primitive starts pair to zero. For starts $r<s$ the total power of $L$ is $n-r-s\ge n-2s+1$, killing the later primitive by moving all powers to it.

Set $w_{r,0}=1$, $w_{r,j}=j(m-j+1)w_{r,j-1}$. Declare different summands orthogonal, with
$$
G(L^j x,L^j y)=w_{r,j}Q_r(x,y),\qquad
\Lambda L^j x=j(m-j+1)L^{j-1}x
$$
where $\Lambda x=0$ at the start. Then $G$ is rational positive definite and $L^\dagger=\Lambda$ by the recurrence. On $H^s$, $[\Lambda,L]=(n-2s)I$. Also $G(u,v)=B(u,Sv)$ where $S L^j x=(-1)^r w_{r,j}L^{m-j}x$. This follows by complementary orthogonality. In particular $T^\dagger=S^{-1} T^{t_B} S$ for the transpose relative to $B$.

The grade projections (the finite analogue of Künneth projectors), $L$ and $\Lambda$ suffice to express $S$ and its inverse by rational operations. On grade $s$, $L\Lambda$ has eigenvalues $(s-r)(n-s-r+1)$, strictly decreasing with allowed $r$ since successive differences are $n-2r$. Interpolate to isolate each summand. Move along its string by $L$ or $\Lambda$ and divide by the nonzero coefficients when moving down. Consequently a unital algebra containing these maps and closed under $B$-transpose is closed under the positive adjoint. This uses the full graded object, allowing degree shifts or formal twists. A fixed-degree operator algebra need not itself contain $L$. Existence on the realization supplies no algebraic lift of any projector.

### Exact criterion for numerical testing

Let $A\subset H$ be a graded unital subalgebra containing $h$, interpreted as the image of a graded cycle map $c:Z\to H$. Use tests against all complementary **images**. Homological zero means $cz=0$. Numerical zero means $B(cz,A)=0$. Their quotient in grade $s$ identifies with $A^s\cap(A^{n-s})^{\perp_B}$ inside $H^s$. The following are equivalent.

1. The two kernels agree in every grade.
2. $\dim A^s=\dim A^{n-s}$ for all $s$.
3. Hard Lefschetz restricts to isomorphisms on $A$.
4. $\Lambda A\subset A$.

**Proof.** Nondegenerate complementary tests in both directions give equal dimensions. Equal dimensions turn the restricted injections into isomorphisms since $LA\subset A$. The decomposition proof on $A$ then gives whole strings starting at $A^r\cap P^r$. This proves lowering stability. Conversely lowering stability makes $A$ stable under the interpolated string projections and $S$. For $0\ne a\in A$, $Sa$ is an allowed test with $B(a,Sa)=G(a,a)>0$. This closes the cycle. An excess of $b$ dimensions over the complementary grade forces at least $b$ independent invisible classes. Symmetry is sufficient here because $L$ is internal and the ambient primitive forms are definite.

### Sharp examples with the same ambient data on each side

All examples use the displayed basis, top integral one, and zero products above the top. When testing fixed classes take $F|_{H^r}=3^r I$ and monodromy zero. This is a graded ring automorphism with $FL=3LF$. The target in grade $r$ is $K^r=\ker(F-3^rI)$, all of $H^r$ here. Giving every summand type $(r,r)$ gives the same rational target. These are definitions in the examples. Generally $F$-stability of $A$ alone would not imply $A^r\subset K^r$.

**Rank four, missing one class.** Take $n=2$, basis $1,h,e,t$, $h^2=t$, $he=0$, $e^2=-t$. Primitive generators $1,e$ both have signed norm one. For $A=\mathbb Q[h]$, the tests are perfect, yet $e\in K^1\setminus A^1$. Changing only $A$ to $H$ fills this one-dimensional gap without changing the tests' nondegeneracy. This omission persists even with a tensor-compatible rule. Let an involution fix the $h$ string and negate $e$. Allow equivariant maps on tensor words with the ordinary linear duals and trivial one-dimensional twists. Product, duality, grade projectors, lowering and the positive adjoint respect the involution. Maps from the trivial line have image exactly the invariant subspace $A$. Both eigenspaces split by the two rational projectors. Forgetting the involution makes the missing map available. Even a semisimple category with a faithful fiber functor can thus omit a fixed vector of the specified $F$.

**Rank six, a numerical radical.** Take
$$H=\mathbb Q[h,e]/(e^2+h^2,h^2e),\quad n=3,\qquad
(1\mid h,e\mid h^2,he\mid h^3).$$
The relations give $h^4=0$. Reducing first modulo the monic quadratic gives the free $\mathbb Q[h]$-basis $1,e$, then the second relation removes $h^2e$ and $h^4$ and their multiples. The middle test matrix is $\operatorname{diag}(1,-1)$. The two primitive generators $1,e$ have signed norm one and strings of lengths four and two. Take $A=\mathbb Q[h]+\mathbb Q he$. This is a subalgebra since $h^2e=0$. The only invisible direction is $he$, detected in $H$ by $e$ with value $-1$. Here $\Lambda(he)=e$ is missing. Adjoining $e$ restores perfect testing. Taking the cycle map to be the inclusion makes the two kernels literally zero and $\mathbb Q he$ in the defective example.

There is also a rule on tensor words realizing this restriction. Assign auxiliary weights $-1$ to $e$, $1$ to $he$ and zero to the other basis vectors. Add weights on tensors and negate on duals. Permit maps that never decrease weight, meaning each output term has weight at least the input weight. This rule is closed under composition, linear combination, tensor and dual. Every nonzero product respects the inequality and complementary partners have opposite weights. Thus pairing, inverse pairing, grade projectors and $L$ are permitted. The permitted vectors from weight zero form exactly $A$. Positive lowering fails the rule. These auxiliary weights serve only to specify the allowed linear maps.

**Minimality in the stated class.** The powers of $h$ give at least $n+1$ independent required vectors. There is no room for any omission at $n=0,1$ by connectedness and perfect duality. At $n=2$ an omission requires rank at least four, and testing is always perfect by symmetry of $A$. For testing to fail, some nonmiddle complementary pair must have unequal image dimensions. Each ambient member of that pair must have dimension at least two by duality and the required powers. Thus $n\ge3$ and total rank at least $n+3\ge6$. These bounds concern connected even algebras containing the polarization and complementary tests as defined here.

## 3. Positive adjoints, individual operators and tensor structure

### The trace test

Let $R=\mathrm{End}_{\mathrm{corr}}\subseteq\mathrm{End}_{\mathbb Q} V$ be the **image** of permitted correspondences, a unital rational algebra acting on finite-dimensional $V$. Use ordinary trace throughout. Then
$$
\{x\in R:\operatorname{tr}(xy)=0\ \forall y\in R\}=J(R).
$$
Indeed the left side is an ideal by cyclicity. For $x$ there, every positive power of $yx$ has trace zero, so the Newton identities in characteristic zero give nilpotence of $yx$. Hence $1-yx$ is invertible in $R$ for all $y$, the radical criterion. Conversely if $x\in J(R)$, every $z=yx$ lies in $J(R)$. If its minimal polynomial is $t^a g(t)$ with $g(0)\ne0$, then $g(z)$ is a unit by the same criterion. So $z^a=0$, proving the trace vanishes. Thus trace separation is equivalent to semisimplicity of the finite-dimensional image algebra. For two different objects the corresponding defect is exactly the intersection of the forward image with the trace annihilator of the reverse image.

For a positive rational Gram matrix $G$, put $x^\dagger=G^{-1}x^tG$. This reverses products and squares to the identity. In a rational orthogonal basis with diagonal entries $g_i>0$,
$$\operatorname{tr}(xx^\dagger)=\sum_{i,j}(g_i/g_j)x_{ij}^2>0\quad(x\ne0).$$
The rectangular formula uses target weights upstairs and source weights downstairs. If the adjoints are allowed reverse maps this is a separating test. In particular a $\dagger$-closed $R$ is semisimple. Also every invariant subspace has an invariant rational orthogonal complement. This is the finite Rosati positivity argument. It applies to the realized algebra. An abstract kernel killed by realization requires its own quotient.

### Which operators are semisimple?

For any $T$ the following are equivalent in characteristic zero.

* $T$ is diagonalizable over an algebraic closure.
* Its minimal polynomial is squarefree.
* The trace test on $\mathbb Q[T]$ is nondegenerate.

The first equivalence is the splitting criterion for the minimal polynomial. For the second, $\mathbb Q[T]=\mathbb Q[t]/(m_T)$ is a product of fields precisely in the squarefree case, and otherwise has a nonzero nilpotent ideal. Apply the trace test. Repeated characteristic roots alone decide nothing.

If $T$ is self-adjoint the one-generator algebra is closed under adjoint. More generally for $TT^\dagger=T^\dagger T$ the commutative algebra $\mathbb Q[T,T^\dagger]$ is closed under adjoint and semisimple. It is a product of fields, so every element has squarefree minimal polynomial. This includes a similitude $T^\dagger T=cI$ with $c>0$. The conclusion allows nonsplit polynomials over $\mathbb Q$. In a semisimple algebra any **central** element is also semisimple, since a central nilpotent would generate a nilpotent ideal. This argument for a Frobenius requires membership and centrality there. Commuting with an external action alone does not supply those hypotheses.

There is a sharp variant for arbitrary nonsingular symmetric rational $G$ on a full matrix space. **Every self-adjoint rational operator is semisimple iff the form is anisotropic over $\mathbb Q$.** If $0\ne v$ is isotropic, $x\mapsto G(v,x)v$ is self-adjoint, nonzero and square-zero. In the opposite direction a repeated irreducible factor would give a nonzero self-adjoint nilpotent polynomial in $T$ by taking the product of the distinct irreducible factors. Its last nonzero power $D$ has $D^2=0$, so $G(Dx,Dx)=0$ for every $x$, impossible. Anisotropy here concerns individual self-adjoints. Positivity of the trace form on the full matrix algebra requires definiteness, as the matrix-unit tests in the orthogonal basis show.

### Frobenius and monodromy

Suppose $F$ is a graded rational ring automorphism with $Fh=qh$, $q>0$ rational. It acts by $q^n$ on the top since $h^n$ spans it. Thus $FL=qLF$, primitives are stable, and $Q_r(Fx,Fy)=q^{2r}Q_r(x,y)$ by moving $F$ through the power of $L$. Each grade $s$ has $F^\dagger F=q^{2s}I$ on it, including all its strings. Equivalently $q^{-s}F$ is an isometry there, proving semisimplicity. For an abstract linear action it suffices to assume these primitive similitudes and graded covariance directly. One must check them.

A correspondence commuting with $F$ and a specified monodromy $N$ lies in the simultaneous commutant. Its adjoint commutes with $F^\dagger,N^\dagger$. To apply the positive algebra result one may require closure explicitly, or take the commutant of the operators **and** their adjoints. Covariance $FNF^{-1}=qN$ allows nonzero $N$. For $q\ne1$ and $N\ne0$, $F$ itself is outside the commutant of $N$.

### Minimal operator obstruction and controls

Take $n=2$, basis $1,h,e,f,t$, products $h^2=t$, $e^2=-t$, $f^2=-2t$, all mixed grade-one products zero. The primitive plane has $G=\operatorname{diag}(1,2)$. Work in that summand, extending endomorphism algebras by an independent scalar on the $h$ string. Write $E=E_{12}$ in column convention.

* $T=\left(\begin{smallmatrix}0&2\\1&0\end{smallmatrix}\right)$ is self-adjoint with minimal polynomial $t^2-2$. It need not have a rational eigenbasis.
* With $1,h,t$ scaled by $1,3,9$, the primitive matrix $F_+=\left(\begin{smallmatrix}1&-4\\2&1\end{smallmatrix}\right)$ gives a ring automorphism since $F_+^t G F_+=9G$. Its polynomial is $t^2-2t+9$. The scalar $3I$ is another such example.
* Under the same scaling $F_-=3(I+E)$ still satisfies $FL=3LF$ and the monodromy relation for $N=0$. It has the characteristic polynomial and all power traces of $3I$, but minimal polynomial $(t-3)^2$. It is only a linear map with covariance. It fails the primitive similitude, normality and the product rule.
* With the **external** action $3I$ on the plane and $N=0$, all plane matrices commute with both. The algebra $M_2(\mathbb Q)$ is semisimple yet contains $E$. Restricting to $R=\mathbb Q I+\mathbb Q E$ loses $E^\dagger=E_{21}/2$. In basis $I,E$ the trace matrix becomes $\operatorname{diag}(2,0)$. The exact radical is $\mathbb Q E$. This $R$ is also the commutant on the plane of $F_-$. Adjoining the missing adjoint generates all matrix units and restores trace separation. The restricted algebra is an example without transpose closure on this plane.
* Change only the primitive Gram matrix to $\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$, using its negative for the middle products on that plane. Hard Lefschetz and perfect duality survive. Now $E$ is self-adjoint and square-zero, and its adjoint trace norm is zero. This control loses positivity.

Rank one has only scalar endomorphisms. A one-dimensional unital image algebra has zero radical. Thus the plane and the two-dimensional defective algebra are minimal in their respective senses. For graded operators preserving primitive strings (commuting with $L$ or satisfying graded covariance with a nonzero multiplier), every block comes from a primitive multiplicity space. Total rank five is minimal for a nonsimple Jordan block in this connected setting. The $1$ string is single, so at least two additional primitives at one positive start and $n\ge2$ are needed.

### What one must add to get a category

Take a rational linear category realized by a faithful rational linear functor to finite rational spaces, with finite sums, split idempotents, positive forms and all adjoints internal. For $f:U\to V$, the self-adjoint $a=f^\dagger f$ has $\ker a=\ker f$. A rational polynomial $p$ equals zero on its zero eigenspace and inverts $a$ on the rest, by the Chinese remainder theorem for its squarefree minimal polynomial. Then $g=p(a)f^\dagger$ satisfies $fgf=f$ and $gfg=g$. The split idempotents $gf,fg$ exhibit an isomorphism of summands with $f$ zero on the complement. Their complementary idempotents give kernel and cokernel by the factorization identities, also after realization. Hence the category is abelian and semisimple and realization is exact. Finite length follows from dimensions.

Add a rigid symmetric tensor structure with unit endomorphisms $\mathbb Q$ and make realization a faithful symmetric tensor functor to ordinary rational vector spaces. This gives neutral Tannakian data by definition. The even convention avoids odd symmetry signs. None of the tensor, realization or algebraic projector inputs follows from the spectrum of a single $F$.

Across several realizations of the same cycle spaces, suppose each computes the same numerical tests (over compatible coefficient fields) and has separation on its image. Then each kernel equals the common numerical kernel, so each factors faithfully through that quotient. This is the exact common linearization argument. It gives no comparison isomorphism between fiber functors and no surjectivity onto external tensors. For a fixed target $K$ and image $A\subseteq K$, fullness means $\dim K-\dim A=0$. The rank-four example separates this condition from trace separation.

## 4. What transfers from the four manuscripts

The navigation points in the supplied operator index are lines 125, 333, 354 and 819. The quotations below come from the raw manuscripts. Statements about arithmetic here describe what the authors state under their hypotheses. The finite proofs use none of their global results as inputs.

### V. Test the Jordan block before taking traces

`refs/curve389/V/paper.tex:133-138`
```
An Euler factor can miss a Jordan block. The matrices
\[
             \begin{pmatrix}1&0\\0&1\end{pmatrix},
        \qquad \begin{pmatrix}1&1\\0&1\end{pmatrix}
\]
give the same trace in every power. Take the difference
```

`refs/curve389/V/paper.tex:168`
```
           r_v(g)N_v r_v(g)^{-1}=Q_g N_v .
```

`refs/curve389/V/paper.tex:193-195`
```
If \(V\) is semisimple, then at every finite \(v\) the
representation \(r_v\) of \(W_{F_v}\) is semisimple,
and each operator \(r_v(g)\) is semisimple. At \(v\nmid\ell\)
```

`refs/curve389/V/paper.tex:206`
```
At every finite place \(N_v\) can be nonzero.
```

Lines 147-165 assume a geometric representation and assign degree one to arithmetic Frobenius. Lines 200-205 distinguish its period action above the coefficient prime. The manuscript includes a global semisimplicity hypothesis. Its operator conclusion is stronger than a list of characteristic polynomials.

For an exact test let $D=\operatorname{diag}(3,1)$, $U=I$ or $I+E$, $R=D\otimes U$ and $M=E\otimes I$. Then $M^2=0$, $M\ne0$, $RMR^{-1}=3M$ in **both** cases. But $U^a=I$ or $I+aE$ for every positive integer $a$. The traces of every power of $R$ coincide and the ranks of $U-I$ are zero and one. Only the first $R$ is semisimple. Thus the covariance law does not do the work of a positive normality condition or the manuscript's arithmetic hypotheses.

### XII. A local determinant on a subspace

`refs/curve389/XII/paper.tex:210-214`
```
For every semisimple geometric \(E\)-representation \(D\)
of \(\Gamma_F\) of weight \(-1\),
\[
              \dim_E H^1_f(F,D)
              =\ord_{z=0}L_{\rm fin}(D,z).
```

`refs/curve389/XII/paper.tex:222-223`
```
 \det\!\left(1-q_v^{-z}\iota r_v(\Frob_v)
        \,\middle|\, \iota(\ker N_v)^{I_v}\right)^{-1},
```

Lines 204-207 use geometric Frobenius. Lines 218-231 involve all finite places, with inertia and the kernel of actual monodromy in the local factor. In the preceding test take trivial inertia. On $\ker M$ (the first two coordinates), geometric Frobenius $R^{-1}$ acts by $U^{-1}/3$. The determinant denominator in the formal variable $t$ is $(1-t/3)^2$ for either $U$. This is a calculation of the determinant operation alone. There is no claim that the test realizes the stated weight or a global representation. **NO_FORCED_LINK** to the global order or the Selmer space.

### XIII. A joint kernel and cokernel

`refs/curve389/XIII/paper.tex:200-201`
```
       (1,0)&(1,0)&1&1\\
       (1,0)&(0,1)&0&0
```

`refs/curve389/XIII/paper.tex:204-208`
```
The two primes together give the maps
\((x,y)\mapsto(x,x)\) and \((x,y)\mapsto(x,y)\).
Their kernels are the invariant spaces \(H^0\) and
their cokernels the Bloch--Kato Selmer groups
\(H_f^1\) (Proposition~\ref{rows:counts}).
```

`refs/curve389/XIII/paper.tex:255-256`
```
      \ord_{s=0} L^S(X^!,s)
        =\dim_E H^1_{g,S}(F,X)-\dim_E X^{\Gamma_F}.
```

Lines 180-215 describe two specific extension examples. With common coordinates, stack the two rows into $B_0=\left(\begin{smallmatrix}1&0\\1&0\end{smallmatrix}\right)$ or $B_1=I$. Both separate rows have rank one in both cases. Joint ranks are one and two, hence (kernel, cokernel) dimensions $(1,1)$ and $(0,0)$. The difference is zero for both. Restriction to the second coordinate has ranks zero and one. This is the same reason to compute the **whole** space of allowed tests before drawing conclusions from its annihilator. Lines 237-256 specify the Tate dual and the outside-$S$ finite conditions. The two-row computation recovers the linear data in that example. It supplies no proof of the mixed order formula or general recipe for Selmer groups.

### XXIX. Which Hom space is full?

`refs/curve389/XXIX/paper.tex:3091-3092`
```
 \operatorname{Hom}_{\cM(F)}(U,V)\otimes\Q_\ell
      \simeq \operatorname{Hom}_{\Gamma_F}(U_\ell,V_\ell).
```

`refs/curve389/XXIX/paper.tex:9653-9660`
```
On a finite sum of tensor words the joint Galois spans
at all primes are the completions of one rational algebra
by \cite[Proposition~72.1 and
Theorem~72.3]{Mixed}.
A common twist leaves that span unchanged. It is
semisimple by faithful semisimple action at one prime,
and the equations for its commutant on the sum commute
with scalar extension. This proves full faithfulness,
```

`refs/curve389/XXIX/paper.tex:9666`
```
Its image splits, and fullness supplies the projector.
```

The first comparison in lines 3072-3104 uses the manuscript's category of systems. The later argument uses a common rational algebra of actions and a splitting. For a finite family of actions, the intertwiner space is the kernel of
$$T\longmapsto(B_jT-TA_j)_j.$$
Row reduction over $\mathbb Q$ gives the same rank after field extension, hence the kernel extends by scalars. A finite basis of a common action span suffices. The existence of the common span is extra information.

For $U=I$ its commutant has dimension four. For $I+E$ it has dimension two by the equations $T_{21}=0$, $T_{11}=T_{22}$. With the scalar action, the smaller candidate algebra $\mathbb Q I$ has perfect trace test and misses the commuting projector $E_{11}$. With the Jordan action the full commutant has a radical. These comparisons separate fullness, internal splitting and semisimplicity. A projector after extension need not itself descend to a rational point merely because the space of solutions extends.

**NO_FORCED_LINK.** Even if one grants the quoted comparison for systems, one still needs a surjection from the chosen geometric cycle space to the relevant Hom space, with the correct field, degree and twist. Likewise the local matrices do not construct a global Weil cohomology theory. No assertion here proves or refutes a geometric Standard, Hodge, Tate or Bloch-Kato conjecture.

## 5. Verification boundary

The exact verifier reconstructs the strings from kernels, tests the forms and operator identities, and runs the paired counterexamples. A further control uses $\mathbb Q[x,y]/(x^3,y^3)$ with $\int x^2 y^2=1$. For $h=x+y$ the primitive generators $1,x-y,x^2-xy+y^2$ have signed norms $6,2,3$. Replacing $h$ by $x$ changes the three Lefschetz ranks from $(1,2,3)$ to $(0,1,3)$. The verifier also constructs the splitting polynomial for rectangular maps of ranks zero through two. The independent verifier is a separate implementation. Reproducibility details appear in the receipt. Finite checks neither enumerate all rational algebras nor verify the globular proof. The universal statements above rest on their proofs.
