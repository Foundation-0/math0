# Independent audit of the three Euclidean Ramsey arguments

## Scope and evidence

The positive verdict is mathematical. The Lean 4 plans have status
`uncompiled_source`. The exact finite checks exercise the specific proof
mechanisms and look for counterexamples to the intermediate claims. They
do not decide the universal assertions over arbitrary real input.

I compared the theorem headers in [the proofs](COMPARATOR_WAVE6_FULL_SOLVES.md)
byte for byte with the three source ranges below. Each range ends at
`:= by`. The subsequent source line is a placeholder. Each file defines
its own copy of the same distance and coloring predicates. No solution of a
different challenge is a premise.

| File under `refs/ComparatorChallenges/` | Lines | What has to survive |
|---|---|---|
| `EuclideanRamseyTransitive.lean` | 19-24 | Labeled subsets in any dimension, even when the subset has fewer symmetries. |
| `EuclideanRamseyQuadratic.lean` | 31-37 | Independence over the generated subfield for ordered pairs with a constant coordinate. |
| `EuclideanRamseyCircle.lean` | 21-23 | All sizes one through five, including radius zero where possible. |

All require one finite positive dimension for **every** coloring with a
given palette, with exact equality of each labeled distance. No topology
on the colors is available. The checks below refer to the sections of the
proofs. The argument uses the letter-splitting idea of
[Pálvölgyi, §3](https://hexagonmath.org/pdf/2611.00890v1#page=4)
and the tensor and two-scale ideas of
[the upstream classification paper, §§2-5 and 7](https://github.com/openai/math/blob/main/preprints/A-classification-of-finite-Euclidean-Ramsey-configurations-September-23-2026/paper.pdf).
I checked the intervening implications directly, including the discrete
replacement for smoothing.

## Where the proof could fail

### 1. Palette, orbit and slot quantifiers

The geometric normalization needs the active count before the coloring.
The induction proves the stronger invariant that this count is independent
of the palette. That guarantees equal counts in slots with unequal profile
palettes. The lengths may depend on those palettes. The actual positions
can depend on the coloring.

* For slot $j$, write $u=\sum_{i<j}N_i$, $v=L-j$. There are
  $|X|^{u+v}$ contexts, hence at most $r^{|X|^{u+v}}$ profiles.
  This allows the lengths to be reserved in increasing order. Fill in
  decreasing order. A later invariance holds over every raw prefix, so
  restricting the prefix cannot remove it. Independent replacements then
  imply simultaneous ones. There is no need for identical slot fillings.
* A regular filling restricted to an orbit is well defined. For two
  choices of a representative of the same point, every active entry
  $hg x_0$ agrees and every fixed entry is unchanged. To add another
  orbit, compose through independent inner slots. Each active outer
  substitution stays inside the old orbit on old inputs. An outer
  constant produces only constants after composition. Exactly the
  product of the two active counts survives.
* For a normal $H$, $g(Hx)=H(gx)$, so lifting an outer action from
  $G/H$ works. This proves the product case and then the extension by
  a swap, including the case of one-letter halves. The stabilizer of
  $m$ need not be normal. In that later step only its left orbits
  are used. They have index $\gamma^{-1}(m)$. Thus a variable
  $s_j\pi$ has index $\pi^{-1}(j)$. Reversing these factors fails
  already at $m=3$.
* For an order-two orbit, one exceptional letter among $r+1$ slots
  gives two equally colored words whose exceptional positions differ.
  The two active expressions swap their values. A sole active position
  fails for the parity coloring. For a split, removal of $a$ or $b$
  gives the same **unordered** contents because the two letters are
  exchanged between halves. All other deleted letters retain their
  identity. Each variable feeding a pair brings all $m$ original
  variables exactly once, even when the extra word is empty. Hence the
  new per-variable count is $m b_{old}h$. For distinct letters the
  resulting substitution applied to a group enumeration permuted by
  right translation gives left-multiplication expressions as required.
  There is no assumption that the property descends to all subgroups.

In the orbit embedding, a fixed slot contributes zero squared distance
and each active slot contributes $D_{ij}/b$. The trailing zero covers a
zero-dimensional source. For the transitive theorem, range inclusion from
the nonempty source forces $t>0$. Apply the orbit conclusion to the
entire target family, then choose an index for each original label. The
choices preserve all pairs and the same color. This step needs neither
an affine extension of a partial isometry nor a cospherical spanning set.

### 2. One dimension before the coloring

The ordinary line induction needs only a **positive** number of variable
places. The two-letter chain supplies these and profile slots lift a line
over the merged alphabet. At its variable positions the full alphabet
can be substituted. At fixed positions one representative suffices.
If the palette and alphabet are nonempty the induction starts at length
one. The order for the remaining construction is

$$
 r\longrightarrow n\longrightarrow 0<q<1/n
 \longrightarrow \text{all intervals and the finite orbit union}
 \longrightarrow D\longrightarrow c\longrightarrow t .
$$

The union is finite regardless of coincidence among some tables. Each
variable position can be switched independently because the permutations
act on disjoint blocks. For $1\le t\le n$, the total length left
unchanged in each variable position is $\alpha_t=(1/t-q)/(1-q)$, which lies in $(0,1]$.
The squared multiplier is $t(\alpha_t+q(1-\alpha_t))=1$. Both $q$ and the interval lengths are squared scales. Even when two labels use different
permutations each resulting point remains in its own original orbit.
The orbit embedding preserves distances between **all** its points.
No rescaling after looking at colors is used. Nonnegative distances are
determined by their squares.

### 3. Exact tensor lifting

The ordered row matrix has a nonzero maximal row minor in the coordinate
field by `hrows`. Its image in the reals is still nonzero. This transfers
rank in the needed direction and allows a real sphere equation. At
$p_i=(1,a_i)$ the displayed real quadratic form has value
$\|a_i-c\|^2-r^2=0$ and spatial block $I_d$.

In the tensor ring, applying $D$ to the unnormalized correction gives
$(\det M)Db-M\operatorname{adj}(M)Db=0$. Multiplication kills the
second term of the correction since $m(Db)=0$. The scalar used for
normalization has product $1/m(\det M)$, so the resulting product
matrix is exactly the original real one. Dividing by the tensor
determinant itself would be unjustified. Tensor flip transposes the
gradient product and swaps the evaluation factors, so averaging preserves
the two required identities. Passing to a rational basis of the finite
span of the factors therefore gives a symmetric rational $C$ with
$UCU^T=I_d$ even for a transcendental input.

### 4. Exact cancellation versus a quadratic approximation

For each evaluation, the rational kernel is spanned by its integer
kernel by clearing denominators. Tensoring a rational injection twice
remains injective by extending bases. Thus each term of a suitable
kernel expansion for $C$ has at least one factor in that rational
kernel. The expansion can depend on the evaluation.

In the Laurent quotient modulo $\mathfrak m^{c+3}$, the truncated log
adds on products, and negates on inverses. Hence the truncated quadratic
in those logs maps into $\mathfrak m^{c+3} M$ as well as $L$. The
graded intersection submodule is finitely generated because the Rees
ring has finitely many algebra generators over a field and its graded
ambient module is generated by the finite degree-zero generators. Taking
homogeneous components gives a bound $c$ on generator degrees.
In degree $c+3$ the coefficients of the homogeneous generators lie in $\mathfrak m^3$.
Consequently one can subtract a single element of $\mathfrak m^3$
lifting the image in $L$, obtaining simultaneous exact kernel
membership. Separate corrections per evaluation would not suffice.

The exponential substitution through degree two reads off the mass,
first moment and half the quadratic second moment. The factor $1/2$
is essential. The converse uses the inverse truncated substitution.
The coset sums must hold beyond this order. A cubic perturbation can
retain every displayed moment while changing a coset sum.

### 5. Sign, variance and exact normalization

The form $C$ is positive on $\operatorname{im}U^T$, since its value
on $U^Ty$ is $\|y\|^2$. The complementary block in $\ker U$ can
be increased without affecting the desired trace. Completing the square
then permits both covariance matrices to be strictly positive definite.
These are open constraints, so rational approximation at this step is
safe. Each positive rational rank-one term $dvv^T$ is realized by
mass $d/(2a^2)$ at each of $\pm av$, with $a$ a sufficiently
large multiple of a common denominator. Remaining mass at zero changes
no second moment.

In §5 notation $P$ has covariance $S+C$
and $Q$ has $S$. There is no positive semidefinite ordering assumed
between them. For $E=\nu-P+Q$ all moments through second order vanish.
The telescope is $(P-Q)D=P^{*n}-Q^{*n}$. Each translate of a triple
difference in $E$ can put one difference on each independent box,
even if all three directions coincide. This gives the absolute mass
bound $O(R_0^{-3})$. The fixed shifts increase the radius only by a
constant. Centering of each walk in $D$ gives the alternative exact
identity, for $A=|E*K|$,

$$
 V(A*D)=nV(A)+\|A\|_1 V(D).
$$

The mixed term vanishes even when $A$ is not centered. Since
$V(A)=O(1/R_0)$ and $V(D)=O(n^2)$, after division by $n$ this
costs $O(1/R_0+n/R_0^3)$. The negative part of the main term costs
at most $V(Q)+O(R_0^2/n)$ per step. The substitutions $n=T^5$
and $R_0=T^2$ make all errors vanish. The choices of the two laws
precede this limit, so the constants are fixed for each requested scale.

Total mass of $K*D$ is $n$. Thus convolution gives exactly $nC$
and keeps every quotient pushforward zero. Clearing with $M$ and
scaling each row by $1/\sqrt{Mn}$ gives gradient Gram difference
$I_d$. With $\operatorname{tr} B_-<\eta$, the common supplement
$\eta I_d-B_-$ is positive semidefinite. It preserves every histogram.
The final division by $\sqrt{1+\eta}$ leaves squared scales $1$
and $\eta/(1+\eta)$. Neither rational approximation nor a limit is
applied to the final distances.

### 6. Empty sets, zero radii and interpolation

For zero or one label, choosing the origin in dimension one with its
color works directly. In dimension zero injectivity forces this branch.
For two or more distinct circle points the common radius is positive.
The squared radius equation on a line of nonzero direction has strictly
positive quadratic coefficient, so at most two distinct points lie there.
For each distinguished point, pair the others into at most two groups.
A pair determines a line missing the distinguished point. A singleton
uses its difference from that point as normal. Empty groups give the
constant one. The product separates exactly the distinguished label,
establishing row independence over the reals. The proof uses no extra
planar span assumption. Dependence with six points is an obstruction to
this particular argument alone.

## Independent finite reconstruction

The independent implementation contains its own fixtures, arithmetic and
checks. It neither imports nor launches the other verifier. Its only
optional project reads authenticate the three original source files by
full-file digest. All exact scalars reduce to integers and rational
numbers, including the two coefficients of each quadratic-field value.

| Check | Positive case | Matched failure |
|---|---|---|
| Geometry | 1,561 ordered separator constructions across two families, including a translated five-set with all ten distances distinct. A separate three-dimensional sample has rank nine. | Six concyclic rows have rank five. A collinear triple defeats the line construction. Four independent rows need not lie on a sphere. |
| Transitive labels | Exhaustion of all permutations of the cube yields 48 isometries. The rank-seven cube is placed in a proper affine subspace and a five-label subset is selected. | Distances distinguish labels of the subset. Counting fixed coordinates in the scale breaks preservation. |
| Profiles and splitting | All 256 binary colorings at length three, a two-slot example with 19,683 raw prefix contexts, 16,740 split positions over all ordered multiplicities through length five, and 719 stabilizer slots. | A partial context misses a color change. Omitting the swap separates the two orders of the split of 112. The forward index and reversed multiplication fail on the stabilizer test. |
| Switching | All five binary lines of length two and all 16 two-colorings. The example uses squared scales 1 and $1/17$, realized with rational vectors. At $q=1/9$ all 36 cuts through length eight are tested on ten pairs. | Some colorings force one variable position and others force two. Keeping a double line unchanged or using the wrong count fails. The smallest interval collapses at $q=1/n$ for $n>1$. |
| Tensor lift | At $1\pm\sqrt{2}$, both ordered off-diagonal choices and the square column are checked. A separate translated triangle is lifted and expanded to a symmetric rational matrix of size six. | In the two embeddings of the right factor, the naive sphere row gives different answers. A minor can vanish in one channel, and reversing the correction sign fails on a unit minor. |
| Lattice | Positive and negative exponents through truncation order nine. The exact lift for labels zero and two keeps the required second moment. | Substitution into the degree-four log expression leaves its first nonzero term at degree six. Moving one atom or adding a third difference can violate exact cancellation. |
| Smoothing and completion | An independent pair of laws of denominator 64 tests the full third-difference expansion and telescoping. A shifted square gives two 12-entry lists with a four-entry common completion. | Reversing $P-Q$ in the definition of the error gives second moment $2C$. Omitting the common rows leaves incorrect scales. |

For the quadratic-field test put $u^2=v^2=2$ in the first and second
factors. The images of $a+bu+cv+duv$ under $v=u$ and $v=-u$ have
coefficient pairs $(a+2d,b+c)$ and $(a-2d,b-c)$. These recover all four
rational coefficients, so testing both channels loses no relation.

For the shared signed-law fixtures I evaluated translated bivariate
polynomials at integers. Encode a coefficient at $(i,j)$ in digit
$iL+j$ for a stride $L$ exceeding the complete second-coordinate
range. The digit base exceeds $2n\,16^{n-1}(2R+1)^6$, an upper bound
on either unsigned coefficient sum. Thus unpacking the two signs
separately preserves every atom without carries. The finite walk sum
is computed by exact division of the difference of powers. After
undoing the translations, both coset projections vanish and the mass,
first moment and full second matrix agree. The ratio below is the
negative slope second moment divided by $n$.

| $n$ | Box radius | Nonzero atoms | Exact ratio |
|---|---|---|---|
| 4 | 1 | 230 | 14449/82944 |
| 32 | 4 | 9,248 | 384418850092439801989190785173336224328371/3767500028308967874196651348919715209674752 |

The second fraction is strictly below $1/3$. These computations can
detect a sign or denominator error in a particular construction. The
bound for arbitrarily small scales comes from the uniform estimates
in §5.

## T1-T4 review

I checked [the sieve](RECURSIVE_WHY_PEEL_COMPARATOR_WAVE6.md) against the
source hypotheses, proof and finite controls.

* **T1 passes.** The simplex, sign cube and five-point family witness
  non-vacuity. Palette order, subset restriction and degenerate sizes
  agree with the declarations.
* **T2 passes.** Removing profiles, scale switching, the tensor
  correction or the exact lift leaves a specific unmet obligation.
  Failure of a shortcut does not prove necessity of that method.
* **T3 passes.** Reversing the law difference, dropping the swap or
  counting a fixed entry has a detectable consequence. Reversing the
  entire error measure would instead preserve its vanishing moments.
* **T4 passes.** Independent finite reconstruction agrees on the
  matched results. The infinite quantifiers are discharged by the
  mathematical arguments.

**NO_FORCED_LINK** applies to a kernel-checked proof, a classification
of all Ramsey sets, any inference of non-Ramseyness from dependent rows,
or any implication for a different declaration. None is claimed here.

## Reproduction

I ran each script in place and again as the only file in a fresh
directory without the reference tree. For each script, the six default
runs with the three flag sets below returned success with byte-identical
standard output, 0 B standard error and no bytecode caches. Both
optional source checks passed separately. Both syntax trees have only
standard-library imports, no bare assertions and no floating or complex
literals.

| Script | Output bytes | SHA-256 of standard output |
|---|---:|---|
| verify_comparator_wave6.py | 623 | 6b999f623628f79cc8295b7e67e952093d61ee403847ad7559ccf6ba21f0b97a |
| verify_comparator_wave6_independent.py | 964 | 53e17f57c1b24dcbac2b884cb322e4207f9e207492ab927684d0763771ee25a7 |

The following commands reproduce the local comparisons and check the
delivered manifest.

    set -eu
    scratch=$(mktemp -d)
    for file in verify_comparator_wave6.py verify_comparator_wave6_independent.py
    do
        python3 -I -B "$file" >"$scratch/base" 2>"$scratch/err"
        python3 -I -O -B "$file" >"$scratch/optimized" 2>>"$scratch/err"
        python3 -I -B -W error "$file" >"$scratch/strict" 2>>"$scratch/err"
        cmp "$scratch/base" "$scratch/optimized"
        cmp "$scratch/base" "$scratch/strict"
        test ! -s "$scratch/err"
        wc -c "$scratch/base"
        sha256sum "$scratch/base"
    done
    test -z "$(find . -name __pycache__ -o -name '*.pyc')"
    sha256sum -c SHA256SUMS.txt
