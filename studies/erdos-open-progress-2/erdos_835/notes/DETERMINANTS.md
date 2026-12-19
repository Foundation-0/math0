# Determinant-ratio formulas

Two results restrict colourings of the form $c(S)=[\det A_S:\det B_S]$, where $A,B$ have $k$ rows and $2k$ columns, $S$ selects columns, and the palette is labelled by $k+1$ distinct points of a projective line over a field. Part 1 excludes such formulas outright when $A$ and $B$ share $k-1$ rows, over every field. Part 2 drops the shared rows and derives a necessary self-duality condition. A general colouring need not admit any determinant formula, so neither part bounds the chromatic number.

## Part 1. Shared rows: an obstruction over every field

**Claim.** Take $k>2$. There is no solution obtained by labelling the colours with distinct points of a projective line over a field and using
$$c(S)=[\det [H;f]_S:\det [H;g]_S].$$
Here $H$ has $k-1$ rows and $2k$ columns, $f,g$ are additional rows, the semicolon denotes stacking rows, and subscripts select columns. No pair of coordinates can vanish simultaneously. This permits arbitrary point weights and arbitrary common rows. In particular it excludes taking $k-1$ fixed parity checks and assigning to a block the projective direction of two further checks on the dependency among its columns.

The proof uses only the common palette, equality of colours on complements, and the Latin property of the one-exchange neighbourhoods. These follow from the star and top conditions ([REDUCTIONS.md](REDUCTIONS.md)): the $k$ blocks obtained from $B$ by exchanging one point of row $x$ are adjacent to each other and to $B$, and similarly for columns.

### Normalizing one block

Extend scalars to an infinite field if necessary, for instance by adjoining an indeterminate. By a change of the last two rows put all palette points in the affine line. Thus $K=[H;g]$ has all $k$-column minors nonzero, and the colour value is the quotient of the two determinants. Write $e$ for the last standard basis vector in dimension $k$. Then
$$c(S)= f_S K_S^{-1}e.$$
This is the last coordinate of the new row in the old row basis. Multiplying each ground column by an arbitrary nonzero scalar throughout preserves the quotient.

Fix a block $B$, let $C=B^c$, and set
$$a=c(B),\quad P=K_B^{-1}K_C,\quad u=K_B^{-1}e,\quad t=f_C-f_B P .$$
Subtract $f_B K_B^{-1}K$ from $f$, shifting all values by $-a$. In the column coordinates of $B$ the linear system now has matrix $[I\mid P]$, right side $u$, and output row $[0\mid t]$. For equally sized nonempty $R\subseteq B,\ Z\subseteq C$, the rows $R$ of the system solve for the new variables. Hence
$$c((B\setminus R)\cup Z)-a=t_Z(P_{R,Z})^{-1}u_R.$$
All square minors of $P$ are nonzero by the corresponding exchanges. Single exchanges imply all $u_i,t_z$ are nonzero. With $M=\operatorname{diag}(u)^{-1}P\operatorname{diag}(t)^{-1}$, the right side is
$\mathbf1^T (M_{R,Z})^{-1}\mathbf1$.

In particular $M_{iz}=1/(c(B-i+z)-a)$. Every row and column is a permutation of the same list of $k$ distinct nonzero values. Their common sum $s$ is nonzero by invertibility. All row and column sums of $M^{-1}$ are $1/s$. Taking the full exchange gives $0=c(C)-a=k/s$ in the field.

### The complementary exchanges

Let $D=M^{-1}$. Omitting row $i$ and column $z$ from $M$ gives a submatrix whose inverse is
$$D_{\widehat z,\widehat i}-D_{\widehat z,i}D_{z,\widehat i}/D_{zi}.$$
This follows by multiplying by the submatrix, and $D_{zi}\ne0$ by cofactors. Equivalently take the full $D$ and subtract $D_{*,i}D_{z,*}/D_{zi}$, leaving a zero row and column. Summing all entries and using complement closure gives
$$\frac{1}{M_{iz}}
 =c(C-z+i)-a=\frac{k}{s}-\frac{1}{s^2D_{zi}}
 =-\frac{1}{s^2D_{zi}}.$$
Consequently $M^{-1}=-M^T/s^2$.

Scale the ground columns in $B$ by $u_i$ and those in $C$ by $1/(s t_z)$. In the new column coordinates $P$ becomes $M/s$, so the rescaled $K$ has $KK^T=0$ since $[I\mid M/s]$ has this property. Keep this one scaling globally.

### Two adjacent blocks contradict one another

Repeat the computation for **any** block in this fixed scaling, with the letters $B,C,P,u,t,M,s$ now referring to that block. We have both $PP^T=-I$ and $M^{-1}=-M^T/s^2$. Substitution yields
$$M\operatorname{diag}(t)^2
 =s^{-2}\operatorname{diag}(u)^{-2} M.$$
As every entry of $M$ is nonzero, all $u_i^2$ for the chosen block coincide. This holds for every block.

Now change just one column of $B$, replacing $i$ by $z$. Solving for $e$ in this new basis gives, for every retained position $j\ne i$,
$$u'_j=u_j-P_{jz}u_i/P_{iz}=u_j(1-M_{jz}/M_{iz}).$$
Both $(u'_j)^2$ and $u_j^2\ne0$ are constant on these positions. Thus the $k-1$ distinct values $1-M_{jz}/M_{iz}$ have the same square. There are at most two such values over a field, also in characteristic two. This contradicts $k\ge4$ (the Lean theorem `three_equal_squares` records this step). Odd $k>2$ is already excluded, since then $k+1$ is composite. This proves the claim.

### Scope of Part 1

The same conclusion holds if three distinct projective members of a single pencil of alternating $k$-forms are nonzero decomposable forms (maximal-minor vectors). To see this, represent two independent members as exterior products with factor spaces $U,V$ of dimension $k$. Factor out a basis product of $U\cap V$ and work in the quotient. A decomposable combination still gives a decomposable product in the quotient, since wedging any common vector with the combination gives zero, putting every common vector in its factor space. If the two residual products have degree $r\ge2$ on disjoint $r$-spaces, contraction of a combination with $r-1$ dual basis vectors from just one space recovers every basis vector of that space up to scale. The same holds for the other space. The contractions therefore span at least $2r$ dimensions, impossible for a decomposable $r$-form. Hence $r=1$, giving exactly the shared rows above.

A general colouring need not admit a determinant formula. The argument also does not treat a quotient of two unrelated maximal-minor vectors with only two decomposable pencil members.


## Part 2. Two arbitrary maximal-minor vectors

Suppose a full colouring with $k>2$ is given by
$$c(S)=[\det A_S:\det B_S]$$
over a field $F$, where $A,B$ are $k$-by-$2k$ matrices and no
coordinate pair is simultaneously zero. Allow arbitrary labelling of the
palette by $k+1$ distinct projective points. The following restriction
does not presume $k-1$ common rows as in Part 1.

**Proposition.** There is a single invertible diagonal $2k$-by-$2k$
matrix $J$ over $F$ such that
$$AJA^T=BJB^T=0.$$
In characteristic two the two row spaces must intersect nontrivially. In
particular, complementary row spaces are impossible over **every** field
of characteristic two. This includes the case of the entire projective
line over $\mathbb F_k$, whenever the field exists for admissible $k$.

### Complement identities

Choose a block whose colour is neither 0 nor infinity. Such a block exists
since there are at least three colours. Use it as the first $k$ columns,
and normalize by invertible row operations to get
$A=[I\mid X]$ and $B=[I\mid Y]$, relabelling the entire palette by a
fixed nonzero scaling of the first projective coordinate. The centre colour
is now 1. Complement closure gives $\det X=\det Y\ne0$. For equally
sized row and column index sets $R,Z$ the colour after the corresponding
exchanges is $[\det X_{R,Z}:\det Y_{R,Z}]$, since ordering signs cancel.
The complementary block gives the same pair with $X,Y$ replaced by
$X^{-T},Y^{-T}$, by complementary minors. Indeed the complementary
minor of $X$ equals $\pm\det X\det(X^{-T})_{R,Z}$. This follows
by permuting the selected rows and columns to the front, using the Schur
complement if the trailing block is invertible, and then extending the
cleared polynomial identity from generic matrices to all invertible
matrices. The sign and determinant factors are the same for $Y$.

Single exchanges give everywhere nonzero scalars $h_{ij}$ with
$$(X^{-T})_{ij}=h_{ij}X_{ij},\qquad
 (Y^{-T})_{ij}=h_{ij}Y_{ij}.$$
The ratio table $r_{ij}=[X_{ij}:Y_{ij}]$ is Latin on the palette
with 1 removed, by the row and column cliques through the centre block.
Double exchanges on any rectangle, denoting its two rows and columns
locally by $1,2$, give
$$(h_{11}h_{22}-h_{12}h_{21})
 (X_{11}X_{22}Y_{12}Y_{21}-X_{12}X_{21}Y_{11}Y_{22})=0.
 \tag{1}$$

### Why the scalars have rank one

If the ratio table contains 0 or infinity, swap $A,B$ if necessary so
that 0 occurs. Fix any two rows, called top and bottom. Let $a,b$ be
the different columns containing 0 in the top and bottom rows respectively.
For columns $a,t$, $t\ne a$, the second factor of (1) is nonzero
unless the bottom entry of column $t$ is infinity. Likewise for
$b,t$, $t\ne b$, it is nonzero unless the top entry in column $t$
is infinity. In particular $a,b$ compare directly and the two exceptions
cannot coincide in any column. Thus the top-to-bottom quotient of the
$h$'s is constant across all columns.

Otherwise all $r_{ij}$ are nonzero field elements. For two rows of
$r$ that are not proportional, comparison (1) forces the corresponding
rows of $h$ to be proportional. Indeed column pairs with different
top-to-bottom ratios in $r$ compare directly, and equal ratios compare
via a column with a different ratio. If there is more than one
proportionality class of rows of $r$, every two rows of $h$ are
therefore proportional, using a row of a different class when necessary.

The last possibility, $r_{ij}=\alpha_i\beta_j$ for all entries, is
impossible. Each row has the same $k$-element symbol set $L$ omitting
1. The multiplicative stabilizer of $L$ contains the $k$ distinct
elements $\alpha_i/\alpha_1$, and has at most $k$ elements by its
free action on $L$. Thus $L$ is a coset of this subgroup $G$, and
$L^2$ is a disjoint coset from $L$. A double exchange has colour
$\alpha_i\alpha_\ell\beta_j\beta_m$ for distinct rows $i,\ell$ and
distinct columns $j,m$, by factoring the two row and column scalars
out of the minor. Both minors are nonzero since their simultaneous
vanishing is forbidden. This colour lies in $L^2$, so it must be 1.
Varying $m\ne j$ gives at least two distinct values since $k>2$,
a contradiction.

### Common form

Write $h_{ij}=d_i e_j$, and let $D,E$ have the $d_i,e_j$ as their
respective diagonal entries. Then $X^{-T}=D X E$, $Y^{-T}=D Y E$,
whence $XEX^T=YEY^T=D^{-1}$. Taking $J=\operatorname{diag}(-D^{-1},E)$
and undoing the column permutation proves the proposition's first assertion.

In characteristic two one may extend scalars to obtain square roots of
the entries $J_{ii}$. Each row space is its own orthogonal complement
under $J$ by dimension and nonsingularity. Every vector $u$ in either
space has $\sum_i J_{ii}u_i^2=0$, hence
$\sum_i\sqrt{J_{ii}}u_i=0$. The common $J$-orthogonal vector with
coordinates $1/\sqrt{J_{ii}}$ therefore belongs to both spaces. The
stacked matrix is singular already over $F$, since its determinant is
unchanged by field extension.

These deductions leave open pairs with a row-space intersection of
dimension 1 through $k-2$ in characteristic two and give only a
necessary diagonal-form condition for disjoint row spaces in odd
characteristic or characteristic zero.
