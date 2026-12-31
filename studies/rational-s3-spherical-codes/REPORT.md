# Exact certificates for three codes on $S^3$

Each code uses integer vectors of squared norm $R$. Dividing by $\sqrt R$ gives rational unit vectors in all three cases. If $m$ is the integer dot product, the squared distance is $2(R-m)/R$. All tests keep the sign of $m$ so a large negative dot product cannot cause an angle rejection.

## Construction

For 16 points the search starts from 59 sets drawn from the same integer random stream with seed 2026. Each step pushes apart pairs above a decreasing dot product threshold. Integer projection guides this search. Near the best directions it solves the four-square equation with $R=2415^2$ by scanning three coordinates and testing a square for the fourth.

For 32 points identify four coordinates with a quaternion $q$. Left multiplication by $1,i,j,k$ gives four orthogonal vectors of equal length. Add their negatives. The search fixes the frame of $(11,0,0,0)$, then looks for three mutually compatible frames on $R=121$. The edge weight is the largest absolute dot product between frames. The selected clique has maximum 78.

For 64 points the search scans positive integers $b<a<c\le150$ with $a^2+3b^2=c^2$. The largest dot product of distinct signed permutations before division by $c^2$ is $\max(a^2+b^2,2ab+2b^2)$. Flipping a small coordinate gives the first term. Moving the large coordinate gives the second. The search returns $(109,45,134)$.

The two antipodal codes have zero odd moments. In both, the sum of the outer products is $NR I_4/4$. The fourth moment in the first coordinate fails the identity $8\sum x_1^4=NR^2$ for integer rows. The 16-point code has first-coordinate sum 210 before normalization.

## Worst direction of the six-bit code

Aligning signs and matching the large coordinate to the largest magnitude maximizes the dot product. Write the magnitudes of the input as $m,x,y,z$, where $m$ is largest. Put $H=109m+45(x+y+z)$ and $Q=m^2+x^2+y^2+z^2$. The best normalized dot product for a nonzero input is $H/(134\sqrt Q)$.

$$
\begin{aligned}
H^2-11858Q &=23(m-x-y-z)^2 \\
 &+9856\big(x(m-x)+y(m-y)+z(m-z)\big)\\
 &+4004(xy+xz+yz).
\end{aligned}
$$

Every term is nonnegative. Equality holds at $(1,1,0,0)$, where the largest integer dot product is 154. Thus the covering cosine is $154/(134\sqrt2)$. For a 64-vertex subset of the 600-cell, choose any omitted vertex as input. Its dot product with every selected vertex is at most $\varphi/2$, where $\varphi=(1+\sqrt5)/2$.

The strict comparison follows from $11858/17956=5929/8978>(1+\varphi)/4$. Both comparison constants are positive. This also proves the distortion comparison because squared chordal error equals two minus twice the dot product.

## A finite Delsarte bound

The 600-cell coordinates in the files are doubled. They comprise the signed axes of length two, all sign choices of $(1,1,1,1)$, and the even permutations with independent signs of $(0,1,\varphi,\varphi-1)$. The first two families form a 24-cell. For unit vertices with dot product $u$, the ordered list of possible $2u$ is

$$
-2, -\varphi, -1, 1-\varphi, 0, \varphi-1, 1, \varphi, 2.
$$

Use indices 0 through 8. The 24-cell uses only even indices. Define $U_0=1$, $U_1=2u$ and $U_{j+1}=2u U_j-U_{j-1}$. These are the dimension-four zonal polynomials before normalization. For degrees 1 and 2 replace each value $a+b\varphi$ by $500a+809b$. Degrees 3 through 5 already have integer values here.

This replacement needs a positivity proof of its own. For each of the five resulting matrices $K_j$, the data give positive integers $d_j$, positive weights $w_{jh}$ and integer rows $L_j$ satisfying

$$
d_j K_j(x,y)=\sum_h w_{jh} L_j(x,h)L_j(y,h).
$$

The rows cover 60 antipodal representatives. Negation multiplies the degree $j$ row by $(-1)^j$. Summing over a subset in both arguments produces a sum of squares. Thus each matrix contributes a nonnegative total for every subset. This argument uses no continuity assumption about changing an irrational coefficient.

A dual row gives a positive denominator $D$, an offset $A$ and five nonnegative integer coefficients $c_j$. Put $F=A+\sum_j c_jK_j$. At each allowed off-diagonal class the check is $F(i)\le D p_i$. Summing over all ordered pairs and removing the diagonal gives

$$
D\sum_{x\ne y}p_{i(x,y)}\ \ge\ N^2 A-N F(8).
$$

For energy at $s=2k$, use $p_i=\lfloor10^6/(2-2u_i)^k\rfloor$. Divide the bound by $2D$ and round down. For each unordered pair of the candidate take $\lceil10^6 R^k/[2(R-m)]^k\rceil$ and add. These directed integer bounds retain a strict gap in every row of the findings table.

For 16 vertices assign prices 1 and 6 to indices 6 and 7, zero elsewhere. The ordered sum exceeds 10, forcing a dot product at least $1/2$. For 32 and 64 vertices assign price 1 only at index 7. The respective ordered sums exceed 24 and 290. Symmetry gives at least 13 and 146 unordered nearest-neighbor pairs. The rational codes have no such pairs.

## Reproduction and proof scope

Each of the first five rows of `factors.txt` holds a scale followed by weights. Each remaining row begins with four pairs of coefficients in the basis $1,\varphi$, then five blocks of lengths 8, 18, 16, 25 and 36. One can recover factors by exact symmetric elimination. At a positive pivot $p$ with column $v$, subtract $vv^T/p$ and clear the denominators of the resulting factors.

A row of `duals.txt` holds $k$, a 24-cell restriction flag, eight prices, $D$, $A$ and the five coefficients. The interpolating classes are 0, 2, 4, 6 for the 24-cell, 0, 1, 2, 5, 6 for the 16-point 600-cell comparison and 1, 2, 3, 4, 6, 7 otherwise. Solve in increasing degree and set unused higher coefficients to zero. All remaining inequalities are checked separately.

| Lean result | What is checked |
|---|---|
| `codeProperties` | Sizes, all norms, maxima, antipodal closure and moments as applicable |
| `full`, `moments` | Matrix factors for every representative pair and nonnegative sums for any signed selection |
| `delsarte`, `win*` | General bound, exact price floors and the 13 strict integer comparisons |
| `shortClasses`, `contacts`, `separation` | Restricted spectrum, close pair counts and strict cosine comparisons |
| `geometry`, `omitted` | Distinct roots, unit scale and an omitted direction for every proper subset |
| `supportData`, `support` | Orbit membership, attainment, comparison in the quadratic field and the inequality over linearly ordered commutative rings |

The Lean statements use finite coordinates, scaled integer costs and polynomial inequalities. A simple selection has as many diagonal hits as entries, which rules out repeats. Its domain restricts classes only for the 24-cell. The geometric interpretation in terms of angles uses monotonicity of cosine on $[0,\pi]$. No trigonometric library enters the proofs.

The first independent check uses coordinate monomials and the basis $1,\varphi$. The second reconstructs distance histograms, sums the first three zonal polynomials and works in the basis $1,\sqrt5$. Both test all roots and all prices. Each also modifies one coordinate in every code and requires the norm check to reject it.
