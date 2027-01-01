# Exact arithmetic on diagonal cubic surfaces and quadratic-field elliptic torsion

This manuscript states the theorems proved by the bundle. Every claim carries a label. **N0** marks established mathematics used as a black box. **N1** marks an explicit calculation, classification, or certificate computed here; the label claims no priority in the literature. **N2** marks a false hypothesis or an invalid generalization, refuted by an explicit counterexample.

The two exceptional surfaces are

$$3x^3+4y^3+10z^3+15t^3=0 \qquad\text{and}\qquad 5x^3+9y^3+10z^3+12t^3=0.$$

Both are everywhere locally soluble and both carry a Brauer-Manin obstruction, so neither has a rational point. The classification over the whole coefficient box is unconditional: it does not assume that the Brauer-Manin obstruction explains every failure of the Hasse principle on cubic surfaces.

## 1. Verdict table

| Problem | Exact verdict | Label |
| --- | --- | --- |
| Cube-free ordered tuples through height 15 | 2,380 | N1 |
| Everywhere locally soluble tuples | 2,292 | N1 |
| Locally insoluble tuples | 88 | N1 |
| ELS tuples with a point of height at most 100 | 2,290 | N1 |
| ELS tuples with a Brauer-Manin obstruction | exactly 2 | N1 |
| Cassels-Guy surface (5,9,10,12) | constant invariant sum 1/3 | N0, N1 |
| Second exception (3,4,10,15) | constant invariant sum 1/3 | N1 |
| Smallest coefficient bound exhibiting a failure | 12 | N1 |
| Smallest obstructed Picard conductor in the box | 7,873,200 | N1 |
| Single noncube-ratio criterion for Brauer group of order 3 | false | N2 |
| Nontrivial pure cubic extensions of Q are cyclic | false | N2 |
| Coefficient switch 12 to 36 | everywhere-zero sum and an explicit point | N1 |
| Torsion C_13 over Q(sqrt 17) | exact full group | N1 |
| Torsion C_16 over Q(sqrt -15) | exact full group | N1 |
| Torsion C_18 over Q(sqrt 33) | exact full group | N1 |
| Torsion C_3^2 over Q(sqrt -3) | exact full group | N1 |
| Torsion C_4^2 over Q(i) | exact full group | N1 |
| Fields forced for full level 3 and level 4 | both forced by the Weil pairing | N0 |
| Bad-prime Kodaira symbols and Tamagawa numbers | computed at all 14 bad prime ideals | N1 |

Here $C_n=\mathbb Z/n\mathbb Z$ and ELS abbreviates everywhere locally soluble.

## 2. Local solubility and the exhaustive census

Write $S_{\mathbf a}$ for the surface $F_{\mathbf a}(\mathbf x)=\sum_{i=0}^3 a_ix_i^3=0$ with positive cube-free coefficients. Smoothness over $\mathbb Q$ follows from the partial derivatives $3a_ix_i^2$, and a real point is $(\sqrt[3]{a_1},-\sqrt[3]{a_0},0,0)$. Both facts are N0.

At a good prime $p\nmid 3a_0a_1a_2a_3$, Chevalley-Warning gives a nonzero solution over $\mathbb F_p$, every nonzero solution is smooth, and Hensel's lemma lifts it to $\mathbb Q_p$. This is N0, so only primes dividing $3a_0a_1a_2a_3$ need computation.

At a bad prime, put $e_i=v_p(a_i)\in\{0,1,2\}$ and, for each $k\in\{0,1,2\}$, set $s=p^k$ and $b_i=a_i/s$ when $e_i\ge k$, otherwise $b_i=p^3a_i/s$. Dividing the equation by $p^k$ and replacing the coordinates with $e_i<k$ by $pX_i$ gives the normalized equation $\sum b_iX_i^3=0$.

**Lemma (N0, proved here).** The original equation has a nonzero $p$-adic solution exactly when one of the three normalized equations has a solution with some $b_jX_j$ a unit. Scale a local solution to primitive integral coordinates; its least term valuation is at most 2, and choosing that valuation as $k$ produces the normalized equation. The inverse transformation proves sufficiency.

For $p\ne3$ it suffices to solve the normalized equation modulo $p$ with a unit term. For $p=3$ it suffices to solve modulo 9: cube residues of units modulo 9 are $\pm1$, and a solution modulo 9 has a derivative of valuation 1 in the selected variable.

Changing that variable by a multiple of 3 lifts to modulo 27, and strong Hensel lifting applies because $v_3(F)\ge3>2v_3(F')=2$. Both engines perform the lifts explicitly through $p^3$, including the ramified case.

**Theorem (census, N1).** Among the $\binom{17}{4}=2{,}380$ ordered tuples $1\le a_0\le a_1\le a_2\le a_3\le15$ with every coefficient cube-free, exactly 2,292 are ELS, 88 are locally insoluble, and 2,290 of the ELS tuples carry a rational point of height at most 100. The two remaining tuples are exactly $(3,4,10,15)$ and $(5,9,10,12)$.

The rational search uses $a_0x^3+a_1y^3=-a_2z^3-a_3t^3$ with a dictionary of left-hand sums, so the search is complete at each bound with quadratic cost. The executed counts are:

| Search bound | ELS tuples with a point found | ELS tuples remaining |
| ---: | ---: | ---: |
| 3 | 2,165 | 127 |
| 10 | 2,254 | 38 |
| 30 | 2,284 | 8 |
| 100 | 2,290 | 2 |

Two structured families over the primes $\mathcal P=\{2,3,5,7,11,13\}$ were also exhausted (N1). No Brauer-Manin-obstructed ELS member occurs in either range.

| Family | Parameter range | Total | ELS | ELS with points |
| --- | --- | ---: | ---: | ---: |
| $(1,p,q,pq^2)$ | ordered distinct $p,q\in\mathcal P$ | 30 | 14 | 14 |
| $(1,2,p,2p)$ | $p\in\mathcal P\setminus\{2\}$ | 5 | 3 | 3 |

All 14 soluble members of the first family have witnesses of height at most 10, and all three of the second have witnesses of height at most 3.

**Explicit local certificates (N1).** The following coordinates are in the original sorted coefficient order and all use the scale $s=1$. Each row was verified by direct substitution modulo the stated modulus together with the unit condition, and each engine additionally confirms solubility with its own solver.

| Surface | Modulo 8 | Modulo 27 | Modulo 125 |
| --- | --- | --- | --- |
| $(3,4,10,15)$ | $(1,1,1,1)$ | $(2,1,2,0)$ | $(29,3,4,4)$ |
| $(5,9,10,12)$ | $(5,1,1,1)$ | $(8,2,2,2)$ | $(4,49,4,3)$ |

For example, Cassels-Guy at 3 gives $5(8)^3+9(2)^3+10(2)^3+12(2)^3=2808=104\cdot27$ with first derivative of valuation 1, and at 2 it gives $5(5)^3+9+10+12=656=82\cdot8$ with odd first derivative. Together with the good-prime argument these certificates prove everywhere local solubility of both surfaces.

## 3. Two refuted hypotheses

**Pure cubic extensions (N2).** For a rational noncube $\theta$, the extension $\mathbb Q(\sqrt[3]{\theta})/\mathbb Q$ is not Galois: its other roots require a primitive cube root of unity. The correct cyclic Kummer setup is $k=\mathbb Q(\zeta)$ with $\zeta^2+\zeta+1=0$ and $M=k(\sqrt[3]{\theta})$, corestricted back to $\mathbb Q$.

**The single-ratio criterion (N2).** The condition $a_0a_1/a_2a_3\notin\mathbb Q^{\times3}$ does not imply that the algebraic Brauer quotient has order 3. The surface $x^3+y^3+2z^3+2t^3=0$ has ratio $1/4$, a noncube, yet its algebraic Brauer quotient is trivial by the Picard computation of the next section.

## 4. The geometric Picard calculation

Over an algebraic closure a smooth cubic surface is the blow-up of the plane at six points, so $P=\operatorname{Pic}(\overline S)$ is a unimodular lattice of rank 7 (N0). In Fermat coordinates nine lines form a grid $L_{ij}:X_0+\zeta^iX_1=X_2+\zeta^jX_3=0$ with $L_{ij}^2=-1$, and two distinct grid lines meet exactly when they share a row or column; every row and column sums to the hyperplane class $H$ (N0).

Let $U$ multiply the last two Fermat coordinates by $\zeta$. The lattice generated by $H,L_{00},L_{01},L_{10},L_{11}$ has Gram determinant of absolute value 3, hence is primitive.

The differences $T-UT$, $UT-U^2T$ of a transverse line span a primitive rank-two lattice with Gram matrix $\begin{psmallmatrix}-2&1\\1&-2\end{psmallmatrix}$ of determinant 3. These complementary rank calculations give $P^U=B=\langle H,L_{00},L_{01},L_{10},L_{11}\rangle$ and $H^1(U,P)=0$ (N0, N1).

For the counterexample $(1,1,2,2)$ the remaining action is complex conjugation, a permutation action in the alternate basis $H,L_{11},L_{12},L_{21},L_{22}$; its first cohomology vanishes, and inflation-restriction gives the trivial Brauer quotient claimed in section 3 (N0, N1).

For each exceptional surface the three coefficient ratios relative to the first coefficient are independent modulo rational cubes: the verifier takes the determinant modulo 3 of their valuation matrix at $2,3,5$, and both determinants are $-1$. Over $k$ the splitting group is therefore $C_3^3$ (N1).

After removing $U$, the remaining group shifts rows and columns independently. Let $W$ shift both simultaneously and $\sigma$ shift columns. The $W$-invariant lattice has basis $H$, $R=L_{00}-L_{12}$, $S=L_{01}-L_{10}$, and the remaining action is $\sigma R=S$, $\sigma S=-R-S$ (N0, N1).

Both engines verify these relations inside the relation lattice of the grid: the row and column relations span a rank-five lattice in the ten generators $H,L_{ij}$, and the checks confirm that $W$ fixes $R$ and $S$, that $\sigma R-S$ and $\sigma S+R+S$ lie in that relation lattice, and that $H,R,S$ are independent modulo it.

The norm vanishes on the span of $R,S$, and $\det(\sigma-1)=3$ there, so $H^1(C_3^3,P)\cong C_3$ (N0, N1).

Over $\mathbb Q$ restriction is injective because the full $C_3^3$-invariant lattice is $\mathbb ZH$ with trivial conjugation action. The Hochschild-Serre sequence bounds the Brauer quotient by order 3, and the nonzero adelic sums of section 7 prove the bound is attained. Thus for both exceptional surfaces

$$\operatorname{Br}(S)/\operatorname{Br}(\mathbb Q)\cong C_3,$$

where the quotient is by the image of $\operatorname{Br}(\mathbb Q)$ (N0, N1).

## 5. The cyclic algebra construction

Write the equation as $ax^3+by^3+cz^3+dt^3=0$ and put $A=b/a$, $B=c/a$, $\theta=ad/bc$, so the equation becomes $x^3+Ay^3+Bz^3+AB\theta t^3=0$. Choose a positive integer $n$, replace $\theta$ by the cube-equivalent $\Theta=n^3\theta$, and let $u^3=A$, $w^3=\Theta$. Three rational linear forms $r,s,h$ must satisfy

$$r^3+As^3+A^2h^3-3Arsh=\frac{n^3}{B}(x^3+Ay^3),$$

the left side being the norm of $r+su+hu^2$. The following data work exactly (N1):

| Equation in working order | $A$ | $n$ | $\Theta$ | $(r,s,h)$ |
| --- | ---: | ---: | ---: | --- |
| $(5,10,9,d)$ | 2 | 3 | $3d/2$ | $(-x,\,2x-y,\,2y)$ |
| $(3,15,4,10)$ | 5 | 2 | 4 | $(x,\,x+y,\,y)$ |

The first row reduces to the norm identity $N(-1+2u)=15$ with $u^3=2$, and the second to $N(1+u)=6$ with $u^3=5$; both are checked exactly by the verifier. With $Z=nz$ define the cubic form over $k$

$$f=(r-Z)^3-Z^3+3AZsh+\zeta A(s^3+\Theta t^3)+\zeta^2A^2h^3,$$

and for the cyclic extension $M=k(w)$ use the class $\mathcal B=(M/k,f/\ell^3)$ for any nonzero rational linear form $\ell$; the factor $\ell^3$ makes the expression homogeneous of degree zero with trivial cubic symbol. The desired rational class is $\mathcal A=\operatorname{Cor}_{k/\mathbb Q}\mathcal B$ (N1).

To see that the class extends over the surface, put $U_i=r+\zeta^isu+\zeta^{2i}hu^2$ and $V_i=Z+\zeta^iuwt$. On the surface $\prod_iU_i=-\prod_iV_i$. Set $q_i=-V_i/U_i$ and $G=1+q_0+q_0q_1$, so $\prod q_i=1$. With $\tau$ sending $u$ to $\zeta u$ and $\sigma$ sending $w$ to $\zeta w$, one obtains $\tau G/G=1/q_0$ and, by direct expansion,

$$3f=U_0^2U_1\prod_{j=0}^2\sigma^jG.$$

The verifier proves this polynomial identity by exact interpolation: after clearing denominators it is homogeneous of degree 6, and setting $Z=1$ and testing the full $7^3$ grid proves it coefficientwise (N1).

For the divisor calculation let $L_{ij}$ denote $U_i=V_j=0$ and $D=\operatorname{div}(G)+L_{01}+L_{02}+L_{12}$. The formula for $\tau G/G$ and the row-column divisor relations imply $\tau D=D$, and taking the norm in the $w$-factor gives $N_{M/k}D=\operatorname{div}(f)$.

In degree zero $\operatorname{div}(f/\ell^3)=N_{M/k}(D-H_\ell)$. The cyclic-algebra residue criterion and purity therefore extend the class to the smooth surface (N0, N1).

**The good-prime step, completed (N0, N1).** At every finite prime away from $2,3,5$ the diagonal surface has a smooth proper integral model, the constant cubic algebras are etale, and the divisor-norm calculation extends over the integral model.

No extra vertical component occurs: if the numerator of $G$ vanished on the special fibre then $f$ would be a multiple of $F$ modulo $p$, but $f$ carries an $xz^2$ term with coefficient $-27$ in the first construction and $12$ in the second, a unit for $p\ge7$, while $F$ has no $xz^2$ term at all.

The resulting evaluation lies in the Brauer group of the local integer ring, which is zero.

## 6. Exact cubic Hilbert symbols

Encode cube roots of unity by $1\leftrightarrow0$, $\zeta\leftrightarrow1$, $\zeta^2\leftrightarrow2$, and write $[x,y]_v\in\mathbb F_3$ for the exponent obtained by applying arithmetic local reciprocity to $x$ and evaluating its action on a cube root of $y$; the rational invariant is $[x,y]_v/3$. Changing the reciprocity convention negates all exponents and leaves the obstruction unchanged (N0).

**Tame places (N0).** At a finite place of $k$ away from 3 with residue cardinality $q$, write $x=\varpi^iu$, $y=\varpi^jv$ with units $u,v$. Then

$$\zeta^{[x,y]_v}=\left(\frac{\overline v^{\,i}}{\overline u^{\,j}}\right)^{(q-1)/3},$$

and the sign factor is harmless because $-1$ is a cube. Both engines implement this formula over split and inert primes with their own residue arithmetic.

**The wild place above 3 (N0, N1).** Let $F=\mathbb Q_3(\zeta)$ and $\pi=1-\zeta$, so $\pi^2=3\pi-3$. The four elements $\pi,\zeta,V=1+\pi^2,W=1+\pi^3$ form a basis of $F^\times/F^{\times3}$: the 3-adic logarithm gives $(1+\pi^2\mathcal O_F)^3=1+\pi^4\mathcal O_F$.

Since $(\pi^4)=(9)$ each unit class is uniquely represented modulo 9 by $\pm\zeta^aV^bW^c$, and the verifier checks all 54 distinct unit residues. Writing $x\sim\pi^i\zeta^aV^bW^c$ and $y\sim\pi^j\zeta^dV^eW^f$, the exact symbol is

$$[x,y]_3=2(if-cj)+ae-bd\pmod 3.$$

The derivation runs through $[\pi,W]=2$ (the extension adjoining a cube root of $W$ is unramified with residue equation $z^3-z=1$ and arithmetic Frobenius $z\mapsto z+1$), $[\pi,\zeta]=0$ (Steinberg applied to $1-\zeta=\pi$), and $[\pi,V]=0$, $[\zeta,V]=1$.

The last two come from Steinberg applied to $1+\pi$ and $1+2\pi$, whose exact cube classes are $(0,2,2,0)$ and $(0,1,0,2)$. Alternation and bilinearity finish the proof.

The code additionally checks the Steinberg relation $[x,1-x]=0$ on a deterministic 359-point grid at the wild place, at the inert places above 2 and 5, and at both places above 7 (N1).

## 7. Complete Brauer-Manin evaluations

For all certificates here the only rational primes dividing the coefficients, the Kummer parameters, or the norm construction are $2,3,5$. Section 5 disposes of every other finite prime, and the real place contributes zero because $\operatorname{Br}(\mathbb R)$ has order 2.

At 5 every $\Theta$ is a rational unit whose cube map is bijective on $\mathbb F_5^\times$ and on the principal units of $\mathbb Q_5$, so $\Theta$ is a local cube. Only 2 and 3 can contribute, and corestriction satisfies $\operatorname{inv}_p\operatorname{Cor}(\mathcal B)=\sum_{v\mid p}\operatorname{inv}_v(\mathcal B)$ with one place of $k$ above each (N0, N1).

**Cassels-Guy (N0, N1).** Use the order $5x^3+10y^3+9z^3+12t^3=0$ with $A=2$, $\Theta=18$, $(r,s,h,Z)=(-x,2x-y,2y,3z)$. At 2, primitive solutions modulo 8 force $x,z$ odd and $f\equiv1\pmod2$, so the tame formula gives $[f,18]_2=0$. At 3, primitive solutions modulo 27 force $t$ to be a unit; scaling to $t=1$ and enumerating triples modulo 81 that satisfy the equation modulo 243 gives an exhaustive lifting census:

| $v_\pi(f)$ | $[f,18]_3$ | Lifting residue classes |
| ---: | ---: | ---: |
| 3 | 1 | 2,187 |

The value of $f$ modulo $81=\pi^8$ determines its cube class because $v_\pi(f)+4=7\le8$. Hence $\sum_v\operatorname{inv}_v\mathcal A(P_v)=1/3$ for every adelic point, and global reciprocity excludes a rational point.

**The second surface (N1).** Use the order $3x^3+15y^3+4z^3+10t^3=0$ with $A=5$, $\Theta=4$, $(r,s,h,Z)=(x,x+y,y,2z)$. At 2, primitive solutions modulo 8 force $x,y$ odd and $f\equiv1+\zeta^2=\zeta\pmod2$; since $v_2(4)=2$ the tame formula gives $[f,4]_2=1$. At 3 the same exhaustive lifting gives:

| $v_\pi(f)$ | $[f,4]_3$ | Lifting residue classes |
| ---: | ---: | ---: |
| 1 | 0 | 2,187 |

Consequently $\sum_v\operatorname{inv}_v\mathcal A(P_v)=1/3$ on the entire adelic space, proving the second Hasse-principle failure.

**Theorem (exhaustive classification, N1).** Among all 2,380 ordered positive cube-free coefficient tuples of height at most 15, the complete list of Brauer-Manin-obstructed ELS diagonal cubic surfaces is $\{(3,4,10,15),(5,9,10,12)\}$.

The exact local test excludes 88 tuples; of the remaining 2,292 the complete bounded search supplies rational points on 2,290; for each of the other two the constructed class has constant nonzero adelic invariant sum. This exhausts the box.

## 8. The coefficient-switching law

Consider $S_d:5x^3+10y^3+9z^3+dt^3=0$ for $d\in\{4,6,12,36\}$, with Kummer parameter $\Theta_d=3d/2$. The same construction applies to each member, and the exact computation gives the following law for the constructed class, all entries being invariant exponents modulo 3 (N1):

| $d$ | $\Theta_d$ | Image at 2 | Image at 3 | Possible totals | Rational witness |
| ---: | ---: | --- | --- | --- | --- |
| 4 | 6 | $\{0\}$ | $\{0,1,2\}$ | $\{0,1,2\}$ | $(1,0,-1,1)$ |
| 6 | 9 | $\{0\}$ | $\{0,1,2\}$ | $\{0,1,2\}$ | $(1,1,-1,-1)$ |
| 12 | 18 | $\{0\}$ | $\{1\}$ | $\{1\}$ | impossible |
| 36 | 54 | $\{0\}$ | $\{0\}$ | $\{0\}$ | $(-3,-6,-1,4)$ |

In particular $12\mapsto36$ sends the invariant $1\mapsto0\pmod3$. Returning to the original coefficient order, the switched surface is $5x_0^3+9x_1^3+10x_2^3+36x_3^3=0$ with rational witness $(-3,-1,-6,4)$: direct substitution gives $-135-9-2160+2304=0$ (N1).

The wild calculation at $d=36$ rescales primitive solutions, which force $3\mid x,y$ and $t$ a unit: writing $x=3X$, $y=3Y$, $t=1$ yields $15X^3+30Y^3+z^3+4=0$, and the evaluation cubic is divisible by 27, a cube that is removed. The complete lifting census is (N1):

| $d$ | $v_\pi$ after normalization | Counts for symbols 0, 1, 2 |
| ---: | ---: | --- |
| 4 | 1 | 1,458, 1,458, 1,458 |
| 6 | 3 | 729, 729, 729 |
| 12 | 3 | 0, 2,187, 0 |
| 36 | 1 | 2,187, 0, 0 |

**Limitation of universal switching laws (N2).** The perturbations $12\mapsto4$ and $12\mapsto6$ both produce rational points although the constructed local invariant at 3 takes every value. A rational point guarantees an adelic point orthogonal to the Brauer group; it does not force the invariant sum to vanish on every adelic point.

The table also disproves a rule depending only on the new coefficient modulo 3: $6,12,36$ are all congruent to zero modulo 3 and exhibit three different invariant images.

## 9. Conductors, finite-field counts, and zeta functions

**Conductor convention (N0, N1).** The conductor used here is the Artin conductor of the rational geometric Picard representation. For the three unordered partitions of the coefficients into pairs form $r_1=a_0a_1/a_2a_3$, $r_2=a_0a_2/a_1a_3$, $r_3=a_0a_3/a_1a_2$, write each ratio modulo cubes as $uv^2$ with $u,v$ coprime positive squarefree integers, and set

$$D(u,v)=\begin{cases}3u^2v^2,&u^2\equiv v^2\pmod9,\\ 27u^2v^2,&\text{otherwise},\end{cases}$$

the absolute pure cubic discriminant formula, with the split cube-class case read as the quadratic cyclotomic factor of conductor 3. The Picard representation is a trivial line plus the three corresponding two-dimensional representations, so $N_{\rm Pic}=\prod_{i=1}^3D(u_i,v_i)$.

The executed conductor census (N1) gives minimum 27 over the whole box, attained by exactly 14 tuples, with $N_{\rm Pic}(3,4,10,15)=7{,}873{,}200$ and $N_{\rm Pic}(5,9,10,12)=70{,}858{,}800$. The smallest conductor among the obstructed members of this box is therefore 7,873,200; this is a bounded minimality statement.

**Diagonal point counts (N0, N1).** For $p\nmid3a_0a_1a_2a_3$, cubing permutes $\mathbb F_p$ when $p\equiv2\pmod3$, giving $\#S(\mathbb F_p)=1+p+p^2$. When $p\equiv1\pmod3$, let $k_p$ count the cube ratios among $r_1,r_2,r_3$; expanding the cubic exponential sums by Gauss sums and using $G(\chi)G(\bar\chi)=p$ gives

$$\#S(\mathbb F_p)=1+p^2+p(3k_p-2).$$

Each complementary partition contributes 2 when its ratio is a cube and $-1$ otherwise. The verifier checks the formula against direct affine convolution counts at eight primes for both exceptional surfaces (N1):

| Prime | 7 | 11 | 13 | 17 | 19 | 23 | 31 | 37 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $(5,9,10,12)$ | 36 | 133 | 183 | 307 | 381 | 553 | 900 | 1,407 |
| $(3,4,10,15)$ | 36 | 133 | 144 | 307 | 324 | 553 | 993 | 1,407 |

**Zeta functions (N0).** For $p\equiv1\pmod3$,

$$Z(S/\mathbb F_p,T)=\frac{1}{(1-T)(1-p^2T)(1-pT)^{1+2k_p}(1+pT+p^2T^2)^{3-k_p}},$$

and for $p\equiv2\pmod3$,

$$Z(S/\mathbb F_p,T)=\frac{1}{(1-T)(1-p^2T)(1-pT)^4(1+pT)^3}.$$

**A non-diagonal cubic (N1).** Over $\mathbb F_2$ consider $C:X_0^2X_1+X_1^2X_2+X_2^2X_3+X_3^2X_0=0$, smooth because its gradient permutes the coordinate squares. Both engines build the fields $\mathbb F_{2^m}$, $1\le m\le6$, independently (one by shift-and-reduce multiplication, one by log tables over a self-found irreducible polynomial) and count:

| $m$ | 1 | 2 | 3 | 4 | 5 | 6 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $\#C(\mathbb F_{2^m})$ | 11 | 29 | 89 | 369 | 1,121 | 4,289 |
| primitive trace $s_m$ | 2 | 2 | 2 | 6 | 2 | 2 |

With $s_m=(\#C(\mathbb F_{2^m})-1-2^{2m})/2^m-1$, Newton's identities give $P_{\rm prim}(U)=1-2U+U^2-U^4+2U^5-U^6=(1-U)^2(1-U^4)$, so

$$Z(C/\mathbb F_2,T)=\frac{1}{(1-T)(1-4T)(1-2T)^3(1-16T^4)}.$$

## 10. Quadratic-field elliptic torsion

Mazur's theorem gives the 15 rational torsion groups, and the quadratic-field classification of Kamienny and Kenku-Momose gives the 26 possibilities (N0). Use the generalized Weierstrass model $E:y^2+a_1xy+a_3y=x^3+a_2x^2+a_4x+a_6$ recorded by $[a_1,a_2,a_3,a_4,a_6]$, with $t=\sqrt D$ in the indicated field.

**Models and generators (N1).**

| Group | $D$ | Weierstrass coefficients | Generators |
| --- | ---: | --- | --- |
| $C_{13}$ | 17 | $[-9+2t,-74+18t,-74+18t,0,0]$ | $(0,0)$ |
| $C_{16}$ | $-15$ | $[16+t,-60+4t,-60+4t,0,0]$ | $(0,0)$ |
| $C_{18}$ | 33 | $[-7-2t,-27-5t,1-t,0,0]$ | $(-14-2t,-136-24t)$ |
| $C_3^2$ | $-3$ | $[0,0,1,0,0]$ | $(0,0),\ (-1,(t-1)/2)$ |
| $C_4^2$ | $-1$ | $[1,-2,0,-9,0]$ | $(3t,-6+3t),\ (9,18)$ |

**Modular construction of the cyclic examples (N1).** Start from the Tate normal form $E(b,c):y^2+(1-c)xy-by=x^3-bx^2$ with $P=(0,0)$, set $c=s(r-1)$, $b=rc$, so $2P=(b,bc)$, and use the chord recurrences through $P$ to get affine modular equations.

For order 13 the equality $x_7=x_6$ gives $r(s-1)^3(rs-2r+1)-(r-s)^3=0$; restricting to $r=3+2s$ leaves the factor $s^2-s-4$, and $s=(1-\sqrt{17})/2$, $r=3+2s$ give $c=10-2\sqrt{17}$, $b=74-18\sqrt{17}$, an explicit quadratic point of the nonsingular Tate locus of $X_1(13)$.

For order 16 the equation $x_9=x_7$ on the slice $r=s-6$ leaves the factor $s^2-5s+10$, and $s=(5+\sqrt{-15})/2$ gives $c=-15-\sqrt{-15}$, $b=60-4\sqrt{-15}$ with $[16]P=\mathcal O$ and $[8]P\ne\mathcal O$.

For order 18, $t=\sqrt{33}$, $s=(7+t)/2$, $r=s^2-s+1$; after scaling by $6+t$ in Weierstrass weights $1,2,3$ the model becomes $y^2+(-7-2t)xy+(1-t)y=x^3+(-27-5t)x^2$.

Here $P=(0,0)$ has order 9, $T=((t-17)/8,-(61+19t)/16)$ has order 2, and $G=P+T=(-14-2t,-136-24t)$ satisfies $[18]G=\mathcal O$ with $[9]G\ne\mathcal O$ and $[6]G\ne\mathcal O$. Each construction ends with an exact group computation that excludes cuspidal or lower-order specializations.

**Full level 3 (N0, N1).** Let $t=\sqrt{-3}$ and $E_3:y^2+y=x^3$ with $P=(0,0)$, $Q=(-1,(t-1)/2)$, both of exact order 3. At a flex the normalized tangent line has divisor $3[R]-3[\mathcal O]$, so the Weil pairing gives $e_3(P,Q)=-L_P(Q)/L_Q(P)=(-1-t)/2$, a primitive cube root of unity.

The nine sums $iP+jQ$ are distinct, so $E_3[3]\subset E_3(K)$. The Weil pairing is Galois equivariant and nondegenerate, so full rational 3-torsion forces a primitive cube root of unity into $K$, and since $K$ is quadratic, $K=\mathbb Q(\sqrt{-3})$.

**Full level 4 (N0, N1).** Take $t=i$ and $E_4:y^2+xy=x^3-2x^2-9x$ with $P=(3i,-6+3i)$, $Q=(9,18)$; their doubles are $2P=(0,0)$ and $2Q=(4,-2)$, both of exact order 4.

For a point $R$ of exact order 4 put $f_R=L_R^2/(x-x(2R))$, whose divisor is $4[R]-4[\mathcal O]$. The calculation gives $f_P(Q)=-27-36i$, $f_Q(P)=-36+27i$, and therefore $e_4(P,Q)=i$. The script also enumerates the 16 distinct sums.

The same equivariance argument forces $K=\mathbb Q(i)$ whenever a quadratic field contains the full 4-torsion.

**Exact upper bounds by reduction (N0, N1).** At a prime of good reduction with residue characteristic $p>2$ the formal logarithm identifies the reduction kernel with a torsion-free group, so reduction injects all torsion and $\#E(K)_{\rm tors}$ divides the gcd of the reduced point counts. The executed certificates, where $(p,r,N)$ means $t=\sqrt D$ reduces to $r\bmod p$ with $N$ points on the reduced curve:

| Group | First good prime | Second good prime | GCD | Constructed subgroup |
| --- | --- | --- | ---: | ---: |
| $C_{13}$ | $(19,6,13)$ | $(43,19,52)$ | 13 | 13 |
| $C_{16}$ | $(17,6,16)$ | $(19,2,16)$ | 16 | 16 |
| $C_{18}$ | $(17,4,18)$ | $(29,2,36)$ | 18 | 18 |
| $C_3^2$ | $(7,2,9)$ | $(13,6,9)$ | 9 | 9 |
| $C_4^2$ | $(13,5,16)$ | $(17,4,16)$ | 16 | 16 |

The upper bounds coincide with the independently established subgroup orders, so all five displayed groups are the exact full torsion groups (N1).

**Isogeny-graph exclusions (N1).** A $K$-rational cyclic isogeny of prime degree $\ell$ requires an invariant line in $E[\ell]$, so at any good prime away from $\ell$ the Frobenius polynomial $X^2-a_pX+p$ must have a root modulo $\ell$.

Testing every element of $\mathbb F_\ell$ at the first good prime excludes degree 5 for $E_{13}$, $E_{18}$, $E_3$, $E_4$ and degree 7 for $E_{16}$. These are individual graph-edge exclusions; no complete isogeny graph classification is asserted.

## 11. Bad reduction, Kodaira symbols, and Tamagawa numbers

Use the standard invariants $b_2=a_1^2+4a_2$, $b_4=a_1a_3+2a_4$, $b_6=a_3^2+4a_6$, $b_8=(b_2b_6-b_4^2)/4$, and $c_4=b_2^2-24b_4$, $c_6=-b_2^3+36b_2b_4-216b_6$, $\Delta=-b_2^2b_8-8b_4^3-27b_6^2+9b_2b_4b_6$, with the identity $c_4^3-c_6^2=1728\Delta$ checked exactly (N0).

For the three cyclic examples and the full-level-4 example, $\gcd(|N(c_4)|,|N(\Delta)|)=1$, so all their bad reduction is multiplicative, the displayed models are locally minimal, and the Kodaira type is $I_{v_{\mathfrak p}(\Delta)}$.

For split multiplicative reduction the Tamagawa number is $n$ at a type $I_n$ place; for nonsplit it is 1 when $n$ is odd and 2 when $n$ is even. The multiplicative split test at odd residue characteristic is the square criterion for $-c_6$; at inert primes this is equivalent to the norm being a square in the prime field.

At residue characteristic 2 the engines count the singular reduced cubic including its nodal point, which distinguishes the split and nonsplit nodal cases (N0, N1).

At the split primes above 2 the labels $0,1$ refer to the two residues of $\omega=(1+\sqrt D)/2$; at odd split primes the label is the residue of $\sqrt D$. The complete bad-prime table (N1), all 14 rows asserted by both engines:

| Curve | Prime ideal | Kodaira type | Splitting | Tamagawa |
| --- | --- | --- | --- | ---: |
| $E_{13}$ | $2,\omega=0$ | $I_{13}$ | split | 13 |
| $E_{13}$ | $2,\omega=1$ | $I_{13}$ | split | 13 |
| $E_{13}$ | 5 inert | $I_1$ | nonsplit | 1 |
| $E_{16}$ | $2,\omega=0$ | $I_{16}$ | split | 16 |
| $E_{16}$ | $2,\omega=1$ | $I_{16}$ | split | 16 |
| $E_{16}$ | 3 ramified | $I_8$ | split | 8 |
| $E_{16}$ | 5 ramified | $I_4$ | split | 4 |
| $E_{16}$ | 7 inert | $I_1$ | split | 1 |
| $E_{18}$ | $2,\omega=0$ | $I_9$ | split | 9 |
| $E_{18}$ | $2,\omega=1$ | $I_{18}$ | split | 18 |
| $E_3$ | 3 ramified | IV | additive, split components | 3 |
| $E_4$ | 3 inert | $I_4$ | split | 4 |
| $E_4$ | $5,t=2$ | $I_4$ | split | 4 |
| $E_4$ | $5,t=3$ | $I_4$ | split | 4 |

**The additive exception over $\mathbb Q(\sqrt{-3})$ (N1).** The curve $E_3$ has $\Delta=-27$. Put $t=\sqrt{-3}$, a uniformizer above 3, and translate $x=X-1$, $y=Y+(t-1)/2$; the equation becomes $Y^2+tY=X^3-3X^2+3X$. Here $v_t(\Delta)=6<12$, proving minimality.

In Tate's algorithm $a_6=0$, $b_8=0$, $b_6=-3$, so $v_t(b_6)=2$, which gives Kodaira type IV.

Both engines derive the row from the translated model rather than storing it: the component polynomial $T^2+(a_3/t)T-a_6/t^2$ is computed from the translated coefficients as $T^2+T$, its two distinct roots over $\mathbb F_3$ are counted, and the Tamagawa number $1+2=3$ follows.

## 12. Verification design

The bundle contains two engines that share mathematical conventions and certificate labels but no code. The primary verifier works from the coefficient box upward: a normalized-equation local solver with explicit Hensel lifts, a dictionary point search, cyclotomic arithmetic in the basis $1,\pi$, and slope-based elliptic addition.

The independent oracle recomputes everything through different algorithms: wheel factorization, a meet-in-the-middle local solver with Newton lifts, cyclotomic arithmetic in the basis $1,\zeta$, log-table binary fields over self-found irreducible polynomials, and two-pointer convolution counts.

It also uses discriminant point counting over prime fields, repeated-addition scalar multiplication, breadth-first subgroup closure, and Bareiss determinants. Each engine reconstructs the same certificate and compares it byte-for-byte against CERTIFICATES.json.

Every published table value is asserted by a check that raises on mismatch. The census counts 2,380, 2,292, 88, and 2,165, 2,254, 2,284, 2,290; both family rows 30, 14, 13, 14, 14, 14 and 5, 3, 3, 3, 3, 3; the conductor minimum 27 with multiplicity 14 and the obstructed values 7,873,200 and 70,858,800.

The same holds for the six local certificate rows, the five lifting-class censuses with their 1,458, 729, and 2,187 counts, the ten reduction counts, all 14 Kodaira and Tamagawa rows, the sixteen diagonal point counts, and the six cyclic counts with their zeta polynomial.

No bare assert statement appears in any script, so optimized mode cannot silence a verification.

The source audit belongs to the bundle verifier, not to the math engines: verify_bundle.py parses all four scripts and rejects float literals, the power operator, true division, assert and match statements, unapproved imports, and non-integer JSON numbers.

The mutation suite runs 18 paired semantic faults, each changing the same datum in both engines, plus 26 damaged certificates and 44 authenticated runtime crashes. It requires that no crash is ever scored as a mathematical rejection.

## References

- J. W. S. Cassels and M. J. T. Guy, *On the Hasse principle for cubic surfaces*, Mathematika 13 (1966), 111-120.

- J.-L. Colliot-Thelene, D. Kanevsky, and J.-J. Sansuc, *Arithmetique des surfaces cubiques diagonales*, Lecture Notes in Mathematics 1290, Springer, 1987.

- Yu. I. Manin, *Cubic Forms. Algebra, Geometry, Arithmetic*, Birkhauser, 1986.

- J.-P. Serre, *Local Fields*, Springer, 1979. Local reciprocity, Kummer theory, and ramified unit filtrations.

- B. Mazur, *Modular curves and the Eisenstein ideal*, Publications Mathematiques de l'IHES 47 (1977), 33-186.

- M. Kenku and F. Momose, *Torsion points on elliptic curves defined over quadratic fields*, Nagoya Mathematical Journal 109 (1988), 125-149.

- S. Kamienny, *Torsion points on elliptic curves and $q$-coefficients of modular forms*, Inventiones Mathematicae 109 (1992), 221-229.

- J. Tate, *Algorithm for determining the type of a singular fiber in an elliptic pencil*, Lecture Notes in Mathematics 476, Springer, 1975.

- J. H. Silverman, *The Arithmetic of Elliptic Curves*, Springer, 1986, and *Advanced Topics in the Arithmetic of Elliptic Curves*, Springer, 1994.
