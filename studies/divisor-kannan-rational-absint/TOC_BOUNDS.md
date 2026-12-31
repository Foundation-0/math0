# Exact coding bounds and a dimension-one exception

[Ben-Aroya and Ta-Shma (2013)](https://doi.org/10.4086/toc.2013.v009a005) is about divisors on curves. Write $d=\deg G$, $K=\ell(G)$, $N=\#X(\mathbb F_q)$, $Y$ for the number of evaluation points and $b=\log_2 q$ integral. All logs below are binary. The cited geometric theorems are inputs. The deductions below apply at all indicated sizes. The exact finite checks are in `check_toc()` of `verify_divisor_kannan_exact.py`.

## N0 · Construction and rounding

For $0\le d<Y$ a nonzero section has at most $d$ evaluation zeros, by degree zero of a principal divisor. Thus evaluation is injective, designed distance is $Y-d$, and actual distance can exceed it. Each nonzero field symbol contributes $q/2$ ones in its Hadamard block. The resulting parameters are $n=Yq$, $k=bK$ and character bias at most $e=d/Y$. The deviation of the fraction of ones from $1/2$ is at most $e/2$. Count indexed samples including repetitions. For example every inner mask zero gives the zero row, so a claim of $Yq$ distinct vectors does not follow..

For Theorems 2.6 and 3.7 take $0<e\le1/2$, $L=\log(1/e)$, $H=1$ or $L$ respectively, $ke^2\le H$ and $T=k/(e^2 H)$. Here $k$ is the input size. For $T\ge16$ take the largest $p=2^a$ with $p^4\le T$. Then $T<16p^4$, $ep\le1$, and $a\le L<4+4a$ since $H\le1/e$ and $T\ge1/e$. Set $q=p^2$, $r=\lfloor ep^3\rfloor\le p^2$, $t=\lfloor r/(p+1)\rfloor<p$. The trace fibers on $y^p+y=x^{p+1}$ have size $p$, giving $Y=p^3$. Eisenstein in $x$ at $y$ gives irreducibility. Bézout bounds the zeros of each nonzero polynomial of total degree at most $t$ by $(p+1)t\le ep^3$. The elementary basis size satisfies

$$M=\binom{t+2}2>\tfrac12(ep^3/(p+1))^2\ge (2/9)e^2p^4>k/(72H).$$

In §3.3 the pole weights $ip+j(p+1)$, $0\le j<p$, are distinct by reduction modulo $p$. The exact dimension is $K=\sum_{j=0}^{p-1}\max(0,1+\lfloor(r-j(p+1))/p\rfloor)\ge M$. This also proves the displayed lower bound $(ep^3/(2(p+1)))^2$ despite rounding. Thus §2 has $M>k/72$ bits for $H=1$ and §3 has $2aK>k/288$ for $H=L$. Both use $p^5\le T^{5/4}$ samples. If $T<16$, $k<8$ and a one-bit uniform sample of length two suffices. For $1/2<e<1$ under either regime $k<4$, so that sample suffices up to the stated big-O..

**Comparison with (3.1) and (3.2)**. For Reed–Solomon choose the least $b\ge1$ with $b2^b\ge k/e$, then $K=\lceil k/b\rceil$, $d=K-1<eq$. For $b\ge2$, $q<4k/(eb)$ by minimality and $\log(k/e)\le2b$, so $n\le64(k/(e\log(k/e)))^2$. The case $b=1$ is direct. More generally if $g\le\sqrt q$ then $Y\le4q$. Assume $d\ge1$. If $q\ge(k/e)^2$, use $n\ge q$. Otherwise $b<2\log(k/e)$ and $n\ge Y^2/4\ge(k/(e\log(k/e)))^2/64$ using $d\ge K/2$.

Above the genus take $d\ge2g$, $g\ge\sqrt q$. Riemann–Roch gives $K=d-g+1\le d$. Hasse–Weil gives $Y\le4g\sqrt q$, hence $q\ge1/(4e^2)$ and $n\ge k/(8e^3L)$. Indeed $q/b\ge1/(8e^2 L)$ for $b\le2L$ by this lower bound on $q$, and for larger $b$ by monotonicity of $2^b/b$ on positive integers. For the upper example, at dyadic $e=2^{-L}$ take $q=16/e^2$, $d=2g$, $Y=2g/e$. A square-field family approaching $N/g=\sqrt q-1$ supplies enough places eventually. Then $n\le16k/(e^3L)$. The constant in $q=\Theta(e^{-2})$ matters, since literal $q=1/e^2$ would require $N/g\ge2\sqrt q$ asymptotically. The script checks parameter arithmetic only for this family.

## N0 · Explicit lower bound for Theorem 4.1 when K ≥ 2

For $0<e=d/Y\le1/2$, $D=\log(k/e)$, $A=(k/(eD))^2$, $B=k/(e^{5/2}D)$, the bound is $n\ge\min(A,B)/144$..

For Lemma 4.5 normalize first by a nonzero $f\in L(G)$, replacing $G$ by $G+(f)$ so the new space $S=L(G)/f$ contains 1. Use $F'=\mathbb F_q(S)$ and $m=[F:F']$. Downstairs put $G''_{P'}=\max_i(-v_{P'}s_i)$ for a basis of $S$. Multiplication of valuations by ramification indices gives $\mathrm{Con}(G'')\le G+(f)$, hence $S\subseteq L(G'')\subseteq S$ and $md'\le d$. Restriction gives $Y'\le Y\le mY'$, hence $d'/Y'\le e$. For a disjoint representative apply weak approximation **in $F'$ at the coefficients of $G''$**. This clarifies the symbols. Ratios of sections still generate $F'$. The details for conorm and length are. Thus we may use the generating system with $d\le eY$, retaining the original $e,k,q$ and only reducing length. The same normalization justifies the pencil argument $N\le d(q+1)$ for noneffective input.

* If $q>k/e^3$, then $n>B$. Otherwise $b\le3D$.
* For $K=2$, $q\ge1/(2e)$ by the pencil bound and $Y\ge1/e$. Thus $n\ge1/(2e^2)\ge A/72$.
* For $Y\le4q$, $n\ge Y^2/4\ge K^2/(16e^2)\ge A/144$. This uses $d\ge K-1$, correcting the unshifted comparison in the printed proof.
* For $Y>4q$, $K\ge3$, Hasse–Weil forces $g>\sqrt q$ and $N\le4g\sqrt q$. Put $h=K-2$ and $d-1=uh+v$, $0\le v<h$. Theorem 4.4 gives $g\le u(u-1)h+u(2v+1)\le2d^2/h$. Thus $Y\le8e^2Y^2\sqrt q/h$, yielding $n\ge h\sqrt q/(8e^2)\ge B/(72\sqrt2)$. Here $h\ge K/3$ and $q\ge1/(2e)$. This keeps the shifts and the two different log factors.

**N1 · Refinement to $1/64$.** Still assuming $b\le3D$, $K=2$ gives $q\ge2/(3e)$ since $q+1\le3q/2$, so $n\ge A/54$. For $K\ge3$ and $Y\le3q$, use $d\ge2K/3$ to obtain $n\ge4A/243$. For $Y>3q$ the inequality $q+1<N/2$ still gives $N\le4g\sqrt q$. With $C=u(u-1)h+u(2v+1)$, the identity $(d-1)^2-hC=uh(h-1)+v^2$ gives $g\le d^2/h$. Hence $n\ge h\sqrt q/(4e^2)\ge B/(36\sqrt2)$. All branches imply $n\ge\min(A,B)/64$. This improves the explicit deduction above, with no change to the published asymptotic order or claim of optimality.

**OBSTRUCTION · Literal dimension-one case.** For $p=2^a$ on the same Hermitian curve take $G=Q_\infty$, $Y=p^3$. The first positive pole number is $p$, so $K=1$, $k=2a$, $e=p^{-3}$, $n=p^5$. Since $D\le5a$, $\min(A,B)\ge4p^6/25$. The ratio tends to zero. Actual bias is zero but the paper explicitly fixes the designed parameter. Lemma 4.2 requires $K>1$. This exception concerns Theorem 4.1 as written, outside the high-dimensional problem.

## N1 · Finite equality and a matched control

For $p=4$ use the plane model over $\mathbb F_2[z]/(z^4+z+1)$. Linear forms $aX+bY+cZ$ on its 64 affine points and $[0:1:0]$ have the following zero counts from all 4,095 nonzero coefficient triples. Homogeneous evaluation uses the degree-five hyperplane system, with the extra zero at infinity exactly when $b=0$.

| Sample | Number of forms by zero count |
|---|---|
| Affine | 0 → 15, 1 → 960, 4 → 240, 5 → 2880 |
| Projective | 1 → 975, 5 → 3120 |

This gives $[65,3,60]_{16}$ and exact Griesmer equality $60+4+1=65$. Distance 61 is impossible at length 65. At fixed $d=5,K=3$ the Griesmer length cap alone is 69. Swapping the two $x$ labels 0 and 1 preserves both coordinate marginals and the sample size but raises the maximum zeros to 7. The verifier checks all Hadamard weights and rejects this control as a Hermitian census along with eight other corruptions. This finite calculation makes no asymptotic optimality claim.
