# Two concentric circles and their center

This replaces §5 of [the earlier two-circle proof](baseline/algebra/TWO_CIRCLES.md). The argument below treats sets **containing** the center. For sets omitting it, §§1–4 of that proof apply.

**Claim.** Let \(P\) contain the common center of two circles of positive radii, with every other site on their union. If no three sites are collinear, the number of distinct positive distances is at least \(\lfloor |P|/2\rfloor\).

We use [Grynkiewicz, *A Step Beyond Kemperman’s Structure Theorem*, pp. 3–4](https://www.diambri.org/Mathpdfs/kemperman-revised-draft.pdf) for Kneser's theorem, the definitions of elementary pairs, and the finite abelian group version of Kemperman's structure theorem (KST). We spell out what happens at each quotient because the original sum may lose aperiodicity.

## 1. A difference-set estimate

Call a nonempty pair \(X,Y\) in a finite abelian group eligible if
\[
 Q=|X+Y|=|X|+|Y|-1
\]
and either the sum has trivial translation stabilizer or some sum has exactly one representation in \(X\times Y\). Write \(D_X=X-X\) and similarly for \(Y\). We need
\[
 \max(|D_X|,|D_Y|)\ge Q. \tag{A}
\]
When the sum is aperiodic and \(Q\) is even, the inequality is strict.

Here is an induction on group order, with the one-element case immediate.

* **I.** For a singleton summand, the other has size \(Q\) and its differences contain a translate of it. Equality implies this other summand is a coset. Indeed all its translates by negatives of its elements then coincide, so every difference stabilizes the set. An aperiodic sum forces \(Q=1\) in this equality case.
* **II.** For two progressions with the same step of order \(h\ge Q\), the larger summand has size \(b\ge(Q+1)/2\) and \(\min(h,2b-1)\) differences. Aperiodicity forces \(h>Q\) since equality would fill the step coset. When \(Q\) is even we also have \(2b-1>Q\).
* **III.** The summands lie in cosets of a group of order \(Q\) and fill one such coset by addition. One has more than half the available positions, so its differences fill the group. Aperiodicity requires \(Q=1\).
* **IV.** After translation and reflection of one summand, the sets are complementary in a group of order \(Q+1\). For unequal sizes the larger differences fill that group. For equal sizes \(Q\) is odd. A difference \(t\) missing from the first half \(U\) would satisfy \(U+t=U^c\), and there is at most one such \(t\) because \(U\) is aperiodic by type IV.

For a non-elementary pair KST gives a nontrivial subgroup \(J\). Each summand consists of full \(J\)-cosets with at most one partially occupied coset. For \(\pi\) the quotient map, the pair \(\pi X,\pi Y\) is eligible by KST (i)–(ii), with a uniquely represented sum and
\[
 Q'=|\pi(X+Y)|=|\pi X|+|\pi Y|-1\ge2 .
\]
Indeed if each projection were a singleton, the two nonempty exceptional parts in KST would be the entire summands and would already form an elementary pair by (iv). In the quasi-periodic decomposition, a full coset belonging to the periodic part cannot meet the exceptional part, since the parts are disjoint.

If \(|\pi X|\ge2\), then
\[
 D_X=\pi^{-1}(\pi X-\pi X). \tag{B}
\]
For a nonzero projected difference, two distinct occupied cosets realize it and at least one is full. Fixing an element of the other and varying over the full one realizes the whole difference coset. For zero use differences inside a full coset. The same reasoning works for \(Y\).

By induction some projected difference set has size at least \(Q'\), so its projected summand has at least two elements and (B) applies. Thus
\[
 Q\le |J|Q'\le\max(|D_X|,|D_Y|). \tag{C}
\]
The first inequality is strict if \(X+Y\) is aperiodic, as equality would fill all its occupied \(J\)-cosets. This proves (A) including the stated strengthening.

## 2. The finite reduction

Here and below a pair of finite sets \(E,F\) of angles, possibly taken modulo a finite subgroup, generates a finitely generated abelian group
\(\Gamma=K\oplus\mathbb Z^d\), with \(K\) its finite torsion subgroup. Put \(L=E+F\) and form
\[
 \mathcal U=\{0\}\cup E\cup F\cup(E-E)\cup(F-F)\cup L\cup(L+L).
\]
For any required size bound \(N\), choose an odd prime \(p>N\) larger than the absolute value of every free coordinate of every element of \(\mathcal U-\mathcal U\). Use
\[
 \rho:\Gamma\to G_0=K\oplus V,\qquad V=(\mathbb Z/p\mathbb Z)^d,
\]
reducing only the free coordinates. Three properties will be used.

1. The reduction is injective on \(\mathcal U\). For two elements there, equal images in \(V\) already imply equal original free coordinates, even when their \(K\)-coordinates differ.
2. Aperiodicity of \(L\) persists. A period of \(\rho L\) has form \(\rho(l_1-l_0)\) for two elements of \(L\). For each \(l\in L\) we then have \(\rho(l+l_1)=\rho(l'+l_0)\) for some \(l'\in L\). Injectivity on \(L+L\) gives the same equality before reduction. Hence \(L+(l_1-l_0)\subseteq L\), with equality by finiteness, so the period is zero. All sum representation counts also persist by injectivity on \(E,F,L\).
3. For any subgroup of \(K\) viewed inside \(G_0\), two elements of \(\mathcal U\) have images in the same coset exactly when their original difference lies in that subgroup. This follows from property 1 and the unchanged \(K\)-coordinate. In particular the number of occupied cosets and their occupancies lift unchanged.

This proves that (A) and its strict version also apply to the original finite angle sets, with the same cardinalities.

## 3. How the distinguished difference set arises

Take a smallest counterexample among sets containing the center and write \(k\) for its distance count. Its size is \(2k+2\), since any larger set would have a counterexample subset of that size still containing the center. There are \(N=2k+1\) noncentral sites, with \(k\ge2\) since four equidistant points cannot lie in the plane. We use squared distances throughout.

If only one circle is occupied, its angle set \(A\) satisfies \(N\le|A-A|\le2k+1=N\). The upper bound counts zero and at most two opposite angles per positive squared chord. By the equality argument in type I, \(A\) is a full coset of an order-\(N\) subgroup. Its \(k\) positive squared chords exhaust the budget, yet none equals the squared radius, as that requires an angle of order six and \(N\) is odd. So there are two occupied layers of unequal radii.

Let \(A,B\) be their angle sets in \(\mathbb R/(2\pi\mathbb Z)\), and \(S=A-B\). Cross distances depend injectively on the cosine of the difference, so \(|S\cup(-S)|\le 2k=N-1\). Let \(H\) be the stabilizer of \(S\), finite since its translates of any one element of \(S\) are distinct points of \(S\). Write \(m=|H|\), bars for projection modulo \(H\), \(a=|\bar A|,\ b=|\bar B|,\ q=a+b-1\), and \(\delta=m(q+1)-N\ge0\). Kneser's theorem gives
\[
 mq\le|S|\le |S\cup(-S)|\le N-1<m(q+1).
\]
Both middle sizes are multiples of \(m\), so \(S=-S,\ |S|=mq,\ \delta<m\), and \(\bar A-\bar B\) is aperiodic of size \(q\). A period in the quotient would lift to a period of \(S\) since \(S\) is a union of full cosets.

The occupied cosets on the two layers have total vacancies \(\delta<m\), with at least two occupied cosets counted across the layers. At least one is more than half full. If \(m\) were even, this coset would contain an antipodal pair, collinear with the center. Thus \(m\) is odd. Also \(0,\pi\notin S\) by collinearity with the center. Negation on \(S\) has no fixed point, so \(mq\), hence \(q\), is even.

For a layer with at least two occupied cosets, any two such cosets have combined occupancy at least \(2m-\delta>m\). Every difference in their difference coset is therefore realized, by intersecting one occupied subset with the appropriate translate of the other. Some coset in this layer is more than half full, yielding all of \(H\) as well. The layer's difference set thus has size \(m\) times its projected size, and at most \(2k+1=N\). A one-coset layer has projected difference size one. If \(\delta>0\), both projected sizes would be at most \(q\), contradicting the strict version of (A) for \(\bar A,-\bar B\). Thus \(\delta=0\), both layers are unions of full \(H\)-cosets, and the larger projected difference size is exactly \(q+1\).

Order the two summands \(\bar A,-\bar B\) as \(E,F\) so \(|E-E|=q+1\). Normalize the radius of the corresponding layer to one and let the other radius be \(r>0,\ r\ne1,\ s=r^2\). The actual angular differences \(T\) of the normalized layer are the full lift of \(E-E\), unchanged by reflection, with \(|T|=m(q+1)=N\). They include zero and exclude \(\pi\). Their \(k\) positive squared chords
\[
 C=\{2-2\cos t:t\in T,\ t\ne0\}
\]
exhaust all distances. In particular \(1,s\in C\), so \(\pi/3\in T\) by symmetry. Its image \(\tau\in E-E\) has even order. The order is \(6/|\langle\pi/3\rangle\cap H|\), and \(m\) is odd.

## 4. Torsion descent with fixed projection to \(V\)

Apply §2 to \(E,F\) with this \(N\). Start with \(X_0=\rho E,\ Y_0=\rho F,\ \tau_0=\rho\tau\), and \(\nu_0:G_0\to V\) the coordinate projection. We keep the same distinguished summand throughout. Write
\[
 D_i=X_i-X_i,\quad D'_i=Y_i-Y_i,\quad
 Q_i=|X_i+Y_i|,\quad R_i=|D_i|.
\]
The invariants in the finite abelian group \(G_i\) are as follows.

1. \(Q_i=|X_i|+|Y_i|-1\). At level zero the sum is aperiodic and \(Q_0=q\) is even. At every later level it has a uniquely represented element.
2. \(|D'_i|\le R_i\le N\), with \(R_i\) odd. Initially \(R_0=q+1\), and at every later level \(R_i=Q_i\).
3. A homomorphism \(\nu_i:G_i\to V\) factors \(\nu_0\) through the quotient maps so far. The image \(\tau_i\in D_i\) of \(\tau_0\) has even order and satisfies \(\nu_i(\tau_i)=0\).

At level zero the first two facts follow from §§2–3. For the third, reduction retains the entire torsion subgroup, hence the exact order and zero free component of \(\tau\).

**One non-elementary step.** Suppose the invariants hold and the pair is not elementary. Take the subgroup \(J_i\) from KST, write \(\pi_i:G_i\to G_{i+1}=G_i/J_i\), and project \(X_i,Y_i,\tau_i\) to obtain their next values. As in §1, KST gives invariant 1 for the next pair and \(Q_{i+1}\ge2\). By (C),
\[
 Q_i\le |J_i|Q_{i+1}\le R_i.
\]
At level zero the first inequality is strict by aperiodicity and \(R_0=Q_0+1\). At later levels \(Q_i=R_i\). In either case
\[
 |J_i|Q_{i+1}=R_i. \tag{D}
\]
Both factors are odd, and \(1<|J_i|<R_i\le N<p\).

If \(\pi_i X_i\) were a singleton, \(D_i\subseteq J_i\) would contradict \(R_i>|J_i|\). Thus (B) applies to the distinguished set and gives \(D_i=\pi_i^{-1}(D_{i+1})\). By (D), \(R_{i+1}=R_i/|J_i|=Q_{i+1}\). For \(Y_i\) either its projection is a singleton, with one difference, or (B) gives \(|D'_{i+1}|=|D'_i|/|J_i|\le Q_{i+1}\). This proves invariant 2 without switching summands.

The image of \(J_i\) under \(\nu_i\) is trivial because its order divides \(|J_i|<p\) and every nonzero element of \(V\) has order \(p\). Hence \(\nu_{i+1}(\pi_i x)=\nu_i(x)\) is well-defined. The order of \(\tau_{i+1}\) is the order of \(\tau_i\) divided by \(|\langle\tau_i\rangle\cap J_i|\), an odd divisor. Thus \(\tau_{i+1}\) is still nonzero of even order and maps to zero in \(V\). This proves invariant 3.

**Termination.** Every step strictly reduces the group order. At the first elementary pair we prove \(\nu_i(D_i)=\{0\}\), or obtain a contradiction.

* **I.** Since \(D_i\) has a nonzero element, \(Y_i\) is the singleton and \(|X_i|=Q_i\). For \(i>0\) equality \(|D_i|=|X_i|\) makes \(D_i\) a subgroup of odd order, impossible for \(\tau_i\). At \(i=0,\ q\ge4\), let \(J\) stabilize \(D_0\). By Kneser, \(q+1=|D_0|\ge2q-|J|\). Hence \(|J|\ge q-1>(q+1)/2\) and \(|J|\) divides \(q+1\). So \(|J|=q+1\) and \(D_0=J\) since \(0\in D_0\), again impossible. If \(i=0,\ q=2\), then \(X_0\) has two elements and \(D_0=\{0,\tau_0,-\tau_0\}\), which maps to zero.
* **II.** Write \(\alpha_i\) for the common step. The nonzero element \(\tau_i\) equals \(j\alpha_i\) with \(1\le|j|\le |X_i|-1<Q_i+1\) and in fact \(|j|<Q_i\le N<p\). Since \(j\nu_i(\alpha_i)=0\) and \(j\) is invertible modulo \(p\), the step maps to zero. All of \(D_i\) consists of multiples of this step.
* **III.** At level zero the sum would fill a coset of order \(q\ge2\), contradicting aperiodicity. At later levels \(D_i\) would lie in a subgroup of odd order \(Q_i\), excluding \(\tau_i\).
* **IV.** At level zero \(D_0\) would lie in a subgroup of odd order \(q+1\), again excluding \(\tau_0\). At later levels this type has no uniquely represented sum, contradicting invariant 1.

**Lifting back.** In each surviving case the terminal image of \(D_i\) in \(V\) is zero. At every preceding step \(\pi_j(D_j)=D_{j+1}\) and \(\nu_j=\nu_{j+1}\circ\pi_j\), so \(\nu_0(D_0)=\{0\}\). Property 1 of §2 applied to \(E-E\) and zero shows that every original projected difference has zero integer free coordinates. Thus \(E-E\subseteq K\). For \(t\in T\) some positive multiple of \(t\) lies in \(H\), and multiplying once more by \(m\) gives zero. **Every angle in \(T\) has finite order.**

## 5. The case \(m>1\)

Now \(m\ge3\) is odd. Let \(C_m\) denote the positive squared chords of a regular unit \(m\)-gon. Full cosets on both layers imply \(C_m\subseteq C,\ sC_m\subseteq C\). Also \(s\in C\), so \(s=2-z-z^{-1}\) for a root of unity of order \(l\ne1,6\), since \(s\ne0,1\).

Some conjugate of \(s\) is at least two. For \(l=2\) this is immediate. Otherwise use a primitive exponent \(a\) with angle \(2\pi a/l\) between \(\pi/2\) and \(\pi\). Take \((l-1)/2\) for odd \(l\), \(l/2-1\) for \(4\mid l\), and \(l/2-2\) for \(l\equiv2\pmod4,\ l\ge10\). The first exponent is coprime to \(l\) since \(2a=l-1\). In the last two cases \(a\) is odd and any common divisor divides two or four, respectively.

Work in the cyclotomic field of a common multiple of the orders in \(T\) and \(m\). The exponent taking \(z\) to the desired primitive root lifts to a unit modulo the common multiple by additionally requiring residue one at primes absent from \(l\), using the Chinese remainder theorem. The resulting automorphism permutes \(C_m\) and sends all of \(C\) into \([0,4]\). But \(\max C_m=2+2\cos(\pi/m)\ge3\), so the image of \(sC_m\) includes a number at least six. This contradicts \(sC_m\subseteq C\).

## 6. The case \(m=1\)

Here \(q=2k\ge4\) and \(N=q+1\). The cross distances have \(k\) distinct squared values since \(|S|=2k\), \(S=-S\) and \(0,\pi\notin S\). Their set is exactly \(C\). Return to the **first** pair in §4. Types I, III and IV have been excluded there.

**Non-elementary first pair.** By (B) and (D), the reduced \(T\) is a union of full \(J_0\)-cosets, and the reduced \(S\) has \(N-1\) elements in cosets with total capacity \(N\). The subgroup \(J_0\) has odd order at least three and lies in \(K\) since \(\nu_0(J_0)=0\). By property 3 of §2 these coset counts and occupancies hold for the actual angles. Add the unique missing angle \(t_*\) to \(S\) and put \(u=1+s-2r\cos t_*>0\).

On any full \(J_0\)-coset the sums of \(\cos t\) and \(\cos(2t)\) vanish by geometric series, so the mean of \(\cos^2 t\) is \(1/2\). Over \(T\) the first two moments of \(2-2\cos t\) are therefore \(2,6\). Since \(T\) contains zero with chord zero and all other angles occur in opposite pairs,
\[
 \sum_{c\in C}c=N,\qquad \sum_{c\in C}c^2=3N .
\]
Over the completed \(S\), each \(c\in C\) is counted twice before the extra term \(u\). The same cosine averages give
\[
 2N+u=N(1+s),\qquad 6N+u^2=N(1+4s+s^2).
\]
Thus \(u=N(s-1)>0\) and \(u^2=N(s-1)(s+5)\), whence \(u=s+5\). The upper bound \(u\le(1+r)^2\) gives \(r\ge2\) from the latter expression. From the former it gives \(N(r-1)\le r+1\), so \(r\le(N+1)/(N-1)<2\), a contradiction.

**Type II first pair.** The step is in \(K\) by §4. All reduced elements of each progression have the same free component, hence so do the original elements of that summand by §2. Since torsion coordinates were retained exactly, the progressions lift with the same step \(\alpha\) of order \(h\ge2k\). We have \(6\mid h\) because \(\pi/3\in T\subseteq\langle\alpha\rangle\). Equality \(h=2k\) makes \(S\) a full coset, so \(h\ge2k+2\). The distinguished progression has length \(k+1\) since \(\min(h,2|E|-1)=2k+1\), leaving the other length \(k\). Thus
\[
 C=\{2-2\cos(j\alpha):1\le j\le k\}.
\]
The progression \(S\) has \(2k<h\) terms. Its starting angle \(t_0\) is the unique one without predecessor in \(S\) for step \(\alpha\). The reverse negative progression has the same set, so \(2t_0=-(2k-1)\alpha\). Its angles are consequently \(\pm(j-1/2)\alpha\) for \(1\le j\le k\), with a possible common shift by \(\pi\).

Take a cyclotomic automorphism sending \(\exp(i\alpha)\) to \(\exp(2\pi i/h)\) and extend it to the half-step as in §5. The half-step maps to one of the two square roots, producing only a common sign on all the odd half-step cosines. Extend further to an embedding adjoining \(r\), whose image \(r'\) is real and nonzero since \(s'=r'^2\) is a positive chord. Injectivity gives \(s'\ne1\). As the cross list equals \(C\), the same transformed set is given by
\[
 2-2\cos(2\pi j/h),\qquad
 1+s'\ \pm\ 2r'\cos((2j-1)\pi/h),\qquad 1\le j\le k .
\]
The sign is common. Both lists are strictly monotone since their sampled angles are in \((0,\pi)\). Reverse the second if necessary so the lists agree term by term. For \(k\ge3\), any interior index of either list satisfies
\[
 x_{j-1}+x_{j+1}-2\cos(2\pi/h)x_j=2U(1-\cos(2\pi/h))
\]
by the cosine addition formula, with \(U\) its constant term. Reversal preserves this identity. Hence \(2=1+s'\), impossible.

For \(k=2\), the first list contains \(1\), forcing \(j/h=1/6\) at \(j=1\) or \(2\). If \(h=6\) the second list includes \(1+s'\), larger than both allowed values \(1,s'\). If \(h=12\) then \(s'=2-\sqrt3\). To represent \(1\) in the second list requires an absolute cosine of \(\sqrt{2-\sqrt3}/2<1/2\), but its cosines are \(\cos(\pi/12)\) and \(\cos(\pi/4)\), both greater than \(1/2\). This finishes the proof.
