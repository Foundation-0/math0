# Generic uniqueness, arithmetic filtrations and tensor rank

## Findings

**Low height and shortness can serve as a recognition principle.** Once there is a solution, every successful construction of a competitor has the same generic value. This removes a comparison proof from each subsequent construction. Existence, the admissibility of the construction and the passage from generic equality to a particular local predicate remain separate obligations.

**The lower bound in the construction of `ShtukaOf` measures a flag pairing.** Its tensor factor is a free module rank. The passage to a bound on the number of simple bilinear terms requires a map that makes missing terms observable. Two such maps are developed here. A family of low perturbations detects the kernel of an input flattening. An integral reduction with a per-term budget detects where output columns escape the common lifts of two flags.

| Result proved here | Exact scope |
|---|---|
| A test set works exactly when it meets every competing presentation's failure set. The smallest number of test deletions that destroys rigidity is the minimum failure count. | Arbitrary ranked filtrations, with a chosen solution. Finite tests for the numerical minimum. |
| The nonunique budget region is the union of upper orthants rooted at joins of competing costs. A change of generic solution forces a forbidden join. | Two monotone budgets with attained costs. There is also a formulation using test sets alone. |
| All paths ending in successful candidates in the same fibre agree generically. Exact gluing of the representatives can still fail. | Arbitrary generic equivalence for the first assertion. A cycle test is necessary and sufficient for bijective transitions. |
| An invisible low perturbation must be generically trivial. A rank-\(k\) matrix ball then gives \(R\ge k\max(a,b)\) for the observing bilinear map. | A specified linear observation and a generically faithful perturbation family over a field. |
| The one-pole tower has multiplication rank \(\binom{K+1}{2}\) on its \(K\)-dimensional initial space. All affine rational evaluations preserve this rank for \(q>2\) and lose exactly \(K-1\) for \(q=2\). | Multiplication into the function field and its evaluation quotient, respectively. |
| Free linearization of a width-\(m\) Laver table has \(R\ge 2^{m+1}-m-1\), with equality at \(m=2\). For \(m\ge2\) it has geometric border rank at least \(2^m+\lceil 2^m/8\rceil\). | Any coefficient field, after introducing a basis vector for each table element. |

Even fixing the regular trace pairing and unital filtered algebra laws leaves ordinary multiplication rank undetermined. Section 4.2 gives an explicit pair of ranks two and three on the same binary plane.

These are derivations and checks relative to the supplied material. I make no priority claim. The report identifies each use of a theorem from outside the finite verification.

## 1. What is being axiomatized?

### The three types

1. **Generic boxes (S1).** Fix a representation \(\rho\) and the generated order \(O=\mathbb Z_\ell[\rho(G_K)]\). The input to a comparison is a family of box flags on finite residue carriers. Its output is an equivalence at each admissible modulus and cut. The scale, index, prime windows and fibre are part of the type. See [the challenge, lines 28118–28190](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L28118-L28190) and [the seven fields, lines 28646–28689](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L28646-L28689).
2. **Signed intersection data (S2).** `Grand.Shtukas` supplies a numerical functional on products of divisor classes, a signing condition, tests against majorized fixed chains, determinant covariance and an exceptional chain in a tube. The action on a product of polytope classes has factor \(|\det h|^{\mathrm{frank}(n)}\). None of the arguments of this functional is supplied by a generic box comparison. See [the separate structure, lines 16–35](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/AllRanks/Defs/Shtukas.lean#L16-L35).
3. **Modifications at legs (S3).** `ShtukaCondition` concerns a characteristic-zero jet filtration \(T(\mu)\) indexed by positive reals. Each jet has descending subspaces of the dual, starts at the whole space, and eventually vanishes. The six fields specify density of \(\mathcal T\), compact support, left constancy, strictly ordered leg positions \(a_i\), nontrivial types, and one uniform small-dilation rule. For \(t\in\mathcal T\) just above 1 the change from \(T(\mu/t)\) to \(T(\mu)\) is trivial outside \((a_i,ta_i]\) and has the prescribed type inside. See [jet positions and modifications](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/Shtukas/Defs.lean#L221-L230).

These statements have different domains and codomains. Below, independence means failure of a proposed inference in the stated abstraction. It does not rule out a comparison theorem with further geometric inputs.

### The exact quantifiers in S1

Write \(\sim\) for `Same` in the indicated fibre. It tests every \(\epsilon>0\), then eventually positive \(c\downarrow0\), then eventually \(i\) in the ultrafilter, with reduced distance at most \(\epsilon\sqrt{U_i}\). In the generic fibre the reduction is the identity. A morphism tests whether moving a product flag by \((x,y)\mapsto(x,y+fx)\) preserves its class. A bound at \(a\) tests these shears for every allowed \(n,t,t'\), with \(\ell^{t_i-t'_i}\) satisfying the size bound at **\(-a\)**. A vector is tested as the column taking scalar 1 to that vector.

* Low height includes the generic lattice conditions. For each \(n_i=O_{\mathcal U}(U_i)\), \(t_i\le n_i\), and each eventually positive \(m\) with \(\log m_i=o_{\mathcal U}(U_i)\), there exists a representative \(Z'\) of that tested flag, generically equivalent to it, of eventual height \(\le s_i\sqrt{U_i}/m_i\). The witness is inside the test quantifiers.
* Shortness quantifies over prime sequences and size exponents \(a\), subject to the size and good-prime conditions, then nearly all places above them and all admissible lifts \(F\). In the place fibre at \(s\) the **mark** \(\rho(F)\) is a vector at \(\theta a\).
* Uniqueness compares any index family \(Y\) satisfying these requirements to the chosen family at every tested \((n,t)\) in the **generic** fibre. Competitors need not arise from one function of scale.

In particular the word “transport” in the shortness hypothesis refers to testing a marked column. Field 4 is stronger. It requires bounded conjugation by \(\rho(F_i^{j_i})\) and its inverse, at exponent zero in the fibre at \(s\), between the scales \(p_i^{j_i}s_i\) and \(s_i\), for arbitrary natural \(j_i\). Fields 2 and 3 impose scale invariance and place lattices. Field 7 includes the unit, addition of exponents under multiplication, and the equivalence with boundedness of \(y\mapsto\tau(yx)\). The trace parameter is specified separately. The representation-level existence target also asks for matrix trace, semisimplicity, a cofinite trace bound and a single scale family working for every index and positive scale.

The polynomial exponent in the height numerator is inessential **in this one field**. Replacing \(\sqrt U\) by \(h>0\) with \(\log(h/\sqrt U)=o_{\mathcal U}(U)\) simply permutes the multipliers. To match the old test \(m\), use \(m'=mh/\sqrt U\) in the new one. This does not rescale the distance in `Same`. Nor does generic agreement imply a pointwise cutoff. Changing a family only on an unbounded ultrafilter-small set preserves all eventual comparisons. If there are no good windows, the shortness predicate can even be vacuous. A separate uniqueness assumption has real content.

### The calculation actually used to construct the candidate

For a flag \(Y\) and a map \(f\), the operator is
\[
  r_\phi(Y,f)=-\langle Y,\operatorname{quot}(\ker f)\rangle_\phi .
\]
The pairing takes the index limit of the reduced pairings divided by \(U_i\), followed by the depth limit. This is a signed, normalized real statistic. For capped flags of widths \(L_F,L_G\), integrating the height inequality for specialized meets over both thresholds gives
\[
 \int [\Delta_\omega(P_\omega(F,G)-P(F,G))]_+\,d\omega
 \le L_G\operatorname{ht}(F)+L_F\operatorname{ht}(G).
\]
Indeed the marginal terms cancel, the positive part of an integral is bounded by the integral of the positive part, and each threshold height occurs over the full width of the opposite flag. This step needs the source height inequality. A rank function alone does not supply it.

Let \(d=\mathrm{rk}_R O,\ u=\mathrm{rk}_R M\), \(R=\mathbb Z_\ell\). The spread \(S\) uses marks \(m\mapsto\rho(\mathrm{Frob}_v)\otimes m\), a normalized prime-window weight proportional to \(\log(p_v)/p_v\), and a Harder–Narasimhan average rescaled by \(1/s\) after weighting by \(sd\). Specializing to the scalar digit box gives the intended candidate. Trace covectors with \(\operatorname{tr}(z_k\rho(g_j))=\ell^e\delta_{kj}\) after clearing a fixed denominator give spanning up to a bounded loss. The source's local-to-generic comparison is needed to turn these tests into the inequality at the truncation \(D_t\). In its hypotheses,
\[
 r(S,D_t)\ge r(S,\mathrm{id})=d\,r(Y,\mathrm{id})
 =du\log\ell\lim_{\mathcal U}t_i/U_i=:L .
\]
The factor \(d\) is the rank of a free module. The norm estimate \(\|S_i\|^2\le du\,t_i\log\ell+\epsilon U_i\) for every positive \(\epsilon\) gives normalized energy \(E\le L\). With \(\Lambda=\operatorname{quot}(\ker D_t)\) the normalized squared opposition defect is
\[
 0\le E-2r(S,D_t)+L\le L-2L+L=0 .
\]
All three inequalities are tight. More generally errors \(E\le L+\eta,\ r\ge L-\xi\) give defect \(\le\eta+2\xi\). This produces the opposition equation in the box construction. It does not construct a decomposition of a trilinear array. See [the spread argument](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Shtukas/Shtuka/Existence.lean#L140-L169).

The later [assembly of the representation theorem](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Shtukas/Shtuka/RepresentationHasShtuka.lean#L51-L99) assumes state, noise, height-average and existence machinery. Its uniqueness branch tests the competitor at exponent zero on a negligible prime window, applies the outgoing-map comparison and then equality from the order comparison. Its conjugation and algebra branches separately use Frobenius facts, the unit, equivalences of map tests, and composition. Confusing these branches would turn an existence theorem with substantial premises into a false implication about arbitrary filtrations.

**A finite covector check.** Put \(A=\mathbb Z/16\), let \(D\) reduce both coordinates modulo 4, and take the two rows \(\phi_j\) of \((I+2\,\mathrm{swap})\,\mathrm{diag}(2,4)\). For \(W\le A^2\) write \(l(f)=\log_2|f(W)|\). On \(W\cap\ker D\) the joint covector kernel has length at most three, since the left factor is invertible and the two coordinate kernels in \(4A\) have sizes two and four. The joint image embeds into the product of the individual images there. Thus
\[
 l(\mathrm{id})\le l(D)+3+\sum_{j=1}^2 (l(D,\phi_j)-l(D)).
\]
Counting directly gives \((l(\mathrm{id}),l(D),\text{sum of increments})=(5,2,0)\) for \(8A\times A\) and \((8,4,1)\) for \(A^2\). Both are tight. This elementary cardinality argument illustrates the bounded loss. It does not identify an arbitrary spread with a subgroup.

The higher-rank comparison study gives a more specific route to uniqueness under a **fixed integral basis** of Frobenius marks, each realized on a positive-mass set above a fixed good prime. Its finite displacement estimate is
\[
 D_B(v)\le 2E+\sqrt{(\delta+2E)^2+16b/(c m_0 w)} .
\]
Here \(D_B\) is the generic shear displacement divided by \(\sqrt U\), \(E\) the normalized endpoint approximation error, \(\delta\) the normalized local displacement on mass \(w>0\), \(b\sqrt U\) the clipping scale and \(cs\) the depth. The approximant uses multiplier \(m_0\). The order of choice matters. Use tameness for clipping, then a small fixed \(c\) for local shortness at exponent zero, then large \(m_0\) for the height term. The source comparison from the basis shears to the digit box then identifies both competitors with that box. This route requires the measure, uniformization and flag-displacement estimates of that study. For a mark spread over increasingly many residues there need not be a fixed positive \(w\).

A useful finite check takes weights \(w_j\ge0,\ \sum w_j=1\) and normalized mark coordinates \(-dw_j\) against \(\mathbf1\). Then \(r=d\), \(E=d^2\sum w_j^2\), and \(E-d=\sum(dw_j-1)^2\). For \(k\) occupied coordinates, \(kE\ge d^2\) by Cauchy–Schwarz. Only after choosing the diagonal array \(\sum dw_j e_j^{\otimes3}\) does \(k\) become an ordinary and border rank, by its displayed expansion and its diagonal minor.


## 2. Forward deductions from the minimal package

Let \(X\) be the raw candidates on a given carrier, with all required lattice conditions built into \(X\). A ranked filtration gives nested pieces \(F_a(x)\) with rank invariant under equality and strictly increasing under proper inclusion. Use increasing cuts for cost bounds. Reversing the sign of the index gives the descending convention. Write \(x\sim y\) for equality of the generic readouts at all tested levels. Distinct raw representatives may agree in this sense. The arguments only require an equivalence relation unless ranks are used.

Let \(H_i(x)\) mean that a representative of the \(i\)-th readout meets the height cap. Let \(S_j(x)\) be a local test. No invariance of \(S_j\) under \(\sim\) is assumed. Write
\[
 G(x)=(\forall i\,H_i(x))\land(\forall j\,S_j(x)),\qquad
 \mathsf U:\quad G(x)\land G(y)\ \Longrightarrow\ x\sim y .
\]
A chosen \(x_*\) with \(G(x_*)\) is a **separate** premise. With it, \(\mathsf U\) is equivalent to comparison of every successful competitor with \(x_*\). Without it the empty feasible set satisfies \(\mathsf U\). Even existence and uniqueness together give no canonical raw representative.

### 2.1 Exact test removal and robustness

On the disjoint union \(D=I\sqcup J\), let \(B(y)\) consist of the failed tests of \(y\). For any retained set \(C\subseteq D\),
\[
 \text{every candidate passing }C\text{ is equivalent to }x_*
 \quad\Longleftrightarrow\quad
 \forall y\not\sim x_*,\ C\cap B(y)\ne\varnothing. \tag{1}
\]
A disjoint rival passes everything retained. Conversely any successful rival witnesses disjointness. This proves both directions even when distinct presentations of one generic value fail different tests.

Three quantitative consequences follow.

* For a finite list of \(N\) raw rivals choose one failure per rival. At most \(N\) tests suffice, and \(N\) may be necessary. Each of \(N\) marks can reject just its own rival. If the tests descend to classes, one can instead count rival classes. Without descent, take one success and two presentations of a single rival, each failing a different sole test. Both tests are necessary.
* With finite tests of nonnegative deletion costs \(c_t\), the exact cost of destroying isolation is \(\min_{y\not\sim x_*}\sum_{t\in B(y)}c_t\), with empty minimum \(+\infty\). Removing every failure of a minimizing rival works. Any deletion that destroys isolation must cost at least that much. Thus tolerating every deletion of \(e\) unit tests is equivalent to each rival failing at least \(e+1\).
* With infinitely many rivals there need be no finite certificate. Use one failure per positive integer, plus a solution passing all. Conversely if the rival presentations form a compact space and each failure condition is open, (1) is an open cover and admits a finite subcover. Compactness is additional.

The examples are realized by distinct one-step lines with equal height and one local predicate per test. If the test is required to be membership of a marked vector, use the coordinate hyperplanes missing one standard basis vector as rivals and the whole space as \(x_*\). With the same generic rival and different failures, use hidden presentation tags.

### 2.2 The exact frontier as budgets vary

First use only test sets. If successes for two systems pass a common subsystem for which \(\mathsf U\) holds, they agree generically. Thus success values are constant on each connected component of the graph of nonempty unique systems joined by inclusion. This is useful when there is no single strongest family of tests common to all vertices.

For a numerical version allow height and shortness costs \(d(x)=(h_x,s_x)\) in a product of chains, with success at \(b\) exactly when \(d(x)\le b\). This version assumes attained costs, as holds for finite sets of presentations. Then the entire failure region for uniqueness is
\[
 \{b:\neg\mathsf U_b\}
 =\bigcup_{x\not\sim y}\uparrow(d(x)\vee d(y)),                 \tag{2}
\]
where the join is coordinatewise maximum. Both candidates pass exactly above that join. Hence within a join-closed region of unique budgets **every nonempty budget selects the same class**, even for incomparable budgets. A proposed switch of class forces the join to be excluded. For costs \((0,1),(1,0)\) on \(h+s\le1\), both classes occur at unique budgets. Admitting \((1,1)\) immediately breaks uniqueness. Formula (2) should not be applied to an unattained infimum in the original ultrafilter problem.

### 2.3 Confluence, information loss and gluing

At a fixed target, all successful path endpoints agree generically, even if intermediate representatives differ. This is \(\mathsf U\) applied to the endpoints. In particular every loop returning a successful candidate fixes its generic class. If an assigned arrow sends successes to successes, it defines a unique map between the nonempty solution quotients. Any two composites between the same such quotients agree. Extending that assertion to all candidates would require descent on all classes.

There is a sharper inverse diagnostic. Suppose an observation \(D:X\to Z\) satisfies
\[
 H(y)\land D(y)=D(x_*)\ \Longrightarrow\ S(y),
\]
where \(H,S\) abbreviate all height and all local tests. Then \(H\cap D^{-1}(D(x_*))\subseteq[x_*]\). Indeed the left side consists of successful competitors. Conversely if shortness on the low locus is exactly equality of this observation with its base value, this inclusion is equivalent to uniqueness. This criterion concerns **one fibre**. It imposes no injectivity on other fibres. Section 4 applies it to tensors.

For raw gluing let a connected graph have nonempty feasible sets \(G_v\) and specified bijections \(f_e:G_v\to G_w\) on edges, with reverse maps inverse. At each vertex \(\mathsf U_v\) holds. Choose a spanning tree and let \(P_v\) be transport from its root. A compatible raw family exists exactly when
\[
 \bigcap_{e:v\to w\text{ outside the tree}}
 \operatorname{Fix}(P_w^{-1} f_e P_v)\ne\varnothing .           \tag{3}
\]
Every tree-compatible family is \(x_v=P_v x_0\). Substitution gives precisely the displayed conditions, proving necessity and sufficiency and a bijection with root choices. This part uses only the specified bijections. Uniqueness explains why the obstruction disappears on generic classes.

For the binary tags of §3 take three vertices and edge maps \(b\mapsto b\oplus c_e\). All mark and height predicates hold at each selected vertex. Exactly two raw sections exist for even parity and none for odd parity. This realizes a local family with no global representative **for this descent problem**. Even individual fixed points of different loops would not suffice without a common one. A geometric application must first specify actual restriction or descent maps.

## 3. When algebra and transport really follow

**Competitor lemma.** Let \(A:X\to X\). For each height test construct a low representative of \(A(x)\) from the tested witness of \(x\) and its shortness. Prove the shortness of \(A(x)\) from the two original predicates. These are the two premises of `Window.Change`. They imply \(G(Ax)\) whenever \(G(x)\). Hence \(F_a(Ax)=F_a(x)\) generically for every level. No equivariance of a chosen representative is needed. One may also use just this construction at a single successful point.

For a height estimate of the form \(\operatorname{ht}(Az)\le C_i\operatorname{ht}(z)\) with \(C_i>0,\ \log C_i=o_{\mathcal U}(U_i)\), the input multiplier \(mC\) pays exactly for the output test \(m\), provided that the operation transports the tested equivalence. This is a sufficient height proof. It pays no shortness cost and does not control an additive error independent of \(m\).

| Extra typed data | Consequence after comparison |
|---|---|
| A moved filtration with \(v\in F_a(x)\iff gv\in F_a(Ax)\) | \(v\in F_a(x)\iff gv\in F_a(x)\). For bijective \(g\) this is equality under transport. |
| A candidate envelope containing \(1\) at zero and \(F_a(x)F_b(x)\) at \(a+b\) | The original generic filtration is unital and multiplicatively closed with these exponents. |
| A polar candidate with \(F_a(Ax)=\{v:\forall b,\ w\in F_b(x)\Rightarrow \tau(wv)\in C_{a+b}\}\) | The original membership predicate equals the trace-map bound to the specified scalar filtration \(C\). |
| A candidate in a tensor, symmetric, or dual target that passes that target's tests | Equality with any chosen solution there. Associativity or permutations agree **on the generic solution** when both paths pass. |

The inclusions and polar identity describe the **new** candidate before comparison. One can form the product envelope by taking the increasing span of the specified products and unit. Its admissibility is often the hard step. For genuine place-fibre conclusions the relevant membership and map predicates must descend along the proved generic comparison, or a local comparison must be proved directly. In particular an ordinary polar description of a filtered space must first be identified with the source shear test. Neither step is implicit in \(\mathsf U\).

**An example with no unused hypotheses.** In \(A=\mathbb F_2\times\mathbb F_2\) use coordinate multiplication, unit \(u=(1,1)\), \(\tau(a,b)=a+b\). The five subspaces \(L\) are zero, the two axes, the diagonal and \(A\). Let \(F_0=L,\ F_{n>0}=A\) and rank be dimension. Each raw candidate also has a tag \(b\in\{0,1\}\). Test \(i=0,1\) admits a presentation with the same \(L\) and cost \(\dim L+2[b\ne i]\le1\). Thus low means \(\dim L\le1\). Neither tag works for both tests. Short means \(u\in L\). Low accepts four subspaces and short accepts two. Their intersection is exactly the diagonal, with **two distinct presentations**.

Swapping coordinates, taking the unital product envelope and taking the trace polar all preserve admissibility. Explicitly the envelope sends zero and the diagonal to the diagonal and the other three spaces to \(A\). The polar exchanges zero with \(A\), interchanges axes and fixes the diagonal. This follows by testing the dot product. Use \(C_0=0,\ C_{n>0}=\mathbb F_2\), so the only nontrivial scalar test has \(a=b=0\). The formulas for these three candidates hold for every \(L\). Comparison now gives all three conclusions. The Lean file checks the entire table and constructs the witnesses.

The same two-level construction works over \(K=\mathbb Q\) and \(K=\mathbb F_3(t)\) with all subspaces of \(K^2\) and the specified linear parameter \(\tau(a,b)=a-b\). The only line containing the unit is \(K(1,1)\), and testing the trace against \(z(1,1)\) gives \(z(a-b)\), vanishing for all \(z\) exactly on that line. The line is stable under exchange and coordinate multiplication. This parameter is a difference of characters. It is not the regular representation trace in these characteristics. The verifier samples rational inputs and polynomials of degree at most one over \(\mathbb F_3\), retaining the full product through degree two. The proof, including the test at \(z=1\), works for all rational functions.

**Sharp failures.** Mark just \(e_1\) instead. Low and short uniquely select its axis, moved by the swap and distinct from its trace polar. In \(\mathbb F_2^4\), cap the dimension at three and mark \(1100,1010,1111\). These independent marks force the even-parity hyperplane. It contains the unit but the product of the first two marks is \(1000\), outside. This disproves automatic multiplication even with a unit. A zero trace makes every trace-map test pass and cannot characterize a proper cut. All examples have genuine nested subspaces and strict dimension rank.

### Integral functoriality that does work

For two integral realizations \(\sigma,\sigma'\) of the same rational lift intertwined by \(D\), conjugation maps the integral group span onto its partner. It takes each integral combination to the same combination of corresponding matrices. Rational invertibility identifies all relations, and multiplication and matrix trace are preserved. Thus the actual generated orders are isomorphic even if \(D\) has a nonunit determinant. Use the induced bijections on **intrinsic** quotients at every level. For input and output bijections \(u,v\),
\[
 (u\times v)\operatorname{shear}(f)=
 \operatorname{shear}(vfu^{-1})(u\times v).
\]
Naturality of reduction, rank, height, products and the quotient charts then identifies all the reduced distance tests with unchanged exponents. This is relabelling of the entire problem, including competitors.

For rank two, with the inverse determinant twist, \(\Gamma^2 V\) models the trace kernel and \(\operatorname{Sym}^2V\) the quotient by scalars. Indeed \(V^*\simeq V\otimes\det^{-1}\), trace is alternating contraction and the identity spans the alternating tensor line. The mixed invariant maps to twice the mixed coinvariant. Recovering \(X\in M_2\) from \((t,[X])\) requires the single congruence \(t=\operatorname{tr}X\bmod 2\) for any lift of the class. The glued image has index two. In general \((t,dX-tI)\) on \(M_d\) has inverse \((B+tI)/d\) on the glued image. Separate ambient reductions can cost \(v_\ell(d)\) digits, intrinsic ones cost zero. At 5 the matrices \(5I\) and \(\left(\begin{smallmatrix}3&-4\\4&3\end{smallmatrix}\right)\) have identical Gram \(25I\) and determinant 25 but different residue ranks, zero and one.

A new representation need not have the target order one guesses. Over \(\mathbb Q\) take the two characters \(1,\chi\) of a group of order two together. Their diagonal matrix span has dimension two. Simultaneous tensor action has only the two characters \(1,\chi\) and still has span dimension two. The tensor of the two spans has dimension four. This rules out the naive order identification even before height and shortness are tested.


## 4. From uniqueness to bilinear complexity

Let \(T:V\times B\to C\) be bilinear over a field \(K\). Ordinary rank is the least \(r\) allowing \(T(v,b)=\sum_{\nu=1}^r f_\nu(v)g_\nu(b)c_\nu\). Geometric border rank uses Zariski closure after extension to an algebraic closure.

### 4.1 An observable perturbation theorem

Choose a successful \(x_*\) and a family \(p:K^n\to X\) of low perturbations with \(p(v)\sim x_*\Rightarrow v=0\). Let \(L:K^n\to V\) be linear. Suppose
\[
  T(Lv,-)=0\quad\Longrightarrow\quad S(p(v)).                \tag{4}
\]
Then \(R(T)\ge n\) and \(\underline R(T)\ge n\). Indeed (4) and low height give a successful competitor, so uniqueness forces \(v=0\). The slice map \(v\mapsto T(Lv,-)\) has rank \(n\). Each simple term contributes at most one, and a nonzero \(n\)-minor remains a certificate over an algebraic closure. In finite dimension the lower bound on the closure follows because all such minors vanish on algorithms shorter than \(n\). The proof uses no assertion of CP multiplicativity.

In the formal proof \(L\) is absorbed into the first input and `CP` is an actual sum of terms by induction. The proof finds a term \(f\) nonzero on the first basis vector \(e_0\). Precomposing with
\[
 v\longmapsto (0,v)-\frac{f(0,v)}{f(e_0)}e_0
\]
kills that term and retains the tail of \(v\). Separation descends, giving induction on \(n\). The proof tolerates zero terms. For a concrete instantiation let \(v=(a,b)\) and let the observed slices be \(a,b\). Choose the first axis if \(a\ne0\), the second if \(a=0\ne b\), and the diagonal otherwise in the binary model. These are all low. Only the diagonal passes. This realizes (4) and gives the exact rational rank two of \((v,w)\mapsto aw_1+bw_2\) by two coordinate products.

**Matrix ball refinement.** Suppose now \(V=M_{a,b}(K)\), and only the perturbations of matrix rank at most \(k\le\min(a,b)\) are known to be low and generically distinct from the base for nonzero input. If (4) holds on that ball, the slice kernel avoids the punctured ball. The subspaces supported on the first \(k\) rows or first \(k\) columns have dimensions \(kb,ka\). Applying the theorem to both yields
\[
              \underline R(T)\ \ge\ k\max(a,b).               \tag{5}
\]
This is a statement about the chosen observation of a filtration. An arbitrary external tensor can be zero without changing any test.

**Sharp field dependence.** Write \(X=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)\) and \(T(X,y)=((a-d)y_1,(b+c)y_2)\). Use height \(\mathrm{rank}(X)\le1\), shortness \(T(X,-)=0\) and equality of candidates. To realize the generic readout by subspaces take the graph of \(X\) at level zero and the whole ambient space thereafter. The kernel consists of matrices with \(d=a,c=-b\), determinant \(a^2+b^2\). Over \(\mathbb Q\) only zero in this kernel is low. The displayed two terms attain (5). Over \(\mathbb Q(\sqrt{-1})\) take \(a=1,b=\sqrt{-1}\). Uniqueness fails, while the two independent forms and the lower minor survive. The finite checks find respectively \(0,8,0\) nonzero invisible low inputs over the fields of sizes \(3,5,7\).

**Redundancy.** Suppose the observation consists of \(r\) scalar linear probes on \(K^n\), and the same isolation argument applies after loss of any \(2e\) probes, with \(2e\le r\). Every remaining matrix is injective, hence \(r\ge n+2e\). Equivalently each nonzero perturbation changes at least \(2e+1\) probe values, sufficient to distinguish two words after \(e\) arbitrary coordinate errors each. Polynomial evaluation of degree \(<n\) at \(n+2e\) distinct rational points attains the bound by the root count. This prices a robust probe scheme. It only prices a decomposition if the asserted survival property applies to its own terms.

### 4.2 Identical regular trace pairings with different multiplication ranks

On the same binary plane with basis \(1,t\) put \(A_\delta=\mathbb F_2[t]/(t^2+t+\delta)\) for \(\delta=0,1\). Take exactly the same height tests as in §3, now with the first basis vector marked. The selected line is \(\langle1\rangle\) in both cases. Both are commutative unital algebras, preserve this filtration under multiplication and satisfy the same polar law. More strongly, the **regular trace functional and the entire trace pairing coincide**. For \(x=a+bt,\ y=c+ft\),
\[
 xy=ac+\delta bf+(af+bc+bf)t,\qquad
 L_x=\begin{pmatrix}a&\delta b\\ b&a+b\end{pmatrix},\qquad
 \operatorname{Tr}(L_x)=b,\quad \operatorname{Tr}(L_{xy})=af+bc+bf.
\]
The pairing is perfect, with the unit line its own annihilator. Even the involution swapping the two roots, \(t\mapsto t+1\), has the same matrix in both algebras.

For \(\delta=0\) evaluation at 0 and 1 splits the algebra. The unit minor and two coordinate products give rank two. For \(\delta=1\) the polynomial has no root in the base field. Every nonzero \(L_x\) is invertible. A length-two algorithm would span this two-dimensional slice space by two rank-one matrices, forcing them to belong to the space, which is impossible. Three terms suffice, using \(ac,bf,(a+b)(c+f)\). Thus the ordinary rank is three. Both become split over an algebraic closure. The verifier enumerates all \(27^2=729\) ordered pairs of nonzero simple binary tensors and verifies the upper formulas. This example isolates the missing information even after transport, unital closure and trace duality have been supplied.

### 4.3 A different arithmetic cost, with an essential budget

Take saturated integral flags with levels \(P_i,Q_j\), normalized widths \(\alpha_i,\beta_j\), primes \(p\) and depths \(a\). Put \(g_{ij}=\dim_\mathbb Q(P_i\cap Q_j)_\mathbb Q\). A common lift is an \(x\bmod p\) from \(P_i\) agreeing with some \(y\in Q_j\) modulo \(p^a\). Write \(L_{ijpa}\) for this space, \(g_{ij}+\delta_{ijpa}\) for its dimension and \(\lambda_{ijpa}=\alpha_i\beta_j w_p\) for the weight, \(0<w_p\le\log_2p\). Count each depth once. Let \(d_p\) be the output flattening rank modulo \(p\).

For each pair, Smith reduction of \([B_P,-B_Q]\) counts one excess direction per nonzero invariant factor divisible by \(p^a\). Saturation makes the two basis maps injective modulo \(p\), so reading the first component loses no reduced kernel direction. Thus \(\prod_p p^{\sum_a\delta_{ijpa}}\) divides \([\operatorname{sat}(P+Q):P+Q]\). Extending a basis of the common lattice on both sides and orthogonally projecting the extra vectors gives
\[
 V_PV_Q\ge V_{P\cap Q}V_{P+Q}\ge [\operatorname{sat}(P+Q):P+Q]
\]
for integral covolumes \(V\). Define \(h(P)=\tfrac12\lceil\log_2\det(B_P^t B_P)\rceil\). Taking the weighted sum gives
\(\Delta=\sum\lambda\delta\le H=\sum_i\alpha_i h(P_i)+\sum_j\beta_jh(Q_j)\).

Charge an **integral simple term** precisely when its reduced image escapes \(L_{ijpa}\). A zero reduced term pays nothing. All uncharged terms together have output dimension at most \(g_{ij}+\delta_{ijpa}\), and each charged term contributes at most one. If each term is charged total weight at most \(b\), summing first over events and then over terms gives
\[
 D=\sum\lambda(d_p-g_{ij})_+ \le\Delta+rb\le H+rb,\qquad
 m^2H^2\le s^2 U\ \Longrightarrow\ m^2(D-rb)_+^2\le s^2U .    \tag{6}
\]
For \(b>0\) this obstructs lengths below \(\lceil(D-\Delta)_+/b\rceil\). For \(b=0\) it can exclude every length. The square is a rescaling of a finite inequality. This combined height and term budget are extra data. They are absent from the challenge's low-height predicate.

For a sharp check in paired coordinates \(e_i,f_i\), \(i=1,2\), set \(a_i=[i\le h]\), \(P=\langle a_ie_i-f_i\rangle\), \(Q=\langle e_i+a_if_i\rangle\), and \(T(x,y)=\sum(e_i+f_i)x_i y_i\). Take powers \(k=1,2\), unit charges at \(2,3,5\), depth one. Orthogonality and the disjoint supports give \(g=0,\ H=kh2^{k-1}\). Only the all-tilted directions meet modulo 2. Hence \(\Delta=h^k,\ D=3\cdot2^k\). The ordinary minor has order \(2^k\). For each diagonal term let \(P'\) be its charged primes and \(M=\prod_{p\in P'}p\). The coefficients
\((M/p)((M/p)^{-1}\bmod p)\) sum to \(1\bmod M\). Correct one by a multiple of \(M\) so their sum is one. Each resulting copy is charged at just one of those primes. This attains (6) with \(\Delta\).

| Power | Ordinary rank | Budget-one lengths at \(h=0,1,2\) |
|---|---:|---|
| 1 | 2 | 6, 5, 4 |
| 2 | 4 | 12, 11, 8 |

Even the constrained optimum fails multiplicativity. For a separate higher-depth check, the lines \((1,0),(1,4)\) have a common nonzero reduction admitting lifts at depths 1 and 2 over 2, and none at depth 3. Intersection modulo 2 alone misses the distinction.

### 4.4 Matrix multiplication and ordinary versus border tests

For any linear map from tensors to matrices such that each simple input has image rank \(\le c\), a minor of order \(s\) forces \(\underline R\ge\lceil s/c\rceil\). Exterior multiplication \(a\wedge-:\Lambda^kD\to\Lambda^{k+1}D\) costs \(\binom{\dim D-1}k\) by starting a basis at \(a\ne0\). In particular the three-slice operation for \(I,A,B\) is
\[
 (u,v,w)\mapsto(v-Au,\ w-Bu,\ Aw-Bv).
\]
The kernel consists of \((u,Au,Bu)\) with \([A,B]u=0\). Thus the matrix has rank \(2n+\mathrm{rank}[A,B]\) and costs at most two per term. These are the exterior equations used in [Landsberg and Ottaviani's matrix multiplication argument](https://arxiv.org/pdf/1112.6007). For left multiplication on \(2\times2\) matrices take \(A=L_{E_{12}}, B=L_{E_{21}}\). Their commutator is left multiplication by \(\mathrm{diag}(1,-1)\), invertible also in characteristic two. The resulting rank 12 proves **six**. The established complex value seven needs a stronger lower test, for instance the apolarity exclusion in the supplied tensor report. The seven-product formula checks the upper endpoint separately.

Ordinary substitution uses a different quantifier. For a nonzero pivot slice \(T_p\), some term has \(a_\nu(p)\ne0\). Replacing every retained slice by \(T_i-a_\nu(i)T_p/a_\nu(p)\) kills that term. To certify a lower bound by this method, bound the residual for **every** possible shear, or constrain the shear first. An actual term need not be available on a border degeneration.

The supplied matrix study takes its lower endpoints from the earlier tensor table. It improves support and addition counts at fixed length. For example its ternary \(3\times3\times5\) comparison at length 36 changes support from 265 to 259. For a nondegenerate \(a\times b\times c\) scheme with all outputs present, adding each form separately costs \(S-2r-ac\) additions when scalar multiplications are counted separately. Shared intermediate forms change that count. The independent seven-product replay changes support from 36 to 44 by a paired invertible shear on the middle index, verifying all coefficients both times. The identity is \((XG)(G^{-1}Y)=XY\). Neither a support reduction nor a fixed-length shear proves a shorter algorithm.


## 5. A tower where the filtration gives an exact tensor rank

Work over \(\mathbb F_q\), let \(z_0=x\), and define
\[
 z_j^q-z_j=(x^q-x)z_{j-1},\quad M=q^i,\quad y=q^{i+1},\quad
 d=1+q+\cdots+q^i,\quad w_j=q^{i-j}(1+q+\cdots+q^j).
\]
At level \(j-1\) the new right side has pole order \(1+\cdots+q^j\), prime to the characteristic. At any place above infinity the valuation equation forces the ramification index to be divisible by \(q\). The degree is at most \(q\), so it is \(q\) and infinity has a single rational lift \(P\). The monic affine equations have derivative \(-1\), giving an étale affine tower. All finite rational inputs split at every step. Thus \(N=y+1=(q-1)d+2\), with \((x^q-x)=\sum_{Q\ne P,\ Q\text{ rational}}Q-yP\).

The affine ring is normal by étaleness over the smooth affine line and is the ring of functions regular off \(P\). Its free basis over \(\mathbb F_q[x]\) consists of \(\prod_{j=1}^i z_j^{a_j}\) with \(0\le a_j<q\). The orders \(\sum_{j>0}a_jw_j\) have distinct residues modulo \(M\), by reading the last digit modulo \(q\), subtracting it and dividing by \(q\) successively. Consequently leading poles do not cancel. Since \(M=w_0\le w_j\le d<2M\),
\[
 V=L(dP)=\langle 1,x,z_1,\ldots,z_i\rangle,\qquad K=\dim V=i+2.
\]
There are \(\lfloor(\sum_{j>0}a_jw_j)/M\rfloor\) gaps in the corresponding residue class. Summing these counts and using the gap theorem gives \(2g=(q-1)\sum_{j=1}^i w_j-(M-1)=iy-d+1\). The basis generates the field.

### The uniform factor and the descent map

For an effective divisor of degree \(d\) with a nonconstant section, its map to the projective line gives \(N\le(q+1)d\). A general divisor with two independent sections reduces to this case by adding the principal divisor of a nonzero section. This is the bound in [Ben-Aroya and Ta-Shma, Lemma 4.2 and Remark 4.3](https://theoryofcomputing.org/articles/v009a005/v009a005.pdf). At each dimension threshold take \(i\) arbitrarily large and then allow \(q\) to grow. Since \((q+1)d/N<(q+1)/(q-1)\), the best factor uniform over prime powers is exactly one. At fixed \(q=16\) the examples give a strict upper obstruction of \(17/15\), without identifying the fixed-field optimum. The ratio \(d/g\) tends to zero at fixed \(q\) as \(i\) grows.

When the other \(y\) rational points are exactly the simple zeros of \(h\) with unique pole \(yP\), the genuine filtered operation is
\[
 D_h:L(bP)\to L((qb-y)P),\qquad f\longmapsto(f^q-f)/h.
\]
It is \(\mathbb F_q\)-linear. At each affine rational place the numerator vanishes. The kernel for \(b\ge0\) consists of constants. Iterating on the successive images loses at most one dimension per step. After \(K-1\) steps a nonzero section still requires nonnegative degree. Thus \(y(1+q+\cdots+q^{K-2})\le q^{K-1}d\). Equality holds on the tower with \(h=x^q-x\), where the chain sends \(z_i\) down to \(x\), then \(1\), then \(0\). At \(q=16,i=2\) the data are \((d,K,g,N)=(273,4,3960,4097)\) and the degrees are \(273,272,256,0\). Shifting the last right side by 1 preserves the pole calculation but destroys the split affine rational fibres. Pole data alone cannot supply the principal-divisor hypothesis at the old points.

### Multiplication before and after evaluation

**Claim.** The bilinear multiplication \(V\times V\to L(2dP)\) has ordinary and geometric border rank exactly \(D=\binom{K+1}{2}\).

**Proof.** The unordered products of the basis elements have pairwise distinct orders. Orders \(0,w_j\) are below \(2M\). The remaining sums \(w_a+w_b\) are distinct because
\[
 (q-1)w_j=q^{i+1}-q^{i-j}
\]
reduces equality to equality of two sums of two powers of \(q\). Base-\(q\) digits recover the pair, including a repeated exponent. For \(q=2\) two identical powers carry to a single bit and two different powers give two bits. Thus these \(D\) products are linearly independent, giving the output flattening lower bound. For basis \(f_j\), use \(u_j v_j\) and \((u_j+u_k)(v_j+v_k)\) for \(j<k\). Subtraction of the two diagonal terms recovers the mixed coefficient, in every characteristic. This gives the matching upper bound. \(\square\)

In fact the homogeneous multiplication \(\operatorname{Sym}^s V\to L(sdP)\) is injective for \(1\le s\le q\). For \(r\) nonconstant factors the order belongs to \([rM,rd]\). These bands are disjoint since \((r-1)d<rM\) for \(r\le q\). With fixed \(r\), the sum of \(r\) powers of \(q\) recovers its multiset by digit expansion. A carry requires \(r=q\) copies at a single position and produces one digit, impossible without a carry for the same \(r=q\). At \(s=q+1\) and \(i\ge1\) the equation \(z_1^q-z_1-x^{q+1}+x^2=0\), homogenized with the basis element 1, is a nontrivial relation. This gives the first degree of failure, independently of any rank convention for higher tensors.

**Evaluation quotient.** At the affine rational points the \(K-1\) coordinates range independently over \(\mathbb F_q\). The evaluated products span the reduced polynomials of total degree at most two. Monomials of individual degree less than \(q\) are independent on the grid by the univariate root bound applied one variable at a time. Thus the dimension is \(D\) for \(q>2\) and \(D-(K-1)\) for \(q=2\), where \(X_j^2=X_j\). In this quotient the output rank is again exact. Select that many independent evaluation rows on the image space. Each row is one scalar product of two input evaluations. A linear inverse on these coordinates reconstructs the full output. This also proves the general rule for a coordinatewise product followed by retention of its whole evaluation image. It need not hold after a further arbitrary projection.

For \(\mathbb F_3(t)\), \(V=\langle1,t\rangle\), the three independent products have orders \(0,1,2\). The three scalar multiplications \(ac,bd,(a+b)(c+d)\) recover the coefficients of \((a+bt)(c+dt)\). All 81 input pairs are checked. The input is a two-dimensional subspace of the rational function field. It is not closed under multiplication.

The Frobenius \(f\mapsto f^q\) on \(\mathbb F_q(t)\) scales pole orders by \(q\) and misses \(t\), since a \(q\)-th power has pole order divisible by \(q\). On a finite constant field the characteristic-\(p\) Frobenius has finite order, and the \(q\)-power is identity. By contrast positive real dilation acts invertibly, \(\mathbb R_{>0}^{\times}\) has no nontrivial finite subgroup, and \(q^\mathbb Z\) is discrete. The assignment \(j\mapsto q^j\) encodes a degree shift, with neither a dense action nor the required jet positions. The descent \(D_h\) even has a kernel. None of these is the conjugation-by-a-lift test of S1.

## 6. Support, jets and the arithmetic gap

### What the radical forgets

For a primitive positive triple \(a+b=c\), write \(R=\mathrm{rad}(abc)\), \(e_p=v_p(c)\), \(\sigma_p=[p\mid abc]\). Then
\[
 m\log c-(m+1)\log R=\sum_p (me_p-(m+1)\sigma_p)\log p .
\]
The radical records whether each valuation reaches depth one. A valuation \(e\) is instead the sum of the indicators of all positive depths through \(e\). The triples \(1+3=4\) and \(1+8=9\) have the same support and different heights. The demand in (6) counts charged rank defects with depths. It is not this signed logarithmic functional.

A lossless arithmetic change of variables is available. For \(x,y>0\) integral let \(X=\max(x^3,y^2), A=\min(x^3,y^2), d=X-A>0,\ g=\gcd(A,X)\). Use \((a,b,c)=(A,d,X)/g,\ m=k+5,\ k\ge0\). Then
\[
 \left(\frac{c^m}{R^{m+1}}\right)^6
 =\frac{X^k g^6}{d^{6(m+1)}}
 \left(\frac{xy(d/g)}{R}\right)^{6(m+1)}
 \left(\frac{X^5}{(xy)^6}\right)^{m+1}.                       \tag{7}
\]
Cancellation uses \(k+5(m+1)=6m\). Conversely \(x=ac\), with either \(y=a^2c\) or \(ac^2\), recovers each primitive triple. The first loss factor in parentheses is divisible by \(\gcd(x,y)\) because \(R\mid\operatorname{lcm}(x,y)(d/g)\). The second is at least one. A bound \(K_0^{6m}\) for the complete right side for all pairs is equivalent to \(c\le K_0R^{1+1/m}\) for all such triples. Dropping both losses gives only a consequence. At \(k=0,K_0=1\) the weakened statement follows from \(g\mid d\), whereas \(9^5>6^6\). This derives a reversible reduction, with no new global abc estimate.

### What the jump list forgets

For jets \(A,B\) let \(d_{ij}=\dim(A^i\cap B^j)\). The four-term difference
\[
 m_{ij}=d_{ij}-d_{i+1,j}-d_{i,j+1}+d_{i+1,j+1}
\]
is the dimension of \(A^i\cap B^j\) modulo the sum of the two next intersections. In particular it is nonnegative. Lifting bases of these quotients, descending from the largest indices, spans the spaces and telescoping counts give a simultaneous basis of the ambient space. The position multiset takes \(m_{ij}\) copies of \(j-i\), forgetting the two depths separately.

For a finite ordered leg list the dilation rule is equivalent, under the other conditions, to successive constant states \(P_0,\ldots,P_m\), with \(P_0=P_m=0\) and \(\operatorname{pos}(P_{i-1},P_i)=\lambda_i\). Indeed on one band take a left-constant interval ending at the smaller point. By density choose an allowed step close enough to 1 that division from the larger point first enters that interval without crossing a leg. Each step preserves the jet. Evaluating at \(ta_i\) for sufficiently small, nonoverlapping windows gives the prescribed position. Conversely set \(T(\mu)=P_{\#\{i:a_i<\mu\}}\). The strict inequality explains both endpoints of the modification window.

Consequently the type list is realizable exactly if its increments can be permuted into nonnegative coordinate walks returning to zero. For necessity match adjacent simultaneous bases by intermediate depths, with arbitrary matching within ties. Sufficiency uses jets spanned by the coordinates whose depths are at least the current jet index. The list \((0,2),(-1,1),(-2,0)\) has total zero. It forces sorted depths \((0,2)\), then \((1,1)\), then a negative coordinate. Even a realizable list need not determine nonconsecutive incidence. The lines \(a,b,c\) generated by \(e_1,e_2,e_1+e_2\) give the same consecutive positions for \(a,b,a\) and \(a,b,c\) with zero exterior jets, but the first and third lines agree only for the first path.

This supplies an explicit obstruction to reading off prescribed legs from S1 or a conserved total degree. Holding the S1 model fixed, one can attach distinct valid jet systems or an impossible requested list. Similarly a bare S1 model can be expanded by arbitrary numerical readings on new formal inputs. For instance assigning 1 both to an input and its transform of determinant factor 2 violates covariance. This shows the missing law even before testing the chain axioms. It is **not** a construction of two full S2 theories or an independence result about a fixed ambient arithmetic geometry.


## 7. The Laver limit and a separate algebraic construction

### Recovering arithmetic

Let \(N=2^m\), and use negated residues \(p=-a\bmod N\), \(q=-b\bmod N\), \(p\star q=-(a*b)\bmod N\) for computation. Negation is a choice of labels, absent from every interpreting formula. The ordinary generator becomes \(F=N-1\), \(0\star q=q\), \(p\star F=p-1\bmod N\). In the coherent limit \(F\) is the all-ones thread. Left distributivity gives the recurrence
\[
 p\star(q-1)=(p\star q)\star(p-1).
\]
For \(p>0\) this computes the row from right to left using smaller row labels. The row with mask \(z=p-1\bmod N\) is denoted \(T_z(q)\).

Walking backwards from \(F\), nonzero outputs strictly decrease until zero, which restarts the cycle at \(z\). Indeed the row of a positive output \(v\) has maximum \(v-1\). Induct on dyadic width and increasing mask. Reducing a new row modulo the preceding half-width size \(H\) gives the old row of mask \(z\bmod H\) by the recurrence. At an output divisible by \(H\), the lower-width row is the identity and gives the correct restart. For a positive such output in the new width this is the already constructed label \(H\), the old identity row. Thus a period is a multiple of its projected period, and at most twice as long because cycle entries are distinct with at most two lifts per residue. The all-ones mask gives the identity row by unit decrements. This proves dyadic periods \(P(z)\), injectivity within a cycle and compatibility. At every missing bit of \(z\) reduce just through that bit. The reduced output is bounded by the reduced mask, so every output is a submask of \(z\). In particular \(P(z)\le2^{\mathrm{popcount}(z)}\). See also [Dougherty and Jech on the finite tables and their inverse system](https://arxiv.org/pdf/math/9209202).

The following describes a first-order interpretation in the one-operation language.

1. **Numbers.** Put \(Z(t): t\star t=t\) and \(C(t): Z(t\star t)\). Only the left identity 0 satisfies \(Z\), by descent. The cuts satisfying \(C\) are \(e_i=2^i\) and the endpoint 0. Indeed \(e_i\star q=q\bmod2^i\) by projection and the output bound. To exclude any element with at least two ones, reduce to its two lowest ones \(p=2^j+2^i\), \(i<j\). Its row at successive negative inputs \(-1,\ldots,-2^i\) gives \(p-1,\ldots,2^j\). For each necessary step the decremented output mask has at most \(i\) ones, so its period divides \(2^i\) and the argument \(p-1\) acts as \(-1\). The row reduces modulo \(2^j\) to period \(2^i\) but is nonzero at \(-2^i\). Its period is \(2^{i+1}\), which does not divide \(p\), so \(p\star p\ne0\). The same finite exclusion applies to a thread.
2. **Order and membership.** On cuts, \(x\le y\) means \(Z(x\star y)\). Numerals satisfy \(C\land\neg Z\). The least numeral is arithmetic zero, distinct from the shelf identity. Every element codes a set. For the next cut \(u\) above a numeral \(x\), \(x\in s\) means \(u\star s\ne x\star s\). The finite endpoint must be included. The all-ones code \(F\) is consequently definable.
3. **Addition.** At output cut \(e_k\) compare projected rows \(e_k\star(p\star-)\). Their masks are \(e_k\star(p\star F)\). Require two masks complementary below \(k\), both projected images equal to **all** submasks of their respective masks, and the two kernel equivalence relations on inputs equal to those of the cuts \(e_i,e_j\). These tests quantify over sets, inputs and cuts in the same structure. For instance fullness says every code supported in the mask below \(k\) agrees below \(k\) with a row output. The kernel test is the biconditional of two equalities on every pair of inputs. Image cardinalities now force \(i+j=k\).
4. **Existence of the two rows.** For \(i,j>0\) start at the high end with one position of each colour. For increasing \(a\ge0\) append a block of \(2^a\) positions of the first colour if bit \(a\) of \(i-1\) is set, then such a block of the other colour if that bit of \(j-1\) is set. Each word, after its first one, has blocks of ones of strictly increasing power-of-two lengths, followed by zero gaps divisible by the preceding block length. [Biane's maximal-word criterion, Corollary 9.3](https://arxiv.org/pdf/1810.00548) therefore gives full rows. Empty and complete masks handle a zero part. This is the substantive finite input for the addition formula. It cannot be replaced by counting bits in the interpreting language.
5. **Multiplication.** Define \(D(x,z)\) by requiring that every set containing arithmetic zero and closed under available additions of \(x\) contains \(z\). Induction and the set of multiples prove this is divisibility. Handle factors zero and one directly. For \(1<x\le y\), take the least \(z>x\) divisible by \(y\) with \(z=w+x\) and \(y-1\mid w\). If \(z=dy\), then \(d\equiv x\bmod(y-1)\). For \(x<y\) the first positive solution is \(x\). For \(x=y\) the first is 1, excluded by strictness, and the next is \(y\). Thus the least \(z\) is \(xy\), with all auxiliaries bounded by \(z\). Swap inputs if needed.

At finite width the numbers are just \(0,\ldots,m-1\), and both graphs are partial, without wraparound. At the full limit each \(S\subseteq\mathbb N\) gives the thread of prefixes \(\sum_{i<m,\ i\in S}2^i\) in negated coordinates, and membership recovers it uniquely. This supplies the **full set sort** of standard second-order arithmetic \(\mathfrak A_2\). It is a semantic interpretation. Decidability does not follow. A dense collection of finite masks omits the all-ones thread. Left distributivity alone also holds for \(x\star y=y\), where the cut argument fails. Width two as a finite table is unrelated to the subscript in \(\mathfrak A_2\).

### A genuine tensor obtained by changing category

Choose a field \(k\) and the free space \(E_m=k^{(A_m)}\), with basis \(b_p\). Extend
\[
 \mu_m(b_p,b_q)=b_{p\star q}
\]
bilinearly. This construction preserves shelf homomorphisms on basis elements. It need not satisfy distributivity as a nonlinear identity on sums of basis elements. In particular a logical interpretation is not a rank reduction.

**Ordinary rank theorem.** Relabel the first input by \(z=p-1\) and let \(R_q b_z=b_{T_z(q)}\) denote the matrices with the second input fixed, using these new column labels. They are triangular by the submask property, \(R_F=I\), and they are linearly independent because the column \(z=N-1\) returns \(b_q\). The diagonal entry at \(z\) is
\[
 [T_z(q)=z]=[q\equiv-1\bmod P(z)] .
\]
There are exactly \(m+1\) distinct diagonal tests. All dyadic periods occur on the cuts including the endpoint. Their indicators are independent over any field, since their supports form a strictly nested chain. Thus the linear map \(v\mapsto\mathrm{diag}(R_v)\) on the second input has kernel \(U\) of dimension \(N-m-1\).

In any length-\(r\) decomposition the second forms span the dual, by independence of the slices. Choose \(\dim U\) forms restricting to a basis of \(U^*\). Solve on \(U\) for a vector \(u\) making these forms vanish at \(b_F+u\). This is possible over every field. The remaining terms represent \(I+R_u\), unit triangular of rank \(N\). Hence
\[
 R(\mu_m)\ge N+\dim U=2N-m-1.                                \tag{8}
\]
For the \(s\)-fold tensor power the same proof gives
\(R(\mu_m^{\otimes s})\ge 2N^s-(m+1)^s\).
The extreme column, identity slice and triangularity tensorize, and the diagonal map is the tensor power of the original map. This is a direct substitution proof, with no general assertion that tensor rank multiplies.

At width two the four \(R_q\) have column labels \((0,0,0,0),(0,1,2,1),(0,0,0,2),(0,1,2,3)\), respectively, where label 0 means **basis vector** \(b_0\). The four matrices \(R_0,R_1-R_0,R_2-R_0,R_3-R_1\) span the slices and have ranks \(1,2,1,1\). Expanding them into rank-one matrices costs five. Their slice coefficients are the second forms, so this gives the matching bilinear upper bound.

**Border theorem.** For \(m\ge2\), put \(N=4H\). Return to the original basis and take left multiplication by \(b_0,b_{3H},b_{2H}\), giving \(I,A,B\). These last two maps send basis label \(q\) to
\[
 A(q)=q\bmod H+2H(\lfloor q/H\rfloor\bmod2),\qquad B(q)=q\bmod 2H .
\]
The notation \(A(q)\) here denotes a label. For the first row the mask is \(3H-1\). Its period divides \(2H\) by the weight bound. From argument \(2H-1\) down to \(H\), the outputs descend from \(3H-1\) to \(2H\) by one. At each decrement above \(2H\) the next row mask has at most \(\log_2 H\) ones, so the argument \(3H-1\) acts as \(-1\). The boundary uses the row of \(2H\), giving \(H-1\), then the low outputs descend to zero. This proves the formula including \(H=1\).

Now \(AB=A\) and \(BA\) truncates modulo \(H\). The commutator image has basis \(b_{r+2H}-b_r\) for \(0\le r<H\). Applying the three-slice matrix of §4.4 gives
\[
 \underline R(\mu_m)\ge\left\lceil(2N+H)/2\right\rceil
 =N+\lceil N/8\rceil .                                       \tag{9}
\]
In particular the width-two border rank is also five. The ordinary pivot argument (8) by itself would not certify this.

The projection of shelves induces a surjection \(\pi:E_{m+1}\to E_m\) with \(\pi\mu_{m+1}=\mu_m(\pi\otimes\pi)\). Choose any linear section to restrict both inputs, then project the output. This is an exact restriction and proves monotonicity of both ranks. Likewise a bilinear map on a space surjecting multiplicatively onto every \(E_m\) cannot have finite CP length. The free space on the full limit is one example. This conclusion uses explicit linear projections, independently of set quantification.

## 8. Comparison of operations

| Input and map | Quantity actually forced | Missing step in a proposed transfer |
|---|---|---|
| Generic flag and kernel quotient \(\mapsto-\langle Y,\mathrm{quot}(\ker f)\rangle\) | Normalized rank seen by truncation, then opposition | No simple-term price or choice of bilinear table |
| Low perturbations \(\mapsto T(v,-)\) | An injective slice map when (4) holds | No control outside the tested directions |
| Integral outputs \(\mapsto\) reductions modulo common lifts | Weighted exceptional rank bounded by height plus charged terms | Integral presentation, depth weights and per-term budget |
| Matrix product \(\mapsto\) exterior flattening or shear | Minor bound on border rank or residual ordinary rank | A multiplication count gives neither support nor addition optimality |
| Sections \(\mapsto(f^q-f)/h\) | One-dimensional kernel and pole recurrence | Principal divisor and rational splitting |
| Products of sections \(\mapsto\) affine evaluations | Exact image rank on the tower | The evaluation kernel can contain nonzero products' linear combinations |
| Valuations \(\mapsto\) support | Radical and the exact factors in (7) | Lost depths and the global size estimate |
| Laver rows \(\mapsto\) cut kernels and complementary full images | Addition, then divisibility and multiplication | All branches are needed for full second-order semantics |
| Finite shelf \(\mapsto\) free bilinear table | Triangular substitution and a commutator minor | The linearization and its cost model must be chosen explicitly |

The separate scaled circuit count in the supplied material concerns the first missing Boolean truth table under a circuit budget. The reported change of starting slice from 256 to 42 uses a shorter encoding and a counting argument, with conditional complexity consequences under \(\mathrm P=\mathrm{NP}\). It supplies no lattice or bilinear operation here. I have not replayed that count.


## 9. Proof and verification record

### What was read

The primary inputs were local snapshots. The following identifiers are leading hexadecimal digits of file digests. They identify the versions independently of directory names.

| Input | SHA-256 prefix | Material used |
|---|---|---|
| Exact tensor lower bounds | `fe49a8760eab` | Parts A and B, the detailed flag appendix §§1–4, and the exterior test |
| `TensorLowerBounds.lean` | `6b4b482849d4` | CP and substitution, dual minors, three-slice cost, local rank and weighted aggregation |
| Integral functoriality, trace orders and effective comparison | `1e1a80677724` | §§3–6, intrinsic transport, the positive-mass basis hypothesis and counterexamples |
| Rank-two integral comparison | `cecec1ea4321` | Sections A2–A6, divided powers, parity and reductions |
| What actually transfers into absolute shtukas? | `98e68d1edb02` | §§3–5, operator distinctions and the gap identity |
| Arithmetic in the full ordinary Laver inverse limit | `8a04e3880b8f` | Finite rows, partition, set semantics, addition and bounded multiplication |
| Function fields and Boolean circuits | `961617185aef` | Part A and the one-point proof appendix |
| Exact matrix products with fewer nonzeros and additions | `ed5e72320367` | Support, circuit and interval conventions |
| `Challenge.lean` | `7192667d9446` | Direct check of the quantifiers, fibres and representation target |

Both designated supplementary cloud reports, one on shtukas and one on self-distributivity, were zero-byte files when read. Their progress logs do not establish mathematical results. The populated studies, the local source definitions and the linked primary texts support the comparisons above. The earlier tensor file labels itself uncompiled. A separate build receipt describes 48 theorems after proof repairs in [a staged revision](https://github.com/Foundation-0/math0/tree/13ee622ef535da486f509c3eb01e13891b99dfdd/studies/tensor-complexity-lower-bounds). I have not transferred that build status to the listed raw file.

### What is formal

The self-contained file [ShtukaTensorBedrock.lean](ShtukaTensorBedrock.lean) imports only `Init`. Its numerical caps and levels are natural numbers, its tests may be arbitrary types, and its locally tested predicates can distinguish presentations. The data type includes strictness and invariance of rank on cuts. The generic readout is equality of the sets at all levels. In particular the formal bridge to the source is an abstraction. The file does not formalize ultrafilter limits, Liouville integration, the existence of a global shtuka, the tower geometry, the infinite arithmetic interpretation or the two general Laver rank proofs.

| Declarations | Verified implication |
|---|---|
| `Window.height_congr`, `rank_rigidity`, `rank_gap` | Transport of existential witnesses, equality of ranks, detection of strict inclusion |
| `hitting`, `finite_core`, `common_regime` | Exact test retention, bounded witness list, agreement under a common unique subsystem |
| `Change.good`, `confluence`, `transport`, `closure`, `duality` | Admissibility and its three generic consequences |
| `opposition` | Integer squeeze after clearing denominators, with normalized identities supplied |
| `Tensor.eliminate`, `pivot`, `slice_lower`, `rank_obstruction` | Field-linear elimination and lower bound for arbitrary finite CP lists |
| `Split.nonvacuous`, `no_common_witness`, `laws` | Existence, separate necessity of height and shortness, dependence on the test, and the transported laws |
| `Evaluation.rational_rank` | An explicit length-two decomposition and exclusion of every shorter decomposition |

The [build record](BUILD.txt) identifies the accepted file by digest. Version 4.37.1 accepted all 42 theorem declarations, with no diagnostics, using flags `-j1 -M 1500 -DwarningAsError=true` under the prescribed guard in the `lean` pool, with 8 GiB minimum host headroom and a 600-second timeout. Single-CPU affinity and one-thread settings were in force, with the GPU hidden. The maximum child RSS was 375,544 KiB and the peak sampled process-tree RSS was 402,092 KiB. The source check found zero proof placeholders, extra axioms, native decision calls or unsafe declarations. The build elaborates the file directly. No separate fresh kernel replay is claimed.

### Independent finite checks

The exact verifier reconstructs its witnesses from elementary formulas, without reading any earlier verifier's results. It uses integers and rational fractions. For small prime fields it performs modular elimination. In the tower it checks degree recurrences and counts, enumerates residue systems up to 4,096 basis monomials and tests homogeneous pole sums through degree \(q\). It checks affine product ranks for \(q=2,3,5\) through level two. It also checks 392 test-retention cases, all eight triangle signs, the two flag power lengths at all three tilt counts, 1,266 gap reconstructions, matrix coefficients, exterior rank, and finite shelf operations through width five. For the shelves it checks all distributivity triples, projections, cuts, membership, complementary row images and kernels, partial arithmetic, the triangular diagonal rank and the commutators. These finite checks illustrate the general proofs. In particular they do not establish full set semantics by enumeration.

The final three verifier modes have identical output and empty standard error. Each rejects 1,939 mutations. Running the harness itself in all three modes also gives identical receipts. The mutation suite flips the low bit at every entry of each tested shelf, changes all ternary matrix coefficients to both other values, drops terms, changes integral coefficients and pole data, and corrupts additional hypotheses including the trace, height cap and mark. The [parity transcript](R4.txt) counts rejections by class. The replay harness independently tests its source guards.

Run the following commands from the package directory for the exact replay and manifest check.

```sh
export OMP_NUM_THREADS=1 CUDA_VISIBLE_DEVICES=""
python3 -I -B run_r4.py
sha256sum -c SHA256SUMS
```

The [manifest](SHA256SUMS) covers the report, proof, toolchain pin, verification scripts and receipts. It excludes itself and the pre-existing live log.

