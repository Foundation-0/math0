# The two-operation \(I_1\) equivalence

**Verdict.** Over ZFC, the existential claim with **Kuratowski closure is true**. For each admissible \(D\), the homomorphisms in the question correspond bijectively to elementary self-embeddings of \((\mathcal P(D),\in)\), including the identities. A nonidentity witness yields \(I_1\) at \(\lambda=|D|\). In general the critical point belongs to an **interpreted** structure. Even the existence of a moved ordinal in \(D\) is false. Replacing Kuratowski closure by closure under **any ambient definable injection** changes the answer. Section 7 gives a relative counterexample with a parameter-free ordinal pairing.

| Link | Verdict for Kuratowski closure | Decisive test |
|---|---|---|
| 1. Identity | VERIFIED | Equal membership columns and coverage of every column |
| 2. Transpose | VERIFIED | Two diagonal zero tests, with converse closure by term recursion |
| 3. Points | VERIFIED | Nonemptiness and rectangular products, then the trace on the range |
| 4. Elementarity | VERIFIED | Two fixed-tag graphs, equality of rows and finite assignment codes |
| 5. Reconstruction | GAP_FOUND_REPAIRABLE | The literal moved-ordinal and rank-containment steps have counterexamples. Pointed graphs interpret \(H_{|D|^+}\) and repair the proof. |
| 6. Converse | VERIFIED | Transfer of equality of two formulas with all parameters at once |

The Link 5 label concerns the proposed intermediate argument. The implication to \(I_1\) is proved below. The external-pairing variant has verdict **COUNTEREXAMPLE** in the relative sense specified in §7. The full-matrix boundary and deletion of the converse generator are separate issues (§§8–10).

## 1. Language, identity, and injectivity

Put \(A=\mathcal P(D)\), \(E(x,y)\iff x\in y\), \(M=E^T\), \(d_a=\{(a,a)\}\), \(I=I_A\), and \(1=A^2\). Write \(0\) for the empty relation. Set-theoretic \(0,1,2\) used as subscripts or set elements are von Neumann ordinals. All complements are in \(A^2\). Composition reads left to right. Nonidentity means \(\exists R\in\mathfrak R(D)\,J(R)\ne R\), comparing with inclusion into the stated codomain.

For \(N=\operatorname{NOR}\) the following are macros for finite terms.
\[
 \bar R=N(R,R),\quad R\cup S=\overline{N(R,S)},\quad
 R\cap S=N(\bar R,\bar S),\quad 0=N(E,\bar E),\quad 1=\bar 0 .
\]
Consequently \(J\) preserves these operations and constants, including \(J(\bar E)=\bar E\). Inclusion is the equation \(R\cap S=R\). For every relation on a nonempty base,
\[
 R\ne0\quad\Longleftrightarrow\quad 1;R;1=1.
\]
One edge supplies the two intermediate points for every output pair. An empty relation yields zero, different from \(1\). Thus \(J\) preserves and reflects zero. Apply this to the Boolean symmetric difference to get injectivity. This argument works on any nonempty base without fixing \(E\).

Transitivity gives \(D\subseteq A\). For **every** \(x\in A\), all members of \(x\) lie in \(D\subseteq A\). Thus
\[
 (M;\bar E)(x,y)\iff \exists z\in A\ (z\in x\land z\notin y)
 \iff x\nsubseteq y.
\]
If \(x=\varnothing\) there is no witness. Neither endpoint has to lie in \(D\). Similarly \((\bar M;E)(x,y)\) says \(y\nsubseteq x\), giving the term
\[
 I=\overline{M;\bar E}\cap\overline{\bar M;E}.
\]
This proves membership in the algebra without assuming anything about \(J(M)\).

Let \(F=J(I)\). Applying \(J\) to the two right-identity equations gives
\[
 E;F=E,\qquad \bar E;F=\bar E.
\]
If \(F(b,c)\), each \(z\in A\) with \(z\in b\) belongs to \(c\) by the first equation, and each \(z\in A\) with \(z\notin b\) lies outside \(c\) by the second. Thus \(b=c\). Also \(1;F=(E\cup\bar E);F=1\), so for every \(c\) there exists \(b\) with \(F(b,c)\). Necessarily \(b=c\). The complement equation covers the empty column. Hence \(J(I)=I\). The left-identity equations are unnecessary. If \(D=\varnothing\), \(A=\{\varnothing\}\) still has a point, both proofs work, and the algebra admits only the identity.

## 2. Converse

First build a term for \(R^T\) by interchanging \(E,M\), retaining the point generators, distributing transpose through NOR, and reversing the order at each product. This is a syntactic instruction with no additional primitive. For arbitrary \(R,S\subseteq A^2\),
\[
 \begin{aligned}
 (R;\bar S)\cap I=0 &\iff
 \forall x,y\in A\ (R(x,y)\Rightarrow S(y,x)),\\
 (\bar R;S)\cap I=0 &\iff
 \forall x,y\in A\ (S(y,x)\Rightarrow R(x,y)).
 \end{aligned}
\]
Indeed a failure has precisely the witness \(y\) at diagonal entry \((x,x)\). The conjunction is equivalent to \(S=R^T\). Transfer both equations with \(S=R^T\) and apply the characterization in the full codomain. This proves \(J(R^T)=J(R)^T\), including \(J(M)=M\).

## 3. Singleton diagonals and the point map

For all \(P\subseteq A^2\) the three tests
\[
 P\subseteq I,\qquad 1;P;1=1,\qquad P;1;P\subseteq I
\]
are equivalent to \(P=d_a\) for a unique \(a\in A\). The first writes \(P=\Delta_B\), the second says \(B\ne\varnothing\), and the third says \(B\times B\subseteq I\). Thus any two elements of \(B\) coincide. Conversely each point passes. All tests transfer, defining \(j\) by \(J(d_a)=d_{j(a)}\). Disjointness of distinct point diagonals proves injectivity.

For all \(a,b\in A\) and every domain relation \(R\),
\[
 R(a,b)\iff d_a;R;d_b\ne0
 \iff d_{j(a)};J(R);d_{j(b)}\ne0
 \iff J(R)(j(a),j(b)). \tag{1}
\]
Membership and nonmembership both transfer. If \(j\) is the identity then every generator is fixed, whence every finite term is fixed. Conversely a moved point moves its generator. The image of each term is the same term with point parameters replaced, so in fact it lies in the generated algebra.

Equation (1) gives \(J(R)\cap (j[A]\times j[A])=(j\times j)[R]\). For a nontrivial witness the range is proper. A surjective membership embedding of the transitive set \(A\) has \(j(x)=j[x]\) for every \(x\), hence is the identity by Foundation. In particular \(J(1)=1\) strictly exceeds the direct image in the nontrivial case. Infinite unions cannot be assumed preserved.

## 4. Exact projections and a formula compiler

### 4.1. Tags

By Foundation a nonempty transitive \(D\) contains \(\varnothing\). Kuratowski closure and transitivity put \(\{x\}\) and \(\{x,y\}\) in \(D\) for \(x,y\in D\), by taking elements of \(\langle x,y\rangle\). In particular \(\langle0,0\rangle=\{\{0\}\}\), and \(1=\{0\}\in D\). Iterated singletons show that \(D\) is infinite. Yet \(D\in A\setminus D\), and for \(X\in A\setminus D\), \(\{X\}\notin D\) by transitivity, so \(\langle X,Y\rangle\notin A\).

Use the equality-of-rows term
\[
 [R=S]_{\rm row}=\overline{R;\overline{S^T}}\cap\overline{\bar R;S^T}.
\]
At \((x,y)\) it says \(\forall z\in A\, (R(x,z)\leftrightarrow S(y,z))\). Define
\[
 \begin{aligned}
 L&= I\cap(E;1), & C_a&=1;d_a,\\
 B_t&=[I\cup C_t=M]_{\rm row}, &
 K_t&=L;[B_t\cup C_{\{t\}}=M]_{\rm row},\\
 P_t&=[M;K_t^T=M]_{\rm row} &&(t=0,1).
 \end{aligned}
\]
The row of \(C_a\) is constantly \(\{a\}\). The diagonal \(L\) selects exactly \(D\), since \(u\) has an \(E\)-successor iff \(u\in D\), with witness \(\{u\}\) when \(u\in D\). Unpacking the three equalities gives
\[
 \begin{aligned}
 B_t(u,v)&\iff v=\{u,t\},\\
 K_t(u,w)&\iff u\in D\ \land\ w=\{\{t\},\{t,u\}\},\\
 P_t(Z,X)&\iff X=\{u\in D:\langle t,u\rangle\in Z\}.
 \end{aligned} \tag{2}
\]
For the second line the guard ensures that \(\{u,t\}\in A\) exists as the unique output of \(B_t\). Removing the guard can give a spurious output \(\{\{t\}\}\) on an empty \(B_t\)-row. For the third, \((M;K_t^T)(Z,u)\) means some \(w\in Z\) satisfies \(K_t(u,w)\). The decoded row is a subset of \(D\), hence always an element of \(A\), and extensionality gives its uniqueness.

These are three-variable formulas after expansion. For distinct variable names \(x,y\) among three, compile a product as \(\exists z\,(\varphi_R(x,z)\land\varphi_S(z,y))\) with the remaining name \(z\). A child may rebind the unused name locally. Compile NOR by negated disjunction, and \(d_a(x,y)\) by \(x=a\land y=a\) with a constant, or a named diagonal predicate. No fourth simultaneous variable is hidden in (2). Even the indicated tags are parameter-free definable. \(d_0=I\cap\overline{1;E}\), and the point of \(\{a\}\), when it exists, is \(I\cap[C_a=M]_{\rm row}\). This fixes the needed points under \(J\) before using elementarity.

Write \(p=P_0,q=P_1\). For arbitrary \(X,Y\in A\) let
\[
 Z=\{\langle0,u\rangle:u\in X\}\ \cup\ \{\langle1,v\rangle:v\in Y\}.
\]
This is a subset of \(D\). Kuratowski injectivity follows by recovering the first entry as the unique element in the intersection of the pair's members and the second from their union after deleting the first, defaulting to the first if nothing remains. Hence \(p(Z)=X,\ q(Z)=Y\). Joint surjectivity, with no uniqueness of \(Z\) required, is \(p^T;q=1\). To define this particular code by three free variables use \(p(Z,X)\land q(Z,Y)\) and the unary condition that every member of \(Z\) is in the range of \(K_0\cup K_1\). The latter is the row test \(\overline{M;\overline{(K_0^T\cup K_1^T);1}}\). Only the projection terms are needed.

### 4.2. Quantifiers

Rename bound variables apart and use \(m\ge1\) slots including any unused ones. For \(m=1\) use \(f_1=I\). From the \(m\)-list form the \((m+1)\)-list \(p;f_1,\ldots,p;f_m,q\). By induction these are total functions on the base, jointly onto \(A^m\) at length \(m\). They are fixed here. More generally if projections move, their images have the same properties by
\(r;1=1,\ r^T;r\subseteq I,\ p^T;q=1\), for \(r=p,q\).

Let \(T_\varphi\) be a diagonal on assignment codes. A constant \(a\) has value function \(C_a\). For a binary atom with value functions \(f,g\) use \(I\cap(f;R;g^T)\), with \(R=E\) or \(I\), or any available relation parameter. Use intersection for conjunction and \(I\cap\overline{T_\varphi}\) for negation. For a quantified slot \(i\) put
\[
 S_i=\bigcap_{h\ne i} (f_h;f_h^T),\qquad
 T_{\exists v_i\,\varphi}=I\cap(S_i;T_\varphi;1),
\]
where the empty intersection is \(1\). The first term equates every other decoded coordinate. A witness code therefore gives a witness value. Conversely every replacement value admits a code keeping all other slots unchanged by joint surjectivity. This proves the semantics by induction, including nested quantifiers.

Instantiate all free variables by constants. The sentence diagonal is \(I\) if true and \(0\) if false. Its image is the translated sentence diagonal for the images of the parameters. These truth values are distinct and fixed. Thus \(j:(A,\in)\to(A,\in)\) is fully elementary. The same argument transfers formulas in **any finite list of extra available binary predicates**, replacing each by its \(J\)-image. For a formula with two free variables one can recover the defined relation as \(f_1^T;T_\varphi;f_2\), using two designated slots. Together with §6 this identifies the generated algebra with the binary relations first-order definable with finitely many parameters.

## 5. Reconstruction without a rank hypothesis

### 5.1. The correct domain for the critical point

In \(A\), \(D\) is the set of all elements with an \(E\)-successor. This is also the greatest element for inclusion. Thus \(j(D)=D\). If \(j\) fixed each \(u\in D\), then for each \(X\in A\) and \(u\in D\),
\(u\in X\iff j(u)\in j(X)\iff u\in j(X)\). This would force \(j=\mathrm{id}\). So some \(u\in D\) moves. No conclusion about its order type follows from minimality under membership.

Put \(\delta=|D|\) and
\[
 H=H_{\delta^+}=\{x:|\operatorname{tc}(\{x\})|\le\delta\}.
\]
Here \(\operatorname{tc}\) includes the starting elements. Every \(X\in A\) belongs to \(H\), since \(\{X\}\cup D\) is transitive. We construct \(k:H\to H\) elementary with \(k|A=j\). The step from a powerset to \(H\) is essential. Compare [Matthews, Theorem 2.2](https://arxiv.org/pdf/2009.01127#page=4) and [Goldberg, §2.4](https://arxiv.org/pdf/2006.01084#page=8).

All variables below range over \(A\), with \(u\in D\) as the node restriction. The formula for \(b=\{s,t\}\) is \(\forall v\,(v\in b\leftrightarrow(v=s\lor v=t))\). Use it three times for a Kuratowski pair, with existential intermediate sets. Transitivity makes the tests exact and closure supplies the sets. Any binary relation on \(D\) is therefore represented by a single \(G\in A\), writing \(vG u\) for \(\langle v,u\rangle\in G\). We may require every member of \(G\) to be such a pair.

A code is a triple \((B,G,r)\) with \(B\subseteq D,\ r\in B,\ G\subseteq B^2\), using the preceding convention. Require
\[
 \begin{aligned}
 &\forall X\subseteq B\ (X\ne\varnothing\ \Rightarrow\
    \exists u\in X\ \forall v\in X\ \neg(vG u)),\\
 &\forall u,w\in B\ ((\forall v\in B\ (vG u\leftrightarrow vG w))\Rightarrow u=w).
 \end{aligned}
\]
Each \(X\subseteq B\) is in \(A\), so these are actual well-foundedness and extensionality. Define \(B_r\) by putting \(x\in B_r\) iff \(x\in B\) and for every \(X\subseteq B\) containing \(r\) and closed under \(G\)-predecessors, \(x\in X\). This is precisely the finite predecessor closure, which itself is eligible as \(X\).

Externally define \(c(u)=\{c(v):vG u\}\) by well-founded recursion. Induction on the rank of a common value shows \(c\) is injective. Equal values give matching predecessor values of lower rank, hence the same predecessors and the same node. The image is transitive. The code denotes \(c(r)\in H\), and \(c[B_r]=\operatorname{tc}(\{c(r)\})\). Conversely take an injection of \(\operatorname{tc}(\{x\})\) into \(D\) for any \(x\in H\), transport membership and mark the image of \(x\).

For codes \(a,b\), define \(a\simeq b\) by existence of a graph \(F\subseteq B^a_{r_a}\times B^b_{r_b}\) giving a bijection sending root to root and satisfying \(vG_a u\leftrightarrow F(v)G_b F(u)\) for all nodes in the first closure. Bijection means exactly one output per input and exactly one input per output. Its graph is coded in \(A\). Equality of the collapsed values gives this isomorphism by matching equal values, and an isomorphism gives equality by recursion. Define
\[
 a\ \epsilon^*\ b\iff
 \exists v\in B^b\ (vG_b r_b\land a\simeq (B^b,G_b,v)).
\]
This is exactly membership, since the collapsed members are precisely the predecessor values. Using arbitrary induced subgraphs in place of predecessor closures would be unsound.

Replace equality and membership by these tests, commute with Booleans and replace each existential quantifier by three existential quantifiers restricted to codes. Induction gives equivalence with truth in \(H\), with the reverse existential step supplied by representation of every \(x\in H\). Elementarity of \(j\) sends codes to codes and preserves equivalence. Hence
\[
 k(c_a(r_a))=c_{j(a)}(j(r_a))
\]
is well defined and elementary, where \(j(a)\) means componentwise action on the triple. For \(u\in D\) use \(B=D\), \(G\) coding actual membership on \(D\), \(r=u\). Both \(D\) and this exact graph are fixed by definability, and their collapse is the identity. Thus \(k(u)=j(u)\).

For arbitrary \(X\subseteq D\) one may attach a new root, but must avoid duplicate nodes when \(X\in D\). A uniform alternative is to characterize a code \(a\) by
\[
 \forall b\text{ a code}\quad
 (b\ \epsilon^*\ a\ \leftrightarrow\
 \exists u\in X\ (b\simeq(D,G,u))).
\]
This first-order formula holds exactly when \(a\) denotes \(X\). Transferring it proves \(k(X)=j(X)\) for **all** \(X\in A\), in particular nontriviality. No graph of the external \(j\) was used as a predicate. Its restriction to \(D\) does have a graph code in \(A\), since \(j[D]\subseteq D\). That does not make \(j\) internally definable without parameters.

### 5.2. Existence of a critical point and size estimates

The ordinals of \(H\) are exactly those below \(\delta^+\). The cardinal, order and cofinality tests there are correct on these ordinals, since any map between two such ordinals belongs to \(H\). In particular \(\delta\) is the largest cardinal there and \(k(\delta)=\delta\). If all \(\xi<\delta\) were fixed, all subsets of \(\delta\) and relations on \(\delta\) would be fixed by testing each entry. Every \(x\in H\) has a pointed membership presentation on a subset of \(\delta\) by the preceding construction. Its collapse function is also in \(H\), since its graph uses at most \(\delta\) labels and the transitive closure of \(\{x\}\). The unique root value would then be fixed. Therefore a least moved ordinal \(\kappa<\delta\) exists, and \(k(\kappa)>\kappa\) by strict increase.

The finite ordinals and \(\omega\) are fixed. A cofinal \(f:\mu\to\kappa\) with \(\mu<\kappa\) would give \(k(f):\mu\to k(\kappa)\) cofinal with \(k(f)(i)=k(f(i))=f(i)<\kappa\) for every \(i<\mu\), impossible. This also rules out a smaller equipotent ordinal. Thus \(\kappa\) is an uncountable regular cardinal.

In \(V\) define \(U=\{X\subseteq\kappa:\kappa\in k(X)\}\). All these \(X\) are in \(H\). Relative complementation and intersection transfer, and \(k(\{\xi\})=\{\xi\}\) for \(\xi<\kappa\). Hence \(U\) is a nonprincipal ultrafilter. For every \(\mu<\kappa\) and sequence \((X_i)_{i<\mu}\) of its members the sequence is in \(H\). Its image has exactly the entries \(k(X_i)\) for \(i<\mu\), all containing \(\kappa\), so the intersection belongs to \(U\). This proves measurability. For clarity, an injection \(\kappa\to\mathcal P(\gamma)\) with \(\gamma<\kappa\) would give \(\gamma\) binary membership tests. Choose the \(U\)-large side of each test and intersect. On this \(U\)-large set all outputs coincide, contradicting injectivity and nonprincipality. Thus \(\kappa\) is strong limit.

One must transfer a **universal** size assertion. With \(a\) an infinite cardinal in \(H\), use
\[
 \forall\gamma<a\ \exists\mu<a\ \exists R\subseteq\mu\times\gamma\
 \forall X\subseteq\gamma\ \exists i<\mu\ \forall t<\gamma\
 (t\in X\leftrightarrow (i,t)\in R). \tag{3}
\]
All such relations and test subsets belong to \(H\), irrespective of the size of the family of subsets. In ZFC the assertion is equivalent to \(\forall\gamma<a\ (2^{|\gamma|}<a)\) by enumerating subsets and coding their slices. If \(a\in D\) is an actual ordinal the same test works directly in \(A\) with coded pairs. This does not require \(\mathcal P(\gamma)\in A\). Applying (3) as a whole at \(\kappa\) tests even \(\gamma=\kappa\) at \(k(\kappa)\).

Set \(\kappa_n=k^n(\kappa)\), \(\lambda=\sup_{n<\omega}\kappa_n\). Each \(\kappa_n<\delta\) is uncountable regular strong limit by transfer and correctness. In fact \(U\in H\) now follows from \(2^\kappa<\kappa_1\le\delta\), and all potential witnesses to incompleteness of a measure on any \(\kappa_n\) are in \(H\). Thus measurability transfers too. It was unnecessary to assume it. The strictly increasing sequence belongs to \(H\), its image is the shifted sequence, and therefore
\[
 k(\lambda)=\lambda,\quad \lambda\le\delta,\quad
 \operatorname{cf}\lambda=\omega,\quad
 \forall\gamma<\lambda\ (2^{|\gamma|}<\lambda).
\]
The supremum is a cardinal since it is a supremum of cardinals. If \(\kappa\in D\), the iterates are in \(D\) and \(\lambda\subseteq D\) by transitivity. There need not be such an actual \(\kappa\) in \(D\).

**Important repair.** Singular strong limit alone would not imply \(|V_\lambda|=\lambda\). For example \(\beth_\omega\) is strong limit and already \(|V_{\omega+\omega}|=\beth_\omega\). Here for every \(n\) induction gives \(|V_\xi|<\kappa_n\) at all \(\xi<\kappa_n\), by strong limit at successors and regularity at limits. Hence \(|V_{\kappa_n}|=\kappa_n\) by the union bound and the ordinals it contains. Their countable union is \(V_\lambda\), of size \(\lambda\). Each \(x\in V_\lambda\) lies in a transitive \(V_{\kappa_n}\) so its hereditary size is \(<\lambda\).

### 5.3. The top powerset, and the exact height

The whole hierarchy sequence through \(V_\lambda\) belongs to \(H\) by the size estimate. All subsets of any stage up to \(V_\lambda\) belong individually to \(H\). The recursion through \(\lambda\) is thus correct and unique in \(H\), whence \(k(V_\lambda)=V_\lambda\). Interpret the next level by the formula \(x\subseteq V_\lambda\). Its extension in \(H\) is **exactly** \(V_{\lambda+1}\), whether or not this collection is an element of \(H\). Relativize every quantifier in any formula to that predicate. Induction and elementarity of \(k\) with the fixed parameter \(V_\lambda\) prove
\[
 j_0=k|V_{\lambda+1}:V_{\lambda+1}\prec V_{\lambda+1}.
\]
It moves \(\kappa\). The two presentations of a transported graph need not be identical. The interpreted set \(V_\lambda\) is fixed by uniqueness of the hierarchy, and the code equivalence in §5.1 removes all dependence on its enumeration.

Here is the additional argument for \(\delta=\lambda\). Suppose \(\tau=\lambda^+\le\delta\). Then \(H\) computes and fixes \(\tau\), and contains every subset, club and function on \(\tau\), as well as any sequence of at most \(\tau\) such subsets. Stationarity at \(\tau\) is absolute. We use Woodin's stationary-set proof of the Kunen obstruction, as in [Dimonte, Theorem 3.13](https://arxiv.org/pdf/1707.02613#page=5).

For completeness, \(\tau\) is regular and \(S=\{\beta<\tau:\operatorname{cf}\beta=\omega\}\) meets every club by taking a strictly increasing countable sequence in the club. For \(\lambda\le\beta<\tau\) choose bijections \(b_\beta:\lambda\to\beta\). For each \(\xi<\tau\), the stationary tail of \(S\) above \(\max(\lambda,\xi)\) is covered by the \(\lambda\) sets where \(b_\beta(i)=\xi\), \(i<\lambda\). One is stationary. Indeed fewer than \(\tau\) clubs have club intersection, by iterating the supremum of their next-point functions countably often above any given bound and using regularity and closure. By regularity some fixed \(i\) works for \(\tau\) different \(\xi\), giving disjoint stationary sets. Take \(\kappa\) of them and assign the unused part of \(S\) to the first. The resulting partition \((S_i)_{i<\kappa}\) is in \(H\).

Its image \((T_i)_{i<k(\kappa)}\) partitions \(S\) into stationary sets. The limit closure points \(\beta<\tau\) with \(k[\beta]\subseteq\beta\) form a club, by the same supremum construction and closure under limits. Choose such \(\beta\in T_\kappa\). A cofinal \(\omega\)-sequence in \(\beta\) belongs to \(H\), so \(k(\beta)=\sup k[\beta]=\beta\), using \(k(\xi)\ge\xi\). But \(\beta\in S_i\) for some \(i<\kappa\) gives \(\beta\in T_{k(i)}=T_i\), a contradiction.

Thus no increase of \(2^\gamma\) to \(\lambda\) or higher for any \(\gamma<\lambda\) is consistent with retaining this witness at that height. In a forcing extension one must recheck the full powerset, including all new test subsets. A ground-model map on old subsets alone cannot answer this requirement. This argument makes no general preservation claim about forcing.

## 6. Converse, rank normalization, and thin witnesses

### 6.1. Substitution is well defined

For any elementary \(j:(A,\in)\to(A,\in)\), give each finite term a formula with parameters. The base formulas are \(x\in y,\ y\in x,\ x=a\land y=a\). NOR gives negated disjunction and composition gives
\(\exists z\,(\varphi_s(x,z,\bar a)\land\varphi_t(z,y,\bar a))\), renaming bound variables to avoid capture. A direct induction proves exact semantics. For terms \(s,t\) take the union of their finite parameter lists in a common list, preserving repetitions by substitution. Equality of their evaluated relations is equivalent to
\[
 (A,\in)\models\forall x\,\forall y\
   (\varphi_s(x,y,\bar a)\leftrightarrow\varphi_t(x,y,\bar a)).
\]
Elementarity transfers this to \(j(\bar a)\). Thus \(J(t(\bar a))=t(j(\bar a))\) is independent of presentation. Applying this definition to compound terms proves the two homomorphism laws. It fixes \(E\), and moving \(a\) moves \(d_a\). The relations themselves need not be elements of \(A\).

For \(I_1\) in its usual limit-height form take \(D=V_\lambda\), closed under Kuratowski pairing since the rank increase is at most two. Then \(A=V_{\lambda+1}\), so this construction gives exactly the required witness.

### 6.2. Why the unrestricted rank notation causes no exception

Here and in §§7–9 the following facts justify normalization, including when \(I_1\) is written without requiring a limit ordinal. Suppose \(e:V_\theta\prec V_\theta\) is nontrivial. Finite levels and \(V_\omega\) are rigid by finite induction. Write \(\theta=\eta+n\) with \(\eta\) a nonzero limit and \(n<\omega\). If \(n>0\), \(\eta\) is the largest limit ordinal present. The segment \(V_\eta\) is definable as the union of its bounded stages, using recursion witnesses through \(\alpha<\eta\) of rank \(<\eta\). Thus \(e\) restricts to an elementary map on \(V_\eta\). Fixing this segment pointwise would fix each successive powerset pointwise by membership reflection and transitivity. Hence the restriction is nontrivial.

If all ordinals below \(\eta\) were fixed then each bounded stage would be fixed setwise by its hierarchy definition. Induction would fix it pointwise, since at a successor all members of each subset lie in the preceding fixed stage. Hence a critical ordinal \(\rho<\eta\) exists. The cofinality and ultrafilter arguments of §5.2 work below the limit \(\eta\), since subsets and sequences on any bounded ordinal have rank bounded below \(\eta\). Inaccessibility transfers to all \(\rho_n=e^n(\rho)\). Their supremum \(\nu\le\eta\) has the size properties proved there. If \(\nu<\theta\), the sequence graph has rank at most \(\nu\), so \(\nu\) is fixed by shifting. In particular \(V_\nu\) is fixed when present.

If \(\theta\ge\nu+2\), every external binary predicate on \(V_{\nu+1}\) can be represented by a subset of \(V_{\nu+1}\), using the unique clean code in §4.1 over \(V_\nu\). Such subsets are in \(V_\theta\). All \(x\subseteq V_\nu\) are present. Hence relativization to that domain, with the decoded predicate, transfers the expanded formulas used in §8.1, contradicting the coloring argument there. That argument requires only the size estimates and fixed \(\nu\), so there is no circularity. Thus \(\theta=\nu\) or \(\nu+1\). In particular a successor witness has exactly the required form. This is the ZFC Kunen boundary, also stated in [Dimonte, Corollary 4.1](https://arxiv.org/pdf/1707.02613#page=7).

### 6.3. Counterexamples to literal intermediate claims

Assume \(I_1\) with \(e\) at height \(\lambda\), critical point \(\rho\). Every \(D\subseteq V_\lambda\) fixed as an element by \(e\) gives an elementary restriction to \(\mathcal P(D)\) by relativizing to \(x\subseteq D\). It suffices that this domain contains a moved object.

* **Only three ordinals.** Recursively put \(r_\alpha=\{1\}\cup\{r_\xi:\xi<\alpha\}\) for \(\alpha<\lambda\). All omit \(0\), are nonempty and are distinct by Foundation. Their ranks are at most \(2+\alpha\). Close \(\{0,1\}\cup\{r_\alpha:\alpha<\lambda\}\) under singletons and unordered doubletons in \(\omega\) steps. The result \(D\) is transitive and Kuratowski-closed. It is definable in \(V_{\lambda+1}\) from the largest ordinal \(\lambda\), using bounded recursion witnesses for each \(r_\alpha\) and the least closed subset of \(V_\lambda\). All those subsets are available. Thus \(e(D)=D\) and \(r_\rho\) moves. The only ordinals in \(D\) are \(0,1,2\), since no newly constructed set has three elements. In particular \(V_\lambda\nsubseteq D\) and all ordinals in \(D\) are fixed. Even the ordinals in \(\mathcal P(D)\) are finite.
* **All smaller ordinals, missing powersets.** Instead close the set of all ordinals \(<\lambda\) under the same two operations. This fixed transitive \(D\) contains \(\rho\) and every iterate. Every nonordinal in it has at most two members, so \(\{0,2,3\}\subseteq\rho\) is missing. Neither \(\mathcal P(\rho)\subseteq D\) nor \(V_{\rho+1}\subseteq D\) follows. To include \(\lambda\) itself as a member, perform this construction from \(\lambda+1\) in \(H_{\lambda^+}\) with the lifted map of §5.1. The resulting set has hereditary size \(\lambda\), is fixed and all its subsets lie individually in that structure. The same relativization works.
* **Strict enlargement.** The lift also fixes \(D=V_\lambda\cup\{V_\lambda\}\) after closing under singletons and doubletons. This is a transitive proper enlargement of \(V_\lambda\) of size \(\lambda\) and supplies a witness by the same argument.

These examples distinguish the forced size and the recovered rank from any assertion that \(D\) itself must be a rank. For \(D=L_\lambda\) whenever it satisfies the closure hypotheses, the forward theorem also applies, independently of constructibility inside the rank.

## 7. Which definable pairings work?

**Internal sufficient condition.** The proof uses two different resources.

1. There are two disjoint injections \(D\to D\) whose graphs on \(A\), with domain exactly \(D\), are finite terms. For these use the \(K_t\) slots of (2). This suffices for §4, even when the parameters defining the tags move. Totality, functionality and joint surjectivity of the resulting projections transfer.
2. After §4, some injection \(D^2\to D\) has an actual first-order definition in \((A,\in)\), possibly with parameters. This suffices for §5. Replace each edge test by membership of the unique coded pair in the graph set. If parameters move, the target formula defines another injection by elementarity. Both interpretations present the very same external \(H\). In the proof for \(k|A\), the target membership graph is the graph encoded by the target pairing. It need not equal the source code.

In particular **any internally three-variable definable pairing** with constant parameters works. Freeze the first argument to each of two distinct elements of \(D\). For clarity, a three-variable formula with two free names can be converted to a term without invoking a representation theorem. Compile atomic tests on any two slots in the required orientation. Unary predicates are rows or columns, padded by \(1\), with repeated-variable tests taken by intersecting with \(I\) before padding. In eliminating one name \(z\), after recursively eliminating inner quantified subformulas, put the Boolean combination of tests of at most two names into disjunctive normal form. Each conjunction groups as \(U(x,y)\land V(x,z)\land W(z,y)\) by padding unary and constant tests and treating missing groups as \(1\). Its existential projection is \(U\cap(V;W)\). Sentences are padded on both axes. This also covers constructions with fixed-coordinate graphs given directly by terms and a more complex internal definition of the general pair. A declaration of internal first-order definability of unrestricted variable width, by itself, is not the three-variable compilation argument. No collapse of an arbitrary such formula is being assumed here.

**Ambient definability alone fails.** In ZFC, assuming an \(I_1\) witness, we construct a transitive set model of ZFC satisfying the ambient-pairing variant and failing \(I_1\). In particular the claimed generalization cannot follow from ZFC if ZFC with \(I_1\) is consistent.

Take the least \(I_1\) height \(\Lambda\), a witness \(e\), and the first four critical sequence members
\(\rho<\sigma<\mu<\theta<\Lambda\). By §6.2 these are inaccessible. Use \(D=\mu\) as an ordinal. It is closed under the parameter-free ambient Gödel pairing of ordinals given by the position of \((a,b)\) in lexicographic order of \((\max(a,b),a,b)\). Every initial segment ending at a pair below \(\mu\) has cardinality \(<\mu\), hence order type \(<\mu\). If a global pairing of arbitrary sets is desired, use Kuratowski pairs for the other inputs. No Kuratowski pair is an ordinal, since it is nonempty and omits \(0\).

Both \([\rho,\mu)\) and \([\sigma,\mu)\) have order type \(\mu\), since they are subsets of that initial ordinal of size \(\mu\). Let \(h\) be their order isomorphism. For \(X\subseteq\mu\) define
\[
 b(X)=e(X\cap\rho)\ \cup\ h[X\setminus\rho].
\]
Here \(e(X\cap\rho)\subseteq\sigma\). In particular \(b(\rho)=\sigma\).

We verify full elementarity. In monadic second-order logic (MSO) on \((\mu,<)\), a set variable is exactly a point of \(\mathcal P(\mu)\). Translate equality by agreement at all positions and membership by
\[
 X\in Y\quad\longmapsto\quad
 \exists i\,\big(Y(i)\land\forall t\,(X(t)\leftrightarrow t<i)\big).
\]
The formula says exactly that \(X\) is the ordinal \(i\) and belongs to \(Y\). Quantifiers over the powerset become monadic quantifiers, with full semantics.

For each finite tuple of colors \(X_i\subseteq\mu\), the two colored initial blocks of lengths \(\rho\) and \(\sigma\) agree on every MSO sentence. Indeed translate each into a set formula quantifying points and all subsets of the bounded block. These subsets are all present in \(V_{\Lambda+1}\), and \(e\) sends the block and its colors to the stated target. The tails with their colors are isomorphic via \(h\).

Here is a proof of the ordered-sum step. In a finite relational signature with finitely many marked points and sets there are finitely many MSO types of each finite quantifier rank. At rank zero use the finite atomic diagram. At rank \(r+1\) record that diagram and the sets of rank-\(r\) types attainable by adding one point or one set. Each type has a defining formula by finite conjunction of the corresponding existence and nonexistence statements, and the record decides all formulas of that rank by induction. Thus matching blocks can answer any point or subset choice in either direction with a matching lower-rank expansion. For a point move answer in its block. For a set move answer in both blocks separately and take the union. Keep the same allocation of marked points to blocks. At the end all atomic facts agree, including order between blocks. This proves by induction agreement at every finite rank for the sums. Thus \(b\) is elementary on \(\mathcal P(\mu)\), and §6.1 supplies its nonidentity \(J\).

All required objects, including the bounded map \(e|\mathcal P(\rho)\), \(b\), the finite-term algebra and \(J\), have rank \(<\theta\). The full relevant powersets and the set-structure satisfaction tests are absolute there. Inaccessibility gives \(V_\theta\models\mathrm{ZFC}\), and an \(I_1\) witness there would be a true smaller witness by the same absoluteness. Thus \(V_\theta\) is the promised countermodel. There is no appeal to the consistency of a measurable cardinal alone. In this example \(b(\sigma)=\sigma+\sigma\), since the first tail interval of length \(\sigma\) is shifted to start at \(\sigma\). The second iterate is not even a cardinal.

There is also a direct obstruction to the tuple step on this example. Suppose some two definable total projections on \(\mathcal P(\mu)\) were jointly onto, even with finitely many parameters. Translate the two tests for membership of position \(i\) in the decoded outputs to MSO. Choose \(r\) bounding their ranks. At the cut \(n<\omega\), all output bits at positions \(i<n\) are determined by the code's \(n\) prefix bits, the fixed parameter prefixes, and one of \(T\) possible rank-\(r\) tail types with code and parameters as colors. This follows by the same sum argument, marking \(i\) on the left. \(T\) is independent of \(n\). Onto would require \(4^n\le 2^nT\) for every \(n\), impossible. In particular the external pairing cannot simply be invoked as a definable operation of the relation algebra. This failure of projections occurs here even though the specific map \(b\) is fully elementary.

## 8. The matrix boundary

### 8.1. All relations on the upper base are inconsistent

Suppose \(J\) acts on all of \(\mathcal P(A^2)\), still with Kuratowski closure and fixing \(E\). It cannot be nonidentity while fixing every point, by (1) for **each** relation. Therefore its restriction to the finite terms is nontrivial. Apply §§4–5. We need transfer with one additional arbitrary external predicate, not an assertion that a new full elementary embedding of \(V_{\lambda+2}\) has been constructed.

For the \(\lambda\) of §5, \(2^\lambda=\lambda^{\aleph_0}\). Map \(X\subseteq\lambda\) to its countably many bounded cuts at the \(\kappa_n\), each with \(<\lambda\) possibilities. In the other direction code functions by their graphs in \(\omega\times\lambda\). There is a function \(F:{}^\omega\lambda\to\lambda\) such that
\[
 \forall B\subseteq\lambda\ (|B|=\lambda\Rightarrow F[{}^\omega B]=\lambda).
 \tag{4}
\]
Well order all demands \((B,\alpha)\), \(|B|=\lambda,\ \alpha<\lambda\), in length at most the initial ordinal \(2^\lambda\). At each stage assign a fresh sequence in \({}^\omega B\) the value \(\alpha\), since there are \(2^\lambda\) candidates and fewer used. Fill the remaining inputs arbitrarily. This is the needed special case of the \(\omega\)-Jónsson obstruction. See [Solovay, Reinhardt and Kanamori, §1](https://math.bu.edu/people/aki/d.pdf#page=10).

All individual sequences, subsets and bijections appearing in (4) are in \(H\). Encode each triple of §5.1 by one point of \(A\) using nested clean codes of §4.1. Let \(R\subseteq A^2\) hold on valid packed representatives exactly when their denotations \(s,\alpha\) satisfy \(F(s)=\alpha\). The facts that \(R\) respects replacement of representatives, defines a total single-valued graph on the stated sorts and satisfies (4) are first-order over \(A\) with predicate \(R\) and a code for \(\lambda\). Explicitly replace an \(F\)-atom by existence of packed representatives of its two arguments related by \(R\). Require invariance under \(\simeq\) in both arguments. Use the code translation for other atoms and quantifiers. By §4.2 these assertions transfer to \(J(R)\), giving \(F'\) on the same sorts since \(k(\lambda)=\lambda\), with \(F'(k(s))=k(F(s))\). The latter follows by transferring each true graph atom with its parameters.

Set \(B=k[\lambda]\). It has size \(\lambda\), and misses \(\kappa\) by the critical point property. Every \(s\in{}^\omega B\) is \(k(t)\) for its pointwise preimage \(t\in{}^\omega\lambda\), since the domain \(\omega\) is pointwise fixed. Thus \(F'[{}^\omega B]\subseteq B\), contradicting (4).

For the rank argument in §6.2, use exactly this coloring with \(\nu\) in place of \(\lambda\). Sequences and bijections on \(\nu\) have graphs that are subsets of \(V_\nu\), and all operations in (4) can be expressed over \(V_{\nu+1}\) using those graphs. The encoded predicate in \(V_{\nu+2}\) gives the same contradiction. Woodin's \(I_0\) concerns \(L(V_{\lambda+1})\), and Reinhardt concerns a universe embedding in a choiceless setting. Neither is the full-matrix assertion.

### 8.2. The lower two rows require a fixed relation

We audit the hierarchy with the same membership-fixing requirement at **each** level and \(\lambda\) a limit in the lower rows. If one literally requires only a nonidentity operation-preserving map on a full matrix algebra, any nonidentity permutation acts by conjugation, preserving even well-foundedness. That version has verdict **COUNTEREXAMPLE**.

| Base | Domain and extra requirement, always fixing membership | Strength |
|---|---|---|
| \(V_\lambda\) | All binary relations | \(I_3\) |
| \(V_\lambda\) | All binary relations, well-founded inputs have well-founded images | \(I_2\) |
| \(\mathcal P(D)\) | The finite terms in the question | \(I_1\) |
| \(\mathcal P(D)\) | All binary relations | Impossible in ZFC |

Write \(B=V_\lambda\) in the first two rows. Sections 1–3 apply to the full algebra since \(B\) is transitive, \(I\) is available, and every point and converse is present. A nonidentity \(J\) moves a point by (1). Take projections of any bijection \(B\to B^2\). Their images are again total functions jointly onto. Section 4.2 now gives a nontrivial elementary \(e:B\prec B\) and transfer with all additional binary predicates. By §6.2 its critical sequence is cofinal.

For every external \(R\subseteq B^2\) use the actual set of Kuratowski pairs. Transfer the assertion with predicate \(R\) that \(r=R\cap V_\alpha\) consists of precisely its pairs in \(V_\alpha\). The parameter \(r\) is in \(B\) for \(\alpha<\lambda\). Therefore
\[
 J(R)\cap V_{e(\alpha)}=e(R\cap V_\alpha),\qquad
 J(R)=e^+(R):=\bigcup_{\alpha<\lambda} e(R\cap V_\alpha).
\]
Cofinality follows also from \(e(\alpha)\ge\alpha\). Equivalently take cuts \(V_\alpha^2\) throughout, using the finite rank overhead. The same definition on unary classes restricts to \(e\) on elements of \(B\).

Conversely \(e^+\) for an \(I_3\) witness preserves Booleans and fixes \(E\) by bounded square cuts. For composition fix \(\alpha<\lambda\) and write \((R;S)\cap V_\alpha^2\) as the union of the increasing \(\omega\)-sequence of sets obtained by requiring a middle witness in \(V_{\kappa_n}\). The **sequence of these bounded answer sets** has rank \(<\lambda\), since all entries are subsets of the same bounded square. The sequence of witness bounds need not belong to \(B\). Applying \(e\) to the union commutes with this sequence since \(e(\omega)=\omega\) pointwise. For each \(n\) the bounded answer set is computed from the bounded rectangles of \(R,S\), so its image is exactly the answer set for \(e^+(R),e^+(S)\) with endpoints in \(V_{e(\alpha)}\) and middle in \(V_{e(\kappa_n)}\). These bounds are cofinal. This proves equality in both directions. Points go to the corresponding moved points. This verifies the \(I_3\) row.

### 8.3. Well-foundedness gives exactly \(I_2\)

Use the conventional \(I_2\) formulation \(i:V\to N\) elementary with \(N\) transitive, \(V_\lambda\subseteq N\), and \(\lambda\) the supremum of its critical sequence. The class notation can be read via the set of ultrafilters constructed below. The set formulation is a nontrivial \(e:V_\lambda\prec V_\lambda\) with \(e^+\) preserving well-founded relations. This is the Martin characterization, see [Dimonte, Lemma 6.13, Corollary 6.14 and Theorem 6.19](https://arxiv.org/pdf/1707.02613#page=24). Here are details to make the use of that boundary explicit.

From \(i\), the countable shift gives \(i(\lambda)=\lambda\). The target has the true \(V_\lambda\). Relativization gives \(e=i|V_\lambda\), and for \(X\subseteq V_\lambda\) bounded cuts give \(i(X)=e^+(X)\). The target's ordinal ranking of the image of a well-founded relation is an actual ranking, hence well-foundedness persists.

Conversely suppose the full matrix action preserves well-foundedness. For each finite \(m\), encode \(B^m\) by the usual nested Kuratowski tuples in \(B\), and transform a predicate \(X\subseteq B^m\) by \(e^+\) on its codes. Denote the resulting predicate by \(X^*\). For \(m=0\) preserve the truth value. This transformation commutes with all first-order definitions over \(B\) from finitely many predicates and parameters. Indeed code each predicate as a unary class, represented by its diagonal matrix. By the bounded cut formula the transformed diagonal represents exactly its transformed class. Apply §4.2 to the universal biconditional defining the given predicate. In particular this works for Boolean combinations, coordinate substitutions including repeated coordinates, and existential projections.

For a finite tuple \(a\in B^m\), \(U_a=\{X\subseteq B^m:a\in X^*\}\) is an ultrafilter, coherent under all coordinate substitutions. Use representatives \([a,f]\) for set functions \(f:B^m\to V\). For a list \([a_l,f_l]\) concatenate the labels to \(a\) and declare a formula \(\varphi\) true precisely if
\[
 a\in\{(x_l)_l: V\models\varphi(f_l(x_l):l)\}^*.
 \tag{5}
\]
This is a schema for each fixed formula. Take equality and membership from (5). Boolean preservation and substitution give an equivalence and a well-defined quotient membership. The existential step of the truth lemma holds because a witness with extra labels projects to a true existential statement, while in the other direction Collection and Choice select one witness for each successful input tuple and an arbitrary default elsewhere. This function at the concatenated label supplies a witness by coordinate coherence. Thus induction proves (5), and constants embed \(V\) elementarily.

The quotient is set-like. Below \([a,f]\), replace a representative \([b,g]\) by one on labels \((a,b)\) having value \(g(y)\) if \(g(y)\in f(x)\), and \(\varnothing\) otherwise. This equivalent representative ranges over the set \(\bigcup\operatorname{ran} f\cup\{\varnothing\}\). There are only set many such functions and finite labels. One may take least-rank representatives as sets of ties to implement the quotient.

If \([a_n,f_n]\) descended in membership, make a relation on coded nodes \((n,x)\) for \(x\in B^{|a_n|}\), with
\[
 (n+1,y)\ R\ (n,x)\iff f_{n+1}(y)\in f_n(x).
\]
The relation is well founded by Foundation applied to the values. For each fixed \(n\), the definition of its section from \(R\) by tuple coding transfers, since \(n\) and the finite arities are fixed. Equation (5) therefore gives a descending sequence \((n,a_n)\) in \(J(R)\), impossible. Set-likeness and extensionality now give the transitive collapse \(N\) and the elementary \(i\) induced by constants.

To identify the bottom segment, write \(u_a=[(a),\mathrm{id}_B]\). The elements of the constant copy of \(B\) are exactly these \(u_a\). Indeed for \([b,g]\) in that copy, transform the graph \(G(x,y)\iff g(x)=y\in B\). Its domain transforms to a set containing \(b\), so some \(a\in B\) satisfies \(G^*(b,a)\), giving equality with \(u_a\). Conversely every \(u_a\) belongs. Between the \(u_a\) the membership relation is the original \(E\). Thus they collapse to \(a\), the constant \(B\) collapses to \(B\), and constants for \(d\in B\) collapse to \(e(d)\) by the singleton test. Consequently \(i|B=e\), \(V_\lambda\subseteq N\), and \(i(\lambda)=\lambda\) by the height of \(i(B)\). The construction uses only the set system \((U_a)\) and the usual formula-by-formula class interpretation. This completes the \(I_2\) row.

## 9. Deleting the converse generator

There are two distinct questions. For infinite \(D\), **neither \(I\) nor \(M\) is a term** from \(E\) and the point family alone. Each term mentions a finite set of points. Two distinct unnamed points of \(A\setminus D\) exist by Cantor. Their generator rows are identical, and equality of those rows persists under NOR and product by inspection of the left factor. Both \(I\) and \(M\) separate them. On finite bases, naming every point makes every matrix a finite union of \(d_a;1;d_b\), so finite closure without a parameter bound would give a misleading answer.

In fact the **existential axiom with the converse omitted has strength \(I_2\)** for Kuratowski closure. We give both reductions below. The point of the extra argument is that failure of term definability alone would not settle this second question.

### 9.1. Upper bound from \(I_2\)

Let \(B=V_\lambda\), \(A=\mathcal P(B)\), \(i:V\to N\) as in §8.3, \(e=i|B\) and \(b(X)=i(X)=e^+(X)\) for \(X\subseteq B\). We use transfer in both directions for a block of existential second-order quantifiers followed by any first-order formula on \(B\), with arbitrary finite predicate and individual parameters and their images. Call this \(\Sigma^1_1\) transfer. Negation gives \(\Pi^1_1\) transfer.

Here is justification of the absoluteness needed beyond ordinary elementarity of \(i\). Inside \(N\) there is an increasing cofinal \(\omega\)-sequence of infinite limit stages \(\alpha_n<\lambda\) by elementarity. For the transformed assertion fix its first-order prenex form. A witness amounts by Choice to relations and finitely many Skolem functions on finite powers of \(B\) making a quantifier-free matrix true for all universal tuples. This includes nullary functions for initial existentials. Make a tree, in \(N\), of finite coherent records at stages \(B_n=V_{\alpha_n}\).
* At stage \(n\) record the full restrictions of guessed relations to \(B_n\) and the graphs of the functions restricted in **all** coordinates to \(B_n\), with functionality. Records agree under restriction.
* For each function and each input tuple in \(B_n\), also record an integer deadline \(d\ge n\) for the output to occur by stage \(d\). Retain earlier obligations. At every stage enforce every due obligation.
* For each universal tuple in \(B_n\) whose required function values are present, test the matrix there against the guessed and fixed predicates. Skolemized existential values are functions of the preceding universal variables, so no unrecorded choices are needed for that test.

Every finite record has rank \(<\lambda\) by the bounded stages and finite arities. Hence all possible records are in \(N\), and the finite tests are absolute. An external solution gives a branch by choosing deadlines large enough. An infinite branch gives total functions by the deadlines and satisfies every instance eventually. If \(N\) had no branch, its ordinal ranking of this tree would preclude an external branch. Thus existence is absolute, proving the stated transfer. This argument also accounts for functions unbounded on a bounded set of inputs.

We define the reduced \(J\) by substitution of \(b\) on names. To see well-definedness, take the finite list of all constants in the terms being compared. The property of a right endpoint \(Y\subseteq B\) being in \(B\) is \(\exists d\in B\,\forall u\in B\ (Y(u)\leftrightarrow u\in d)\), first order with unary parameter \(Y\). Thus \(b\) respects this distinction. Split left endpoints into a variable \(d\in B\), one separate case for each named \(f\notin B\) in a finite set \(F\), and a single anonymous case \(*\) outside \(B\cup F\). The latter is nonempty and all those rows agree.

Inductively a term \(t\) is represented in each left case \(l\) by a first-order formula \(\theta_t(l,Y)\) over \(B\) with unary predicates, including auxiliary unary predicates whose correct images under \(b\) will be proved. For \(E\) use \(Y(d)\) in the bottom case and false elsewhere. For \(d_a\) require that the left point is \(a\) and \(Y\) agrees everywhere with the predicate \(a\). NOR is immediate. For \(r;s\) use
\[
 \begin{aligned}
 &\exists d\in B\big(\theta_r(l,\{u:u\in d\})\land\theta_s(d,Y)\big)\\
 {}\lor{}&\bigvee_{f\in F}\big(\theta_r(l,f)\land\theta_s(f,Y)\big)\\
 {}\lor{}&\big(C(l)\land\theta_s(*,Y)\big),
 \end{aligned}
\]
where the first argument in braces means syntactic predicate substitution. Here \(C(l)\iff\exists Z\subseteq B\,\phi(l,Z)\), with \(\phi\) first order saying \(Z\) is anonymous and \(\theta_r(l,Z)\). In each fixed case this truth value transfers. For the bottom case regard \(C\) as a unary class. The following two statements transfer by the preceding block result.
\[
 \neg\exists Z\ \exists d\notin C\ \phi(d,Z),
 \qquad
 \exists W\subseteq B\ \forall d\in C\ \phi(d,W_d),\qquad
 W_d(u)\iff\langle d,u\rangle\in W .
\]
Here \(d\) ranges over \(B\). The second statement holds by choosing all successful witnesses and coding them together. These statements force the recomputed auxiliary predicate to equal \(b(C)\), even on points outside \(e[B]\). This finishes the induction. Equality of the terms is now a universal monadic statement for every left case and every \(Y\), hence transfers. Substitution gives the required nonidentity map preserving the two operations and fixing \(E\).

