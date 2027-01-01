# The Guarded Contractive Quotient & Finite-Defect Obstruction Calculus


## The question and the result


A controller sees a class of states and has to choose **one** word. The word must reach the target, respect a nonnegative account and a gain cap, and permit recovery of the starting vector with at most \(k\) rational linear measurements. What is the lowest fee?


For each representative, the total dimension erased by a feasible word is at most \(k\). It equals the minimum number of linear measurements needed to recover that representative's input. For example, the identity on \(\mathbb Q^2\) needs zero measurements even when \(k=1\). The erased components are mutually orthogonal in the initial energy form.

Their total energy is bounded by the exact Schur loss with optimal constant one.


The minimum fee has a finite dual certificate. On a fiber of size \(p\) and a vector space of dimension \(d\), propagate **priced independent columns** on the synchronized control graph in dimension \(\binom{d}{k}^{p}\) per reachable tuple, for \(0\le k\le d\). A nonzero column obtained by a word reaching the goal certifies the upper bound.

Inclusions of filtered spans certify the lower bound, even against words of unbounded length. Independently optimizing for representatives can give the wrong price.


This is a proposed synthesis with a proof here. The component tools include quadratic storage, linear duality, exterior powers and reachable subspaces. No claim of bibliographic priority is made. The four applications require explicit native proofs. Their common finite decision interface is given in Part III.


## Part I. The object and the master theorem


Write \(\mathcal Q=(V,\Pi,T,\Phi,\mathcal D)\). Here \(V\) is a finite disjoint union of copies of one finite-dimensional rational space \(U\), indexed by controls \(X\) with start \(s\) and goal \(t\). A state is \((x,u)\). The observer \(\Pi:X\to O\) reads controls. A finite alphabet gives partial functions \(x\xrightarrow a y\) with linear transport \(F_e:U\to U\), together denoted \(T\).

The data \(\Phi\) are the edge increments \(\delta_e\), nonnegative rational fees \(c_e\), guard bits and journal encoders. The certificate \(\mathcal D\) contains the potentials, forms and decoders below. The origin, the pairing with the dual and the reference squared norm \(B\) are fixed. All tests are on finite arrays. The letter \(L\) denotes word length, independently of any stack dimension.

Paired spaces can be written in dual bases.


### Four local laws


1. **A1. Balance.** There is \(d_x\ge0\) with \(d_y=d_x+\delta_e\) on every live edge. Several accounts use this test componentwise. The increment is supplied independently of the potential. 2. **A2. Coercivity.** For rational \(\gamma>0\), take symmetric \(B\succ0,\ B\preceq P_x\preceq\gamma B\) and require

   \[
     H_e=P_x-F_e^*P_yF_e\succeq0.
   \]

Use \(P_x[u]=u^*P_xu\), \(D_x[v]=v^*P_x^{-1}v\). Equivalently, use the block form with diagonal \(P_x,P_y^{-1}\) and off-diagonal \(F_e^*,F_e\). Completing the square in either variable gives both Schur tests. The evaluation interface uses \(2\langle u,v\rangle\le P_x[u]+D_x[v]\) with equality available for every \(v\) at \(u=P_x^{-1}v\). This works over the rationals without matrix square roots.

Zero residual pivots require zero residual rows, by the two-coordinate restrictions. Positive pivots may be eliminated exactly. 3. **A3. Observation and the guard.** For each action form the tuple

   \[
   b_a(x)=(d_x,[x=t],\mathrm{enabled},\Pi y,c_e,\mathrm{guard}).
   \]

Use a common blank for the last three entries when disabled and include an idle read of the first two entries even for an empty alphabet. Put \(\varepsilon_{\rm fib}=\max_{a,C}(|\{b_a(x):x\in C\}|-1)\) over nonempty observation fibers and these reads. Require zero. In addition, on guarded edges the code \((y,F_eu,a,\mathrm{save}_e(u))\) must decode to \((x,u)\).

For linear records, a left inverse on the input fiber and disjoint predecessor tags suffice. A veto that never publishes may just keep the prior state. The two conditions are separate. A deterministic quotient can discard a predecessor.

4. **A4. Price dual and saturation.** A rational potential \(h\) obeys \(h_y-h_x\le c_e\) everywhere, and one legal word \(s\to t\) uses only equality edges. Write \(n^*=h_t-h_s\). This is the incidence LP dual with a primal unit path. A4 does not quantify over feasible budgets or assume a global minimum. An unreachable target can instead be certified by a forward-closed separating set.

   It has no finite saturation witness.


Data are coordinate-free up to relabeling, conjugacy of transports and congruence of the forms. There is no preferred inner product hidden in the use of a transpose. One may take \(B=I\) in all the finite price profiles below. The four laws are irredundant for the combined conclusions in Part II.


### Theorem 1. All lengths, observed paths and exact threshold


For every legal word, including each prefix and the empty word, let \(A_i=F_i\cdots F_1,\ A_0=I,\ u_i=A_i u\). Under A1 to A3,

\[
\begin{aligned}
 d_{x_j}-\sum_{i=1}^j\delta_i&=d_{x_0},\qquad \sum_{i=1}^j\delta_i\ge-d_{x_0},\\
 P_{x_j}[u_j]+\sum_{i=1}^j H_i[u_{i-1}]&=P_{x_0}[u],\\
 B[u_j]+\sum_{i=1}^j H_i[u_{i-1}]&\le\gamma B[u],\\
 D_{x_0}[A_j^*v]&\le D_{x_j}[v].
\end{aligned}
\]

Thus the compensated account and energy with booked loss are exact rational invariants. On a closed control cycle the net increment is zero. For a guarded edge one can restore the pre-edge state. An armed suffix with its journal rewinds exactly to its starting boundary, regardless of the number of writes to the same address.


The observation determines the legal language, total fees, guard schedule, account and terminal status at every prefix. In particular the projected path problem has no spurious concatenations. With A4 the budget \(b\) permits a word from \(s\) to \(t\) iff \(b\ge n^*\). Every cheapest word uses only tight edges. The same optimal word succeeds from every control in \(\Pi^{-1}\Pi s\).


**Proof.** Add the account equations and the identities \(H_i[u_{i-1}]=P_{x_{i-1}}[u_{i-1}]-P_{x_i}[u_i]\). Apply the two coercive bounds only at the endpoints. To see the reverse inequality directly, use Young contact at \(F_e^*v\). Then

\[
 P_x[u]+D_x[F_e^*v]=2\langle F_eu,v\rangle
 \le P_y[F_eu]+D_y[v]\le P_x[u]+D_y[v].
\]

Cancel and iterate backwards. Equality of observations propagates by the decorated one-letter test, including enablement, so any representative lifts every projected step. The terminal fiber is a singleton. Conversely a split tuple witnesses failed fidelity at length zero or one. Reverse-order decoding cancels one letter at a time. Finally

\[
 \sum c_i-(h_{x_L}-h_{x_0})=\sum_i (c_i+h_{x_{i-1}}-h_{x_i})\ge0.
\]

Equality forces every summand to vanish and the witness realizes it. There is no need for \(h\) to descend. Only the fees and success test must descend.


**Sharpness of the ceiling.** The ratio is for squared energy. The gap to \(\gamma B[u]\) splits into the initial slack \((\gamma B-P_{x_0})[u]\), the local losses and the final slack \((P_{x_L}-B)[u_L]\). Thus a certificate is sharp on a specified word precisely when these positive semidefinite forms have a common nonzero null vector after pullback. Call a one-edge such certificate exposed.

All the profiles have exposed \(\gamma=1\) at entry. For every rational \(\gamma\ge1\), take \(B=\operatorname{diag}(1,\gamma),\ P=\gamma I,\ F=E_{21}\) with identity waits, one control \(s=t\), zero accounts and fees and full observation. Log the lost second scalar. On \(e_1\), after any number of waits followed by \(F\), the ratio is exactly \(\gamma\).

In standard Euclidean coordinates \(F=2E_{12},\ P=\operatorname{diag}(1,4)\) gives the non-normal contact \(4\) despite \(F^2=0\). This proves sharpness at each length as a uniform law. A loose input witness need not be individually optimal.

The squared norm of the rational shear \(I+E_{12}\) is \((3+\sqrt5)/2\) by its characteristic polynomial, so an unrestricted rational optimum for every operator would be false.


### Theorem 2. Joint recovery and minimum price


For this refinement take armed words, nonnegative prices and known controls. The cost of the discrete predecessor tags is accounted separately. Count rational **linear** measurements of the transported vector, permitting the fine encoder to use its control history. The controller choosing the word has only the observation. The decoder has the saved tags and the current fine state.

A scalar of arbitrary set-theoretic information capacity would give a different question. If only some edges are armed, apply this theorem to that subgraph, with its own feasibility test.


**Sharp journal and energy.** Fix a word and one representative. Set \(K_i=\ker A_i\). These subspaces increase. Put \(W_i=K_i\cap K_{i-1}^{\perp_{P_{x_0}}}\). The spaces are rational by linear elimination. Record the \(P_{x_0}\)-orthogonal projection of the input onto \(W_i\) in a rational basis of that space.

This factors through \(A_{i-1}u\) because it kills \(K_{i-1}\), hence is available online. From \(A_ju\) recover the projection onto \(K_j^\perp\) by inverting the restriction onto its image. Adjoining the recorded components restores \(u\) exactly and therefore every prefix. The minimum total number of measurements at prefix \(j\) is

\[
 k_j=\dim K_j=\sum_{i\le j}\dim W_i.
\]

Indeed the stacked journal must be injective on \(K_j\). The remaining rank is an A1 account on the lifted image spaces, with debit \(-\dim W_i\). Once a history is fixed, a local inverse need only be correct on its reachable image.


There is also a simultaneous energy guarantee, with no dimension factor. If \(u=z+w\) with \(z\in K_j^\perp,\ w\in K_j\), then

\[
 \sum_{i\le j}\|\operatorname{proj}_{W_i}u\|_{P_{x_0}}^2
 = P_{x_0}[w]\le P_{x_0}[u]-P_{x_j}[A_j u].
\]

Apply Theorem 1 to \(z\). Equality on nonzero kernel vectors forces constant one. In fact a dimension-minimal linear record is unique up to an isometry if it is isometric on the lost space and its squared norm is bounded by this loss. In the inequality for \(z+\lambda w\), the two quadratic coefficients in \(\lambda\) cancel.

The linear coefficient must vanish for all rational \(\lambda\), forcing the record of \(z\) orthogonal to the image of the entire kernel. Minimality makes that image the whole record space. This proves the assertion also in the zero-loss case.


**A rational flag with non-coordinate losses.** Apply the same matrix twice, with rows \((3/5,4/5,0), (0,0,1), (0,0,0)\). The two unit lost directions in input coordinates are \((-4/5,3/5,0)\) and \((-12/25,-16/25,3/5)\). The second is the first row of the journal composed with the first transport. The surviving row is \((9/25,12/25,4/5)\). These three rows are orthonormal.

At both prefixes the stacked transport and records have Gram matrix \(I\), so transposing that stack is an explicit left inverse.


**A finite dual for an unbounded word search.** Let \(d=\dim U,\ 0\le k\le d,\ r=d-k\). Order the \(p\) controls of the starting fiber and evolve their tuple by a common observed action. Keep repetitions. Let \(Y\) be the finite set of reachable tuples, \(o\) the initial tuple and \(g=(t,\ldots,t)\). If necessary adjoin the unreachable goal tuple.

By A3 all entries have the same enabled actions, fees and guard bits. Use a common fee **once**. Assign each tuple the space \(E=(\bigwedge^r U)^{\otimes p}\), dimension \(m=\binom{d}{r}^{p}\), and each edge the rational matrix

\[
 M_{y,a}=\bigotimes_{\ell=1}^p \bigwedge^r F_{y_\ell,a}.
\]

For \(r=0\) the induced maps are one on the ground field. Products of these matrices are nonzero precisely when every representative's product has rank at least \(r\). Indeed the exterior entries are minors, the induced maps respect products by multilinearity and a tensor product of nonzero maps is nonzero by testing pure tensors.


For a common word \(w\) of length \(L\), write \(A_L(x,w)\) for its transport from \(x\). Since the encoder knows the fine history, the least uniform measurement budget is
\[
 k_{\min}(w)=\max_{x\in\Pi^{-1}(\Pi s)}\dim\ker A_L(x,w).
\]
Each representative forces its own lower bound and its journal attains it. Thus \(k_{\min}(w)\le k\) exactly when the tensor product for \(w\) is nonzero, by rank-nullity.


The induced forms are still contractive. To see this, tensor the one-letter inequalities, expanding a difference by changing one positive factor at a time, then restrict to alternating tensors. Tensor positivity follows from rational diagonalization by congruence. The same proof applies to the dual forms.


At each tuple store independent columns \(v_i\) with nonnegative prices \(b_i\). Write \(L_y(b)=\operatorname{span}\{v_i:b_i\le b\}\). A lower certificate requires

\[
 L_o(0)=E,\qquad M_{y,a}v_i\in L_{y'}(b_i+c_a).
\]

If the first goal column costs \(N\), these inclusions exclude every successful word costing less than \(N\). An empty goal list excludes all words. This follows by induction on the word, propagating the entire input space. To attain \(N\), exhibit a goal column as the nonzero image of a source basis vector along a word of that price. These are finite rank and multiset witnesses.

At rank zero they reduce to first arrival prices and the incidence dual in A4 on reachable controls.


**Existence and termination.** Queue a basis at \(o\) at price zero. Pop a least-price candidate. Discard it if it lies in the span already stored at its tuple. Otherwise store it with its parent and queue its images along all allowed actions, increasing the price by their fee. Prices never decrease, so even a discarded candidate has an expansion at no greater price.

There are at most \(m|Y|\) insertions and finitely many children per insertion, including in the presence of free cycles. At exhaustion all inclusions hold and every stored vector has its primal word by construction. Any success has a cheapest witness of length at most \(m|Y|-1\) by following strictly earlier insertions.

The length bound is attained already for rank one on one-dimensional spaces along a directed chain. The construction supplies every price threshold by varying \(k\). It avoids enumerating a potentially infinite family of propagated subspaces.


**A strict example.** Two hidden controls with the same observation go to a distinct goal. Both have account one and debit one. Use \(P=B=I_2\), a saved predecessor bit and the discarded coordinates. The four action pairs at the hidden controls are

\[
 (I,0),\quad(0,I),\quad(E_{11},E_{22}),\quad(I,I)
\]

at prices \(0,0,1,2\) respectively. Zero potential and either free action certify A4. For required ranks \(0,1,2\) the common prices are \(0,1,2\). For rank one the first two tensor maps vanish and the third has the surviving column \(e_1\otimes e_2\). For rank two the first three have zero determinant product. Each control considered separately achieves rank two for free.

The rank obstruction therefore detects a loss missed by the separate optimizations. Free identity waits leave all prices unchanged.


## Part II. Four independent failures


Use the smallest common distinct-terminal model. Controls are \(0,1\), start zero and goal one, two enabled actions \(0,1\) always set the control to one. All steps are guarded. Take \(d=h=x,\ \delta=c=1-x,\ \Pi x=x,\ P=D=B=[1],\ \gamma=1,\ F=1\). Save the old bit. The decoder uses this bit and the transported scalar. The word \([1]\) saturates. Here and below a named drop changes only the indicated data.


| Drop | Change | Failed global conclusion | Other laws |
| --- | --- | --- | --- |
| A1 | \(\delta=1\) everywhere | The loop at one has sum one. | Unit transport, faithful record and tight prices remain. |
| A2 | \(F=F^*=2\), decoder divides by two | Input one has output energy four above cap one. Repetition is unbounded. | Account and prices unchanged, exact inverse on every edge. |
| A3 | Both observation and saved bit are constant zero | The two origins have the same code. Decoding the loop gives zero instead of one. Even the initial height is ambiguous. | A1 and A2 unchanged. Prices hold on the actual graph. |
| A4 | Action zero is free | Budget zero reaches the goal despite advertised difference one. Action one still saturates locally. | A1 and A2 unchanged. Identity observation and old bit still work. |


Two controls are necessary for distinct endpoints and a collision of different controls. One nonzero scalar dimension suffices and is necessary for positive gain failure. A single letter suffices for the first three failures if the duplicate letter is suppressed.

With nonnegative costs and a deterministic update, a single letter cannot give a cheaper alternative to a tight first visit with distinct endpoints. These minimality qualifications matter. A one-control loop alone can violate balance if one gives up distinct endpoints. The examples prove independence for the combined theorem. A4 is unnecessary for the stability part.


## Part III. Four specialization functors


### From native operations to certificate paths


Each application below gives rational signed rows \(m_{n,1},\ldots,m_{n,k_n}\) computed from its own data for a finite range of candidates. A candidate succeeds when every row is nonnegative. It takes both a native obstruction below the boundary and a construction at the boundary to identify the native answer. The numbers in the table specify the actual finite problems.

A budget allows choosing a smaller candidate. No monotonicity in a sampling parameter is assumed.


| Family | Candidate and range | Signed data | First success |
| --- | --- | --- | ---: |
| 1 | height cap 0 to 3 | flag inventory | 2 |
| 1 | products 0 to 8 | quotient dimension | 7 |
| 1 | oblique terms 0 to 4, jet terms 0 to 3 | pencil, flattening | 3, 2 |
| 2 | tail deletions 0 to 1 | full shifted form at zero | 1 |
| 2 | dwell 0 to 32 | weighted Gram minors | 32 |
| 2 | low bits 0 to 5 | successor multiplicities | 2 |
| 3 | link reductions 0 to 1 | three-layer Gram minors | 1 |
| 3 | messages 1 to 8 | distinguishable lap answers | 8 |
| 4 | dimension 2 to 3 | signed entropy enclosures | 3 |
| 4 | evaluations 1 to 7 | leading coefficient rank | 7 |
| 4 | edits 0 to 4 | negative residual copy count | 4 |
| 4 | centers 0 to 4 | four packed rows | 4 |


**The coordinate map used in all thirteen profiles.** Let \(K=\max k_n,\ U=\mathbb Q^{1+K}\). The control set consists of a source, a goal and **only reachable** prefixes \((n,j)\) with \(j<k_n\) and the first \(j\) rows passed. Reserve \(n\) at price \(n\), entering \((n,0)\) by the identity. The next check \(i=j+1\) costs zero.

The attempted matrix on coordinates \(0,i\) is \(\operatorname{diag}(s(m),0)\) and on the others the identity, where

\[
 s(m)=1-\frac{m}{1+|m|}.
\]

It is live precisely when its Schur defect is positive semidefinite. A live final check goes to the goal. Failure blocks before writing. These data do not use the proposed threshold.


* A1 uses \(d_s=d_t=0,\ d_{n,j}=k_n-j\). Entry adds \(k_n\), a live check debits one.

* A2 uses \(B=P=D=I\). The two defects are the same diagonal with entries \(1-s^2,1\) on \(0,i\) and zero elsewhere. Since \(0<s<2\), admission is equivalent to \(m\ge0\). The reference cap one is attained at entry. A passed prefix of length \(j\) has product rank \(1+K-j\) and has paid exactly \(j\) scalar journal slots.

  Thus the rank refinement at required rank one returns precisely the price in the table.

* A3 observes the control. A finer implementation can retain native records. On the tested graph even the coarser read \((j,\text{remaining signed rows})\), with distinct source and terminal symbols, works since it determines the next check, debit, successor observation and remaining count. All live steps are guarded. Save the old control and, for a check, the erased scalar.

  Divide coordinate zero by \(s\) and restore coordinate \(i\). Neither a previous vector copy nor the observation alone is needed as a substitute for this journal.

* A4 is checked **after** computing the rows. For the proposed boundary \(N\) set \(h_s=0,\ h_t=N,\ h_{n,j}=\min(n,N)\). Entry and all internal inequalities hold. A last edge can violate the inequality only on a cheaper branch. Such a branch has a specific negative row by the native proofs and never reaches a live last edge. The successful branch at \(N\) is tight.

  Unreachable suffixes must be excluded. Dwell one, for example, has signs \((-,-,+)\) and adding its isolated final step would break the dual.


For precision about functoriality, use the path category of each native **certificate procedure**. Objects are the initial record, reachable partial tests and completed records. Arrows are concatenations of reservations and valid tests, with the native witness data carried along.

Send the initial record to \(s\), a partial record to \((n,j)\), completion to \(t\), and each elementary arrow to the indicated control edge with its displayed matrix, fee and journal. The empty arrow maps to identity, concatenation maps to forward matrix composition, addition of increments and fees, and concatenation of receipts with reverse decoding.

This defines \(\Phi_1,\ldots,\Phi_4\) on the respective disjoint families. On the decision graph one can lift each branch by using the native computations below. A proof of the equivalence with those computations is essential. The functors do not identify entire ambient categories of flags, differential equations, learning systems or probability spaces.


## Phi1. Ordered legs and bilinear terms


The inputs are §1.1 to §1.3 of `pillar1_shtuka_bedrock/SHTUKA_BEDROCK_INTEGRAL_SPECTRAL_THEORY.md` and the lower bound, integral path and border gap in `pillar1_fmm_tensor/FMM_OBLIQUE_TENSOR_COMPLEXITY_THEORY.md`, relative to `refs/`. We give the reduction proving that the signed rows tested by the common construction have their claimed meaning.


### Ordered legs


Fix nonzero multiset rows $\lambda_s$ of size $d$ and trivial outer flags. For successive flags $P,Q$ starting at the whole dual space at level zero and eventually vanishing, put $d_{ij}=\dim(P^i\cap Q^j)$. The mixed difference

$$
m_{ij}=d_{ij}-d_{i+1,j}-d_{i,j+1}+d_{i+1,j+1}
$$

is the dimension modulo the sum of the two successor intersections, since their intersection is the diagonal successor. Its margins are graded dimensions. The leg has $m_{ij}$ copies of $j-i$. From zero heights, distribute incoming labels at $i$ into destinations $j$ with these counts. The margins guarantee exactly the next inventory, ending at zero.

Conversely from the resulting nonnegative paths $h_c$ take, at each step, the coordinate flag spanned at level $i$ by $e_c$ with $h_c\ge i$. The mixed differences count the specified moves. This proves existence equivalence without requiring a basis splitting all original flags at once.


More explicitly, at stage $s$ observe the sorted heights. Give a permutation $b$ of the next row to labels in increasing height order, breaking ties by index. Update by addition unless some component would leave $[0,n]$. The total height changes by $\sum b$ on success and is bounded by $dn$. Every prefix is nonnegative, and a complete return costs zero net change.

Sorting commutes with each such instruction followed by resorting, including rejection, because the input to the sorted calculation is always $(\operatorname{sort}h)+b$. Renaming label coordinates acts isometrically on the label space with Gram $I$. A guard can retain the old permutation for recovery of labelled heights. No contraction of height addition itself is assumed.

The finite decision uses the actual image sets starting at $U_0=\{0^d\}$, propagating all valid updates. For unbounded heights it suffices to cap by the sum of positive row maxima. The signed test at $n$ is $[0^d\in U_m]-1$. This is a finite reachable-set cut with an explicit predecessor proof in the positive case.


For $(0,2),(-1,1),(-1,-1)$ the path $(0,0),(0,2),(1,1),(0,0)$ attains $n=2$, forced by the first row. With last row $(-2,0)$ each column total is odd. For $(0,1),(-2,2),(-1,1),(-1,0)$ the second debit exceeds every available coordinate. Neither obstruction can be detected by the scalar total alone.


### Exact rank and a blocked move


For $M_{222}$ the quotient of a list of triples is its contraction $\sum a\otimes b\otimes c$, with indices $ij,jk,ki$ in row-major order. Include the instruction pointer when replaying the finite path. On aligned pairs $(a,b,c),(a,d,e)$ a flip adds $wd$ to $b$ and subtracts $wc$ from $e$. Mixed terms cancel. A merge with two common legs adds the remaining vectors.

The ledger is list length with increments $0,-1$. On the contracted tensor these operations transport by $I_{64}$ with Gram $I_{64}$. For guard recovery retain the affected indexed terms before normalizing signs or merging. The contraction alone does not decide move availability, so use the specified verified path, or keep the normalized signed list in the observation for testing applicability.

Starting at the eight school products, `p1_mm` replays the ten signed moves and one merge of the integral path and tests all 64 entries at every step. The seven terminal vectors in each mode have distinct supports, excluding any next proportional-factor flip or merge.


The dual is valid against *all* rational decompositions. For $r$ nonzero terms computing $AB$, change inputs to $LAG,G^{-1}B$ and output by $L^{-1}$, with $L$ lower unitriangular and $G$ upper unitriangular. Choose the two off-diagonal parameters avoiding the finitely many zeros of the product of first forms on $LE_{11}G$.

Each factor polynomial is nonzero by the four independent monomials, so a rational choice exists. Normalize these values to one by reciprocal transfers to second forms. Let $D$ combine the $r$ output matrices, $H=\ker D$. Products span the four-dimensional output. Write $y(b),x(b)$ for the normalized second forms on a matrix supported in row two, respectively row one, with row $b$.

Let $S,Z$ be diagonal first-form values on $E_{21},E_{12}$. Multiplication gives

$$
Dy=DSy=D(x-Zy)=0,\qquad D Z y=D x=e_1 b,\qquad D S x=e_2 b .
$$

Thus $J=\operatorname{im}y$ has dimension two. Send $b$ to $(Sy,x-Zy)$ modulo $J$ in $(H/J)^2$. In the kernel, applying $S$ to the second component gives $Sx-ZSy\in H$ by commutation. Since $Sy\in J$, the two output rows force $b=0$. The signed margin is therefore $2(r-4-2)-2$. It first vanishes at seven, already attained above.

`p1_injection` checks the actual chart with both parameters two and verifies the six independent columns consisting of two copies of $J$ in separate blocks and the two lifted images.


### Oblique tensor


$W=e_{100}+e_{010}+e_{001}$ has antichain support. Its two first-mode slices span a plane by a flattening minor $-1$. Their pencil has determinant $-\alpha^2$, so its singular directions span just one line. Length two would span the plane by two independent rank-one matrices, impossible.

Thus with plane dimension $d=2$ and singular span dimension $s=1$ the tests $r-d,r-d-[s<d]$ are exact, with equality in the second attained by the three displayed units. For the leading coefficient problem the minor still excludes length one by extracting the coefficient at twice the leading order in that minor.

The difference $(e_0+t e_1)^{\otimes3}-e_0^{\otimes3}$ starts with $tW$, attaining the sole margin $r-d=0$. The coefficient comparison uses the constant and linear arrays of all eight cells. In both problems the candidate budget charges one unit per simple term and the observation sums arrays, keeping separate coefficient levels for jets.


## Phi2. Tail elimination, a weighted link and a reversible observation


The coordinates below come from §H and §B of `NS388_GR390_ANALYTIC_FRONTIER.md` and Theorem 2 of `UNIFIED_BLOWUP_COMPUTATION_EQUILIBRIUM.md`. The first two profiles use leading minors as signed rows. Every sampled pivot is nonzero, so their nonnegative test here coincides with positive definiteness. At singular inputs one would need a closed positive semidefinite test, for instance all principal minors.


**Tail deletion.** Take \(U=I+4E_{12}, D=\operatorname{diag}(1/2,1/4)\). Then

\[
 M=U^{-1}DUD=\tfrac1{16}\begin{pmatrix}4&4\\0&1\end{pmatrix}.
\]

Candidate \(j=0,1\) removes \(j\) of three tail blocks. For \(n=3-j\), let \(B_n\) have head \(I-4MM^\top\), tail diagonals \(5I/2\) and adjacent links \(-I\). The signed rows are all leading minors of \(B_n\). Completing squares inward subtracts \(g_n I\) from the head, with \(g_0=0,\ g_{i+1}=1/(5/2-g_i)\). Put \(H=(1-g_n)I-4MM^\top\). The actual energy test is

\[
 \|2M^\top x\|^2+g_n\|x\|^2 \le \|x\|^2.
\]

It is the Schur test for a link from input metric \((1-g_n)I\) to output metric \(I\). Its slack is the minimum of the full form with head fixed at \(x\). For \(a_0=0,a_1=1,a_{i+1}=5a_i/2-a_{i-1}\), use tail vectors \(a_{n+1-i}x/a_{n+1}\), \(1\le i\le n\), which solve all tail rows exactly. The determinant of \(B_n\) is \(a_{n+1}^2\det H\).


| \(n\) | \(g_n\) | \(\det H\) | interval for \(10^6\lambda_{\min}(B_n)\) |
|---|---|---|---|
| 2 | \(10/21\) | \(925/112896\) | \((12548,12549)\) |
| 3 | \(42/85\) | \(-1891/1849600\) | \((-1569,-1568)\) |


Indeed \(H_{11}>0\) in both cases. The head \(x=(-H_{12},H_{11})\) gives value \(H_{11}\det H\) after lifting. For each lower endpoint \(u\), all leading minors of \(B_n-uI/10^6\) are positive. At \(u+1\) the determinant is negative. This proves the full gap sign flip and the profile threshold of **one deletion**.

The same \(B_n\) attains the worst gap for \(|h|\le2\), zero remainder, tail diagonals at least \(5I/2\), links of norm at most one and head \(I-h^2MM^\top\). Replacing each vector by its length bounds the form below by the scalar chain with head \(1-4\|M\|^2\). Taking every vector along a maximizing left singular direction attains that comparison for the displayed rational matrix.


**Weighted triple.** Put \(z=(32/33)^t,\ (x,y)=(z^{11},z^4),\ s=7/3,\ D=\operatorname{diag}(x,y,z)\) and \(U=I+s(E_{12}+E_{23})+(s^2/2)E_{13}\). Then

\[
 M(z)=U^{-1}DUD=
 \begin{pmatrix}
 x^2&sy(x-y)&s^2 z(x+z-2y)/2\\
 0&y^2&sz(y-z)\\0&0&z^2
 \end{pmatrix}.
\]

Test \(I-4M^\top M\) on integer candidates \(0\le t\le32\). This is exactly the Euclidean metric defect of \(2M\), or the bare link \(M\) in successive shell weights \(4^i,4^{i+1}\). Accepted links compose by the energy inequality, with unchanged ledger and full observation. Preflight veto leaves the input intact.

The cap one is a test level, with no rationality assumption on individual singular values.


To certify all later dwells, set \(p(z)=\det(I-4M^\top M)\). The squared minor expansion bounds its degree by \(4(11+4+1)=64\), since each minor of \(U^{-1}DUD\) draws from each diagonal factor without replacement. Interpolating \((1+w)^{64}p(w/(1+w))\) at the integers \(0,\ldots,64\) by forward differences gives consecutive coefficient signs in ascending order

\[
 +^{26},\quad -^{30},\quad +^8,\quad -^1 .
\]

The leading-minor signs at \(t=0,1,10,31,32\) respectively are \((- ,+,-),(-,-,+),(+,+,-),(+,+,-),(+,+,+)\). Descartes' rule gives at most three roots for \(0<z<1\), with multiplicities. The three determinant sign changes exhaust them. Each simple root changes the negative index by one, and it falls from three to zero, so only the last contact gives norm one.

The exact first safe integer is **32**. Here \(t\) is internal dwell, independent of the number of links.


**Dyadic observation.** On pairs modulo \(2^m\) take \(T_s(x,y)=(x+sy,y)\) and \(\Pi_r(x,y)=(x,y\bmod 2^r)\). Embed each pair as its standard basis vector over the rationals. The permutation matrix has \(P=I\) and preserves counting mass. Take zero ledger, and undo by subtraction with the same known control.

For cumulative shear \(S\), two representatives of a cell differ by \((0,2^rh)\), so their images differ visibly by \(S2^rh\). The projected inverse is well defined exactly when this vanishes for every \(h\). If \(\nu_m(S)\) is the truncated binary valuation, each cell thus has

\[
 c_r=2^{\max(0,R^*-r)},\qquad R^*=m-\nu_m(S)
\]

distinct successors of equal multiplicity. The row \(1-c_r\) detects precisely the split, and \(h=1\) witnesses every failure. A uniform cell produces \(\max(0,R^*-r)\) conditional bits. Simultaneous observations use the intersection of the nested kernels, hence the maximum prefix threshold. For \(m=5,s=8/3=24\bmod 32\), the first four endpoint thresholds are \(2,1,2,0\).

The first profile succeeds at \(r=2\). The path threshold stays two. A coherent projected inverse at this resolution recovers the earlier cell, with the hidden bits still unresolved.


## Phi3. Two-sided depth stability and a protected retrieval cut


**Stein coordinates.** Use §1 of `HYBRID_INFERENCE_DEPTH_DECONV_THEOREMS.md`. Let \(N_Le_i=e_{i+1}\), \(N_Le_L=0\), and \(T_L=I/2+bN_L\). At \(L=3\) candidates \(j=0,1\) use \(b=(4-j)/6\) and the leading minors of \(I-T_L^\top T_L\). The first link passes the adjacent test \(4/9<9/16\), yet \(T_3(1,1,0)=(1/2,7/6,2/3)\) has squared length \(74/36>2\). The threshold is one reduction by \(1/6\).

Indeed \(b=1/2\) makes both \(T_L,T_L^\top\) contractions for every depth by the triangle inequality, using \(P=I\), zero ledger and full observation. Projection to the first \(i\) layers intertwines the forward stack with \(T_i\), which is invertible. A refused link can be withheld before updating.

The unit cap is sharp across depths even for a single update by applying it to the all-ones vector and taking \(L\) large. For \(b\ge0\) with \(1/2+b>1\), the column \(T_L^{L-1}e_1\) has sum \((1/2+b)^{L-1}\), hence squared length at least \((1/2+b)^{2L-2}/L\). This proves the sharp uniform boundary.


The two-sided extension has a different quantifier. For any family of rational square stacks \(T\), uniform boundedness of all powers is equivalent to a common finite \(C\) such that, for each stack and each rational \(0<q<1\), positive definite solutions exist with

\[
 P_q=I+qT^\top P_qT,\qquad Q_q=I+qTQ_qT^\top,\qquad
 (1-q)P_q,\ (1-q)Q_q\preceq CI.
\]

Indeed a uniform power bound \(K\) gives both solutions by geometric summation of forward and adjoint Gramians, with \(C=K^2\). Iterating the homogeneous difference equation bounds its norm by \(q^jK^2\) times itself, proving uniqueness, hence rational solutions by linear algebra. Conversely iteration bounds the two finite Gramian sums by the solutions.

Every split pairs \(T^jx\) with \((T^\top)^{k-j}y\) to give \(y^\top T^kx\). Weighted Cauchy-Schwarz with weights \(q^j,q^{-j}\) gives

\[
 (k+1)^2|y^\top T^kx|^2 \le q^{-k} C^2\|x\|^2\|y\|^2/(1-q)^2 .
\]

Take \(q=k/(k+1)\) for \(k>0\). The binomial expansion gives \(q^{-k}\le\sum_{i=0}^k1/i!<4\), proving gain at most \(2C\), a sufficient estimate. The identity covers \(k=0\). This equivalence uses both discounted tests and does not impose a common contracting metric.

The verifier solves for \((1-q)P_q\) in descending indices, reverses both axes for \((1-q)Q_q\), and checks both equations and caps at depths one through three. For \(b=2/3,L=3\) the unit normalized cap passes at \(q=2/3\) and fails at \(q=1/3\).


**EGHA.** Use Theorem 1 of `EGHA_POST_TRANSFORMER_THEORY.md`. Prefix \(x\in\{0,1\}^3\) loads row \(i\) with \((i+1)\bmod3+2^{32}x_i\), where the reduction modulo three applies only to the successor. A lap recovers \(x\). For a query-independent cut counting all accessible state, exact deterministic retrieval needs \(M\ge8\) messages.

Summing the unit demands over the eight distinguishable answers gives the capacity row \(M-8\). A collision fails on an edge where the labels differ. Identity encoding attains eight. With two messages the largest fiber has size at least four, attained by keeping one bit.

Uniform guessing in a balanced fiber achieves worst full success \(1/4\), optimal because probabilities in a fiber sum to at most one. For one random-access key with shared randomness, freezing all tapes gives two answer vectors. Their total nearest Hamming cost over eight words is at least six, attained by \(000,111\).

A uniform XOR pad followed by nearest-center choice and unpadding gives each input and each key error \(6/24=1/4\), by coordinate symmetry. This last encoding permits unrestricted work before the cut.


For rollback use the actual page coordinates. Pack four 128-bit rows and 117 untouched application bits into data bits 10 through 638. Check columns are \(2^i\) at bits \(0\le i<10\), then the increasing nonpowers from 3 through 639 on data, and zero at bit 639. XOR the data syndrome into the ten checks and the parity of data plus its computed checks into bit 639.

This map \(C\) is involutive since it depends only on data. It exchanges canonical and cleared checks. Distinct columns correct each single substitution using odd parity and reject every double by even parity with nonzero syndrome. This requires at most two distinct substitutions per transfer, a fresh canonical source, and reliable local operations, addressing, log and controls.

A failed transfer withholds publication.


For fixed address \(a\) and row \(y\), apply \(C\), XOR \(a\) into the high 32 log bits, swap the addressed row with the low 128 log bits, XOR \(y\) into the row, then apply \(C\). A blank slot yields exactly \((a,\text{old row})\) and the canonical replacement. Reverse the gates on veto, keeping controls fixed. Later LIFO undo reads the current row as \(y\) and the logged address as \(a\).

Occupancy is separate because a log entry can be zero. A dirty low slot \(v\) would write \(v\mathbin{\mathrm{xor}} y\) even with correct checks.


At fixed stack capacity take occupied depth as ledger with increments \(+1,-1\) on push and pop. Guard overflow and underflow. Each fixed-control gate on the full wires permutes basis states and thus has Gramian \(I\). On canonical pages the observer decodes logical rows, stack and depth, forgetting untouched application bits.

The update descends exactly since neither the row swap nor the controls use those bits. Reading by XOR into scratch and clearing it before controls change leaves the page fixed. Induction on pushes, reads and pops therefore gives exact published answers at every finite horizon. Commit retirement and channel repair are outside the reversible gate.

The finite test walks all eight cycles, repeats an address and reverses the entire stack.


## Phi4. Four different finite obstructions


The input data come from §1 and §2 of `pillar4_comparator_w2/COMPARATOR_WAVE2_SOLVES.md` and §A and §B of `pillar4_comparator_titans/COMPARATOR_TITANS_SOLVES.md`. The following maps feed the signed margins of the profile construction. Analytic inequalities and existence of derivations are proved separately.

In particular, a finite rational test of an interpolation formula cannot produce algebraically independent real numbers.


### GaussianFiniteEntropy


Write \(L=\log 2,\ b=nL/4,\ a=2^{-n/2}\). At a live conditional law on a dyadic cell, remove the first strict descendants with mass \(t>a^h\) at depth increment \(h>0\). They are disjoint by dyadic nesting. Take one of those branches or the residual of mass \(p\), which keeps the cell and stops iff \(p\ge 1/2\).

Let \(D\) be relative entropy with respect to uniform probability on the cell, \(\Delta\) the depth increment and \(J\) the indicator of a new stop. The new density on a branch of mass \(t\) is the old density restricted to the branch and multiplied by \(2^{-nh}/t\). This also works at \(h=0\) on the residual. Integration gives

\[
D-\mathbb E(D'+b\Delta)=p\log p+F,\qquad
F=\sum_{\rm heavy}t(\log t+3bh)\ge\sum_{\rm heavy}bht .
\]

Finite initial entropy suffices for the countable sum since the negative part of \(x\log x\) is bounded, the child divergences are nonnegative and only one correction can be negative. Conventionally \(0\log 0=0\). For \(p\ge1/2\) the loss is at most \(Lp\). Otherwise \(q=1-p>1/2\) and \(-p\log p\le Lq\) by differentiating \(-p\log p/(1-p)\), whose derivative is nonnegative.

Thus \(n\ge4\) suffices by \(b\ge L\).


At \(n=3\) let \(k_j\) count heavy jumps of size \(j\). Since \(a>7/20\), \(k_1\le2\). The four rows for candidate 3 are rational lower bounds on the following sufficient margins.


| Cases | Margin | Reason |
| --- | --- | --- |
| \(k_1=0\) | \(2b-L\) | Divide the bound on \(F-Lq\) by \(q\). |
| \(k_1=2\) | \(2b(7/20)-(3/10)\log(10/3)\) | \(p<3/10<1/e\), where the loss increases. |
| \(k_1=1,\ k_2\ge2\) | \(b(7/20+4/8)-1/e\) | \(a^2=1/8\), and the loss peaks at \(1/e\). |
| \(k_1=1,\ k_2\le1\) | \(17L/32-1/e\) | Subtract \(3bt\) per term. The first remainder is at least \(-1/e\), the second at least \(-b/8\) by monotonicity of \(t(\log t+3b)\) from \(1/8\), and the rest nonnegative. Use \((3b-L)q-b/8\ge17L/32\). |


All four rows are positive. The verifier integrates the geometric sum for \(2/(1-z^2)\) through degree 30 at \(z=(x-1)/(x+1)\) for \(x\ge1\), bounding the log remainder by \(2z^{33}/(33(1-z^2))\). For \(e\) the degree-nine sum has tail at most \(11/(10\cdot10!)\).


Thus \(\mathbb E(D'+b\Delta)\le D+L\mathbb E J\) and \(\mathbb E(\Delta+J)\ge1/2\) at every live node. Summing conditionally up to fuel \(N\) bounds expected depth by \((D_0+L)/b\) and expected attempts by twice one plus twice expected depth. The cells, logs and their event fibers are countable families of measurable sets by induction on fuel, so stopping and terminal logs are measurable.

Monotone convergence gives integrability of the two counts and almost sure termination. At a positive terminal log the cell descends from the root and every strict descendant either lost all mass or gained at most a factor two over the threshold, proving regularity. Fatou gives the final entropy bound with \(L<2/e\).


At \(n=2\) use six independent child choices with \(r=33/64,\ s=31/64,\ u=3/5,\ w=(r,sr,s^2u,s^2(1-u))\), then uniform conditional volume. In every suffix of \(w\) the first normalized mass exceeds half. Every other normalized mass \(v\) satisfies \(2^h v r^{h-1}\le1\) for \(1\le h\le6\), after which uniform subdivision only improves the inequality.

Thus retries remove just the first child, depth is six and terminal divergence vanishes. The candidate 2 row is the strictly negative rational upper enclosure of

\[
6\sum_i w_i\log(4w_i)+2/e-3L .
\]

It rules out every uniform dimension cutoff at most two. In this application the rational profile classifies the two certificates. The entropy inequality is in expectation, with no claim of pathwise rational relative entropy.


### EuclideanRamsey


On \(k=1,\ldots,7\) distinct nonzero nodes, map the degree-six evaluation matrix \(V_{ij}=z_i^j\), \(0\le j\le6\), to the row \(\operatorname{rank}V-7\). Its first \(k\) columns have Vandermonde determinant \(\prod_{i<j}(z_j-z_i)\ne0\). Below seven, \(Z^{6-k}\prod_i(Z-z_i)\) vanishes at all nodes and has top coefficient one, so the leading coefficient cannot be recovered.

At seven the Lagrange leading coefficients recover it. Over \(\mathbb Q(\mathrm i)\) multiplication by \(a+\mathrm i b\) is the rational block \(\left(\begin{smallmatrix}a&-b\\ b&a\end{smallmatrix}\right)\), doubling the ranks under restriction of scalars. The test uses \(t=0,\ldots,6\), \(z=a+\mathrm i b=(1-t^2+2\mathrm i t)/(1+t^2)\), verifies the minors and the seven Laurent moments for

\[
w_j=z_j^2/\prod_{k\ne j}(z_j-z_k),\qquad
\sum_jw_jz_j^d=[d=4]\quad(-2\le d\le4).
\]


For the actual coloring take algebraically independent real parameters. The unit-circle parametrization is injective since \(t=b/(1+a)\). A congruent copy has form \(x_j=x+a_ju+b_jv\) with \(u,v\) orthonormal by polarization of distances on two independent differences and vanishing squared errors for the rest. Prescribe a complex derivation \(Dt_j=(1+t_j^2)z_j^2/2\).

Extend the independent set to a transcendence basis, set other derivatives to zero and use the quotient rule. Algebraic extensions force \(D\alpha=-(D_{\rm coeff}m)(\alpha)/m'(\alpha)\) for the minimal polynomial \(m\). Separability gives a nonzero denominator, the product rule kills the ideal generated by \(m\), and uniqueness makes finite extensions compatible.


Put \(P=(u-\mathrm i v)/2,\ Q=(u+\mathrm i v)/2\), using the bilinear dot product. Since \(Dz_j=\mathrm i z_j^3\),

\[
Dx_j=Dx+(DP-\mathrm iQ)z_j+DQ/z_j+\mathrm iPz_j^3 .
\]

In the square \(Y(x_j)=Dx_j\cdot Dx_j\) the degree-six coefficient vanishes and the degree-four coefficient is one by \(P^2=P\cdot DP=0,\ 2P\cdot Q=1\). The lowest power is at least \(-2\). Thus \(\sum_jw_jY(x_j)=1\), while \(\sum_jw_j=0\). Color each point by the seven base-16 bins of the fractional parts of \(\operatorname{Re}(w_jY)/2\).

A monochromatic copy puts \(1/2\) within \(7/16\) of an integer, impossible. This excludes the seven-point copy and hence its nine-point extension with \(16^7\) colors. Seven is sharp for unrestricted leading-coefficient extraction. No minimal cardinality for all non-Ramsey configurations follows.


### MatrixRemoval


Use the source host at \(h=1,\ m=2,\ n=776\). The target has a \(64\)-square anchor \(S\) of off-diagonal ones, except that rows 32 through 63 display their zero-based five-bit words on columns 59 through 63. The two added rows and columns have signatures \(e_0,e_1\) and corner \((1,0,1,1)\) in row order.

Each mode has 64 groups of two anchors per axis with incidence \(S\) in-mode and zero across modes. The final eight positions on each axis are four pairs. In order these are minus root, leaves, plus root, dummy on rows and dummy, plus root, leaves, minus root on columns. Dummy incidences are one. Plus roots and leaves see plus root columns with ones. Leaf pairs see \([i\le j]\).

Other incidences vanish. Roles give the two unit signatures in each mode, zero elsewhere.


| Mode | Rows | Columns |
| --- | --- | --- |
| \(V^+\) | leaf, plus root | dummy, plus root |
| \(V^-\) | minus root, leaf | dummy, minus root |
| \(W_i^+\) | leaf \(i\), dummy | plus root, leaf \(i\) |
| \(W_i^-\) | leaf \(i\), dummy | leaf \(i\), minus root |


Choose a uniform leaf and independent uniform offsets in every root, dummy and anchor block. Protect selected incidences touching anchors or dummies and the root versus root incidences. Each such fixed cell is sampled with probability \(1/4\). After \(e\) edits the probability of an intact selection is at least \(1-e/4\).

In that event, write \(u_+,u_-\) for the two leaf versus root bits and \(v\) for the common leaf bit. Avoiding the corner in both \(V\) modes forces \(u_+=1,u_-=0\), and avoiding both \(W\) modes then forces \(v=1\) and \(v=0\). Each fixed copy has probability at most \(2^{-128}/8\) since the 128 anchors, one leaf, a dummy offset and at least one root offset are prescribed.

Union bounding gives the lower profile \(2^{129}(4-e)\) for \(0\le e\le4\).


Clear the first \(e\) dummy-row versus leaf-column entries in row order. Every embedded \(S\) uses at least 56 anchors per axis since only eight positions remain. Its lines are distinct with at least 48 ones each. Any two selected anchor rows share a one on an anchor column since each misses at most 16 entries.

All anchor rows therefore belong to one mode and similarly all anchor columns must share that mode. No group repeats by distinctness. A non-anchor then sees at most one of those anchor positions with a one, impossible. Order fixes the groups and the unit signatures force the remaining roles.

Enumerating the six modes leaves only \(W_i^-\), two parent offsets per uncleared dummy-leaf cell and \(2^{128}\) anchor choices. Thus the row for budget \(e\) is minus the computed minimum number of copies, first zero at four. This is the full edit profile of the specified finite host.


### MetricEntropyDuality


An exact small restriction of the large construction is available by normalizing the slot vectors. For real \(a,b\ge1\) set

\[
s=\lceil24a\rceil,\quad B=\lceil b\rceil,\quad h=3^{s-1},\quad r=2Bhs^2,\quad
D=r^h,\quad u=shD,\quad H=s^2 2^u,\quad C=u(2H+1)^H.
\]

Take a prime \(p>\max(C,hDu^{hD}+uh)\) and \(X=\mathbb F_p^{[r]^h}\). For each \(i\in[u]\) and slot \(k\in[h]\) choose \(t_{i,k}\in\mathbb F_p^r\). Write \(E_I\) for evaluation of an array as a multilinear form at \((t_{I_k,k})_k\). Require every list of \(D\) tuples with disjoint index sets to give a basis of evaluations.

Its determinant is a nonzero polynomial since assigning the tuples distinct coordinate tensors makes it a permutation determinant. Multiply all such determinants and **also all first coordinates**. The product is nonzero of degree at most \(hDu^{hD}+uh<p\), hence has a nonzero evaluation by induction using the univariate root bound. Scale each slot vector to first coordinate one.

This preserves all ranks.


The label at \(i\) consists of all slot contractions against \(t_{i,k}\), at most \(q=p^{hr^{h-1}}\) possibilities. For \(T\) missing at most \(u/s\) indices, join arrays sharing a label indexed by \(T\). For \(x\ne y\), delete indices of a maximal disjoint family of tuples killing \(y-x\). Fewer than \(D\) tuples occur, leaving an allowed \(T\).

Any path of length at most \(h\) would give a tuple of edge labels padded within \(T\) whose evaluation is constant along the path, a contradiction. Consequently

\[
R(x)_{v,T}=s^{-1}\sum_{j=0}^{s-1}[x\in B_T(v,3^j-1)]
\]

separates the rows by sup distance one. In particular, take \(a=b=1\), \(s=24\), and \(x_k=k e_{(1,\ldots,1)}\) for \(0\le k<4\). Every evaluation reads exactly \(k\), so on columns \((x_l,[u])\) the matrix is exactly \(I_4\). A translate of the closed unit cube has diameter two. Covering the four full rows \(3R(x_k)\) takes four centers, attained by the points themselves.

The row for budget \(n\) is \(n-4\). The identical argument gives \(n-p^D\) for the complete packed set. Neither count asserts equality for the entire convex hull.


For context, write \(L\) for the unit cube and \(K=\operatorname{conv}(\{\pm3R(x)\}\cup s^{-1}L)\). It is a symmetric convex body between \(s^{-1}L\) and \(3L\), giving a finite grid cover. To see the dual bound take \(\|\lambda\|_1\le1\). Omit columns missing a common index of least omitted absolute mass, costing at most \(1/s\) by averaging.

At each radius \(\rho=3^j-1\), greedily group all unassigned balls through any pivot with incident mass above \(1/s\). There are at most \(s\) groups and residual pointwise error at most \(1/s\). Replace each such ball by the radius \(2\rho+1\) ball at a fixed representative of the pivot's common label. This contains the original ball and lies in its expansion to \(3\rho+2\).

The indicator errors telescope over levels, costing at most \(1/s\) after averaging. Group signed weights by slot and \(T\), flooring to multiples of \(1/H\), at cost at most \(s2^u/H=1/s\). The verifier checks the signed rounding on \((-7,5,6,-1)/19\) supported on the four indicated columns by computing \(H\bmod19\) exactly.

On these columns each pivot separates the four rows at every used radius.


There are at most \(M=Cq^{s^2}\) codes counting the index, \(s^2\) labels and \(H\) integers. Pick a center from each used fiber. Differences in a fiber have one-norm at most two and row pairings at most \(8/s\), so support on \(K\) is at most \(24/s\le1/a\). Since \(L^\circ\) is the one-norm ball by sign testing, this gives a cover by translates of \(a^{-1}K^\circ\).

With positive dual and primal covering numbers,

\[
N_D^B\le M^B=C^B p^{D/2}<p^{B+D/2}<p^D\le N_P
\]

by \(Bhs^2/r=1/2,\ D>2B\). Thus \(b\log N_D<\log N_P\). The verifier cancels the common power in the exponent identity. It does not enumerate a field or a cover at this scale.


## Further operator checks and reconciliation of scopes


### Discounted depth inside A2 over the rationals


There is a direct rational link between the two discounted systems in Phi3 and the storage law. It avoids even a square root of the discount. Put \(R=\left(\begin{smallmatrix}0&q\\1&0\end{smallmatrix}\right)\), \(J=\operatorname{diag}(1,q)\). Then \(R^\top JR=qJ\). For each \(S=T,T^\top\), use one loop with \(F=R\otimes S,\ B=J\otimes I,\ P=J\otimes P_q(S)\) and \(P_q(S)=I+qS^\top P_q(S)S\).

The Schur defect is **exactly** \(J\otimes I\). Both systems can be put in one direct sum. Positive solutions give \(B\preceq P\preceq [C/(1-q)]B\). Use zero account, one observed control serving as start and goal, zero fee and the empty tight path. On a guarded loop record the kernel components by Theorem 2, or use the inverse for invertible stacks.

The two finite discounted sums in Phi3 are precisely the accumulated Schur losses for initial vectors in the first block of each summand. The split pairing then yields the common power bound. The factor \(C/(1-q)\) is a coercive estimate for this lift. It is not asserted optimal. The sharp unit depth boundary for the original shift is proved separately.


This distinction applies to the other local maps as well. A native admitted link can be iterated at the accepting control by adjoining a direct summand with its native storage, transported identically before arrival. Assign the new loop fee and increment zero, leave the profile coordinates unchanged, and use the native inverse or log on the added summand.

The price and the singleton terminal test are unchanged. For the positive two-tail head, the normalized test \(4MM^\top\preceq(1-g_2)I\) implies contraction of \(2M^\top\) itself. For the weighted triple the corresponding link is \(2M\). For deterministic reversible finite updates it is the permutation on rational basis vectors.

A quotient on the native microstates or page wires in the preceding proofs is a separate observable on that dynamics. A many-point native observation fiber by itself is not the graph's singleton goal.


### How much is formal


`KeystoneMasterTheorem.lean` is **uncompiled_source**. The evaluation formulation of A2 uses Young contact and adjointness and is valid even when an implementation exposes no matrices. The balance, reverse storage, lifted words, rollback, global uniform ceiling, exposed sharpness and tight-price theorems are separate declarations.

The price proof also permits signed fees under its stated dual hypotheses. The four drops include explicit global violations. The bit example is one overwritten cell with an old-bit record and unit cost from zero. The leg example is the rank-one chain \((+1),(-1)\) with a paid first crossing and then free terminal waits.

The exterior-power search, analytic arguments and the full native examples are paper proofs with finite tests. Static parsing of the source does not check elaboration, kernel acceptance or dependencies.


## Strict NO_FORCED_LINK horizon


| Domain | Established under the displayed hypotheses | Outside the implication |
| --- | --- | --- |
| Finite flags and arithmetic | Nonnegative column lifts with zero endpoint, exact height test | Infinite-dimensional Langlands, global RH, a realization of a global arithmetic operator |
| Bilinear complexity | The two-by-two contraction, a specified isolated endpoint and the oblique pencil gap | General rank classifications, fastest multiplication exponents, unrestricted flip distances |
| Physics | Signed finite gaps, a weighted matrix test, closure of a specified dyadic observer | Global 3D NS regularity, physical singularities, a global spacetime evolution or an entropy arrow for all coarse observations |
| Depth and memory | A power criterion and conditional exact symbolic transactions | Training convergence, measured hardware throughput, unmeasured perplexity or task accuracy |
| Entropy and Ramsey | The stated regularization cutoff and a seven-parameter obstruction using a derivation | A solution to all Gaussian experiments, a smallest non-Ramsey set, measurable colorings |
| Removal and covering | The displayed ordered finite host, exact packed-row prices and the signed-code comparison | Optimal full convex-body covering numbers or an unrestricted edit classification |
| Implementation | Exact finite arithmetic and static source checks | A completed proof-assistant run, empirical validation of a device or a historical priority finding |
