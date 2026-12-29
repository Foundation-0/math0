# What the lower bound in `ShtukaOf` measures

**Conclusion.** The rank carried through the construction is a normalized flag pairing. A family of trace covectors forces a lower bound on the rank seen by a truncation. An upper bound on a squared norm then forces the box identity. The supplied source gives no inequality converting the height allowance alone into an ordinary CP rank lower bound. Below, §1 records the source implications, §2 models two pieces exactly, and §§3–4 prove a finite height theorem for explicitly constrained integral bilinear algorithms.

## 1. Source extraction (N0, conditional on the stated source hypotheses)

Use C for [Challenge.lean](https://math.mit.edu/~drew/gln/challenge/Challenge.lean), checked against a local copy, SHA-256 `7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d`. Local filenames starting `Motives_` below refer to local copies of the same revision. The GitHub source links use gln revision `9924a353b78b2920c20fdf585ae0e302d6206451`. I inspected the definitions and selected proof paths. No replay or validation of the global hypotheses is claimed.

1. **Objects.** C 28646–89 works on the order \(O=\mathbf Z_\ell[\rho(G_K)]\) in the endomorphisms of the representation. A box at \((n,t)\) is a flag on a finite residue carrier. Write \(\langle\ ,\ \rangle_\phi\) for the nested limit of reduced flag pairings divided by \(U_i\). The order is the index ultralimit followed by depth parameter \(c\downarrow0\). C 28118–50 defines
   \[
     \rho_\phi(Y,f)=-\langle Y,\operatorname{quot}(\ker f)\rangle_\phi.
   \]
   This is `Fibre.rk`. `Mor` tests invariance of a product flag under an additive shear up to `Same`. `Bdd` tests the appropriate truncations. `Vec` applies `Bdd` to a marked column from the digit lattice. Product closure in C 28680–82 adds bounds on vectors. It does not count simple tensors.
2. **The precise height test.** For every allowed pair \(t\le n=O_{\mathcal U}(U)\) and every eventually positive \(m\) with \(\log m_i/U_i\to_{\mathcal U}0\), there must exist a generically `Same` representative \(Y'\) with
   \[
   \operatorname{height}(Y'_i)=\int\operatorname{ht}(Y'_i(t))\,dt
     \le s_i\sqrt{U_i}/m_i
   \]
   eventually (C 27747–59, 27980, 28182–90). The representative can depend on the test. In particular the source condition is unchanged upon replacing \(\sqrt U\) by \(U^\alpha\) for any fixed real \(\alpha\), by rescaling \(m\) by the same subexponential factor. See the earlier functoriality note, lines 334–350, including its zero-height example outside the shortness assumption.
3. **The tensor operation.** Write \(d=\operatorname{rank}_R O\), \(u=\operatorname{rank}_R M\), \(R=\mathbf Z_\ell\). A mark transports \(Y\) along \(m\mapsto \rho(\mathrm{Frob}_v)\otimes m\). The spread \(S\) applies the Harder–Narasimhan operation to \(s\,w(v)\,d\) times those marks and rescales by \(1/s\). The raw weight is \(\log(p_v)/p_v\) on a chosen frame and prime window, zero elsewhere, normalized by its integral. The defined tensor uses the window parameter \(\exp((\log n)^2)\). Taking \(M=R,\ Y=\beta\) and identifying \(O\otimes_R R\) with \(O\) gives the candidate. See [RepresentationVirtualLattice.lean 55–81](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Shtukas/Shtuka/RepresentationVirtualLattice.lean#L55-L81). The exactness in C 27874–75 also multiplies the ranks of independent events. Neither operation states CP rank multiplicativity. The earlier rank-2 ladder calculation, lines 9–19, concerns separate two-cut prices.
4. **Where height enters.** At nonnegative measurable depth \(\Delta\), C 28007–08 bounds the integral of \(\Delta\) times the positive excess of a specialized meet rank over its generic value by the sum of the two heights. Integrate twice over thresholds. For capped flags \(F,G\) of widths \(L_F,L_G\) and reduced pairing \(P_\omega\), the result is
   \[
   \int [\Delta(\omega)(P_\omega(F,G)-P(F,G))]_+\,d\omega
       \le L_G\operatorname{height}(F)+L_F\operatorname{height}(G). \tag{1}
   \]
   Marginals cancel after shifting to nonnegative variables. See [Average/Height.lean 261–302](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Shtukas/Average/Height.lean#L261-L302). For example let \(G\) be a fixed shear of \(F\), both capped by \(\pm B\sqrt U\), with \(F\) itself satisfying the height test. If on a set of mass \(w>0\) the reduced squared distance at depth \(cs\), \(c,s>0\), is \(\le\eta^2 U\), then
   \[
   d_2(F,G)^2/U\le\eta^2+8B/(cwm).
   \]
   Indeed the decrease of squared distance equals twice the increase of pairing and the shear preserves height. For approximants one must add the endpoint errors as in the earlier functoriality note, lines 263–282. Its lines 290–305 separately weight a prescribed decomposition of an identity tensor.

   The source applies (1) in the covector argument [Chart/Nakayama.lean 75, 183–189, 223–241](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Shtukas/Chart/Nakayama.lean#L75-L75) and in [Chart/ShortMean.lean 163–174](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Shtukas/Chart/ShortMean.lean#L163-L174). In the latter, if \(x\) approximates \(y\) within \(\delta>0\), has height at most \(H\), and clipping \(y\) and a neutral quotient flag \(\Lambda\) at \(\pm b'\) costs at most \(\delta\) each, the weighted integral of a majorant for the reduced norm of their sum at depth \(2s\,w(v)b\) is bounded by
   \[
   \|y+\Lambda\|+7\delta+\frac{b'H}{sb\delta}.
   \]
   Here \(b,b',s>0\). With \(b,b',\delta\) fixed positive multiples of \(\sqrt U\), the last term after normalization is \(O(1/(m\sqrt U))\) for \(H\le s\sqrt U/m\). The proof also uses the grading comparison C 28036–42 through [Chart/ShortMean.lean 97–120](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Shtukas/Chart/ShortMean.lean#L97-L120). These are inputs beyond elementary matrix algebra.
5. **The lower and upper bounds.** Work in the generic fibre with the source smallness, frame, admissible scale, box, lattice and lightness hypotheses. Put \(D_t=\mathrm{down}_{n,t}\) on the tensor carrier. The exact chain used in `Motives_Shtuka_Existence.lean` 140–169 is
   \[
   \rho(S,D_t)\ \ge\ \rho(S,\mathrm{id})
       =d\,\rho(Y,\mathrm{id})=d u\log\ell\ \lim_{\mathcal U}t_i/U_i=:L.
   \tag{2}
   \]
   The lower comparison is [SpanningSets.lean 158–175](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Shtukas/Shtuka/SpanningSets.lean#L158-L175). Trace covectors admit scaled duals \(\operatorname{tr}(z_k\rho(g_j))=\ell^{e+e'}\delta_{kj}\). This gives surjectivity up to a fixed power, then the source Nakayama argument converts local rank tests into the first inequality, see [CovectorsDetermineBox.lean 76–118](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Shtukas/Shtuka/CovectorsDetermineBox.lean#L76-L118). The proof chooses depth \(s_i/\exp(\sqrt{U_i})\) and auxiliary lightness scale \(s_i U_i\). The rank identity is [AverageOfMarks.lean 148–156](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Shtukas/Shtuka/AverageOfMarks.lean#L148-L156). It multiplies a flag rank by a free module rank.

   `Motives_ShortConditionDefs.lean` 8–15 and `Motives_ShortCondition.lean` 12–46 give \(\|S_i\|^2\le d u t_i\log\ell+\varepsilon U_i\) eventually for every \(\varepsilon>0\). For the finite comparison and the passage to the limit see [Chart/ShortAverage.lean 76–90, 143–191](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Shtukas/Chart/ShortAverage.lean#L76-L191). Let \(\Lambda=\operatorname{quot}(\ker D_t)\). Its squared norm is \(du t_i\log\ell\) before normalization. Thus the normalized limit of \(\|S+\Lambda\|^2\) is at most \(L-2L+L=0\), exactly `Box.opp` (C 28139–40). The low tensor construction then uses equivalent spreads at adjusted scales, `Motives_Shtuka_Existence.lean` 195–241.
6. **Uniqueness.** `Motives_RepresentationHasShtuka.lean` 51–58 requires `StateTheory`, `ElementFunctorNoiseTheory`, `HeightAverageLaws` and `W.HasShtukas`. Its lines 88–93 use the competitor's shortness at exponent zero on a negligible prime window, [Vectors.lean 65–73](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Shtukas/Shtuka/Vectors.lean#L65-L73) and `Equal.of_le`. The local-to-generic outgoing-map comparison averages marked shears against a low target, see [OutgoingMorphisms.lean 57–79](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Shtukas/Shtuka/OutgoingMorphisms.lean#L57-L79). The existence proof and this uniqueness implication have distinct roles. I also checked `../../portals_dec29_gln_pnp/shtuka_legs_door/scholze_jugendtraum/Jugendtraum_fulltext.txt` lines 1–17, 1305–1362 and 2594–2604. [Those lecture notes](https://people.mpim-bonn.mpg.de/scholze/Jugendtraum.pdf) discuss a different geometric framework. The quantitative statements above are taken from gln.

## 2. Two finite calculations (N0)

**A common Gaussian chart.** By C 27835–43, 27890–93, 27996–97 and 28026–27 a common product chart has zero height, diagonal covariance with variances the block entropies, and coefficient-wise averaging. Compare the earlier rank-2 note, lines 114–134. In \(d\) independent equal low-digit blocks use the variance \(ut\log\ell>0\) as unit. Fix rational weights \(w_j\ge0\) summing to one. Average the marked coefficient vectors \(-d e_j\) and compare to the quotient vector \(\mathbf 1\). In these units the negative pairing is \(d\) and the energy and opposition defect satisfy
\[
 E=d^2\sum_j w_j^2,\qquad E-d=\sum_j(d w_j-1)^2,\qquad k E\ge d^2,\quad k=|\{j:w_j>0\}|.
\]
The last inequality is Cauchy–Schwarz, sharp precisely for equal active weights. Thus \(E\le d+\eta\) forces \(k\ge\lceil d^2/(d+\eta)\rceil\). For the associated rational diagonal tensor \(\sum_j d w_j e_j^{\otimes3}\), the nonzero diagonal minor and the displayed expression give ordinary and border rank \(k\). This identification uses the chosen diagonal tensor. No identification of an arbitrary spread with such a common chart is assumed.

**A covector frame.** Let \(A=\mathbf Z/p^n\), \(0\le t\le n\), \(W\le A^{du}\), \(D\) reduction modulo \(p^t\) and \(\rho(f)=\log_p |f(W)|\). The block rows \(\phi_j\) of \(((I+pB)\operatorname{diag}(p^{e_j}))\otimes I_u\), \(e_j\ge0\), give
\[
 \rho(D)\ge\rho(\mathrm{id})-
 u\sum_j\min(e_j,n-t)-\sum_j(\rho(D,\phi_j)-\rho(D)). \tag{3}
\]
Indeed \(K=W\cap\ker D\) has length \(\rho(\mathrm{id})-\rho(D)\). Its image in each block has length \(\rho(D,\phi_j)-\rho(D)\). The joint image embeds in the product, and \(I+pB\) is a unit modulo \(p^n\). The joint kernel inside \(\ker D\) has length \(u\sum_j\min(e_j,n-t)\) by counting each coordinate. Equality with zero increments holds by choosing the \(j\)-th block of \(W\) equal to \(p^{n-e_j} A^u\) if \(e_j<n-t\), and \(A^u\) otherwise. For fixed exponents the kernel allowance divided by \(U\) tends to zero. Equation (3) tests the finite module step behind (2). The full source uses varying fibres and flag rank where the same subgroup \(W\) need not exist.

## 3. Integral flag theorem (N1 quantitative model)

The following is a standalone theorem. It models the excess-of-meets estimate (1) and imposes a **per-summand local condition** to obtain a bilinear complexity bound. This extra condition is absent from `ShtukaOf`.

Let \(X=(X_i,\alpha_i)\), \(Y=(Y_j,\beta_j)\) be descending flags of saturated sublattices of \(\mathbf Z^N\), with positive rational step widths each family summing to one. For a basis matrix \(B_L\), put
\[
 V_L^2=\det(B_L^tB_L),\quad
 h(L)=\tfrac12\min\{a\in\mathbf N:V_L^2\le 2^a\},\qquad
 H=\sum_i\alpha_i h(X_i)+\sum_j\beta_j h(Y_j).
\]
The empty Gram determinant is one. This dyadic upper bound for log covolume is basis independent. Each example below has dyadic squared volumes so no slack arises from rounding.

Take a finite set of primes \(p\), positive integer depths \(1\le a\le A_p\), and rational weights \(0<w_p\le\log_2 p\) (all examples use 1). For each pair \(X_i,Y_j\) define
\[
 \begin{split}
 g_{ij}&=\dim_{\mathbf Q}((X_i)_{\mathbf Q}\cap(Y_j)_{\mathbf Q}),\\
 L_{ijpa}&=\{ x\bmod p: x\in X_i,\ \exists y\in Y_j,\ x\equiv y\bmod p^a\},\\
 \delta_{ijpa}&=\dim_{\mathbf F_p} L_{ijpa}-g_{ij},\qquad
 \lambda_{ijpa}=\alpha_i\beta_j w_p .
 \end{split}
\]
These are spaces of common lifts, with ordinary intersection modulo \(p\) at \(a=1\). Using all depths is a refinement available here from integer divisibility. The challenge tests a single depth function in (1).

**Exact volume bound.** For brevity fix \(X_i=P,\ Y_j=Q\). Set \(I=[\operatorname{sat}(P+Q):P+Q]\). Then
\[
 0\le\delta_{ijpa},\qquad
 \prod_p p^{\sum_{a=1}^{A_p}\delta_{ijpa}}\mid I,\qquad
 I^2\le V_P^2 V_Q^2. \tag{4}
\]
To see the first two claims, diagonalize \([B_P,-B_Q]\) by unimodular operations. Successive Euclidean row and column division suffice. A nonzero remainder decreases the absolute pivot, and a cleared pivot leaves a smaller problem. There are \(g_{ij}\) zero domain directions. Each nonzero diagonal entry \(z\) contributes one extra direction to the reduced kernel of the congruence precisely when \(p^a\mid z\). The map from these reduced kernel directions to \(x\bmod p\) is injective since both basis matrices are injective modulo \(p\) by saturation. The product of the absolute nonzero entries is \(I\).

For the last claim, use a basis of \(P\cap Q\), extended separately to bases of \(P,Q\). Such extensions exist since the intersection is saturated in each, as follows by the same integer diagonalization. Concatenating the extensions with one copy of the common basis gives a basis of \(P+Q\). Project the extra vectors orthogonally away from the common span. The volume of the combined projected lists is at most the product of their volumes by successive orthogonal projection. Hence
\[
 V_P V_Q\ge V_{P\cap Q} V_{P+Q}
   = V_{P\cap Q} I\, V_{\operatorname{sat}(P+Q)}\ge I,
\]
since positive integral Gram determinants are at least one. Raising (4) to common denominators gives, without evaluating any logarithm,
\[
 \Delta=\sum_{ijpa}\lambda_{ijpa}\delta_{ijpa}\ \le H. \tag{5}
\]

**Rank consequence.** Let \(T\) be any integral bilinear table with outputs in \(\mathbf Z^N\). Write \(d_p\) for its output flattening rank modulo \(p\). In a decomposition into \(r\) integral simple tensors, charge term \(\nu\) at event \(ijpa\) if its reduced output image is not contained in \(L_{ijpa}\). Equivalently, a reduced output column \(v\) fails the shear test \((z,x)\mapsto(z,x+zv)\) on \(\mathbf F_p\oplus L_{ijpa}\). A term vanishing modulo \(p\) incurs no charge there. Let \(b\) bound the sum of charged weights \(\lambda\) for each term. Put
\[
 D=\sum_{ijpa}\lambda_{ijpa}(d_p-g_{ij})_+ .
\]
At any event all uncharged columns together span at most \(g_{ij}+\delta_{ijpa}\) dimensions. Each charged term adds at most one. Subtract \(g_{ij}\), take the positive part, weight, and sum over events. This proves
\[
 \boxed{D\le\Delta+r b\le H+r b,\qquad
 m^2 H^2\le s^2 U\ \Longrightarrow\ m^2(D-r b)_+^2\le s^2 U.} \tag{6}
\]
Here \(s,m,U>0\) and \(b\ge0\). The combined height allowance uses the sum of the two individual scale constants at common \(m,U\). For \(b=0\) a strict violation is impossible at any length. For \(b>0\) the obstruction yields a lower bound on the minimum length subject to this per-term budget. The Lean `Height.weighted_height_rank` applies to the arithmetic summation and squared comparison after clearing denominators, using the local **matrix** ranks. The lattice volume argument is outside that formalization.

Ordinary rank can stay fixed while this constrained length changes. Even with \(H=0\), coordinate flags admit arbitrary input tables when there is no term condition. A zero table has rank zero, a diagonal table on \(d\) coordinates has rank \(d\), and both use the same flags.

## 4. Sharp witnesses and exact results

**N1 certificates.** Let \(q\ge1\), take the prime 2 and \(q\) distinct odd primes, depth one and weight one at each. In \(\mathbf Z^{2d}\) use paired coordinates \(e_i,f_i\) and set \(z_i=e_i+f_i\). Fix \(0\le h\le d\). Use one step of width one in each flag,
\[
 X=\operatorname{span}_{\mathbf Z}\{\mathbf1_{i\le h} e_i-f_i\},
 \qquad Y=\operatorname{span}_{\mathbf Z}\{e_i+\mathbf1_{i\le h} f_i\},
 \qquad T(x,y)=\sum_{i=1}^d z_i x_i y_i .
\]
The two lattices are orthogonal and related by a signed coordinate permutation. Each contributes \(h/2\) height. For every \(k\ge1\) take the \(k\)-th Kronecker powers of both flags and \(T\). The ordinary rank over every field is \(d^k\), since the column at each diagonal input pair has a distinct unit coordinate. Each factor of a powered basis column contributes 2 to its squared norm if tilted, otherwise 1, and supports of distinct columns are disjoint. Thus
\[
 H=k h d^{k-1},\qquad \Delta=h^k,\qquad D=(q+1)d^k,\qquad
 \boxed{R_{b=1}(T^{\otimes k})=(q+1)d^k-h^k.} \tag{7}
\]
Indeed over odd places the two spaces have zero intersection, as they are orthogonal with invertible Gram matrices. Modulo 2 the spans meet in the \(h^k\) directions indexed only by tilted coordinates. This proves the lower bound by (6).

For each powered output column use the set \(P\) of odd places and add 2 if its index has any untilted coordinate. Write \(M=\prod_{p\in P} p\). For each \(p\) take the integer \(c_p=(M/p)((M/p)^{-1}\bmod p)\). Subtract \(\sum c_p-1\), a multiple of \(M\), from just the first coefficient. The resulting integers sum to one. Multiplying the diagonal term by these coefficients splits it into \(|P|\) terms each charged only at one prime. This proves equality over the integers. At \(k=1\) the height bound itself is sharp for every \(h\), with \(T\) fixed. For \(k>1\) the gap \(k h d^{k-1}-h^k\) shows the loss from using only the Gram bound. For instance \(d=q=2,h=1\) gives lengths 5 and 11 at \(k=1,2\). Even the constrained rank in this example does not obey a multiplicativity identity.

The two extra tests have genuine cross-level or higher-depth intersections.

* `three_steps` uses \(d=q=3,h=1,k=1\) and the first \(3,2,1\) columns in turn with widths \(1/2,1/3,1/6\). Every pair has the same single common direction modulo 2. The weighted \(H=\Delta=1\) and \(D=12\) give length 11.
* `common_lift` uses \(z=(1,1,1,1,0),\,e=e_5,\ X=\langle z,e\rangle,\ Y=z^\perp\cap\mathbf Z^5\). Here \(g=1,\ I=4,\ H=2\). The common lift includes \(z\bmod2\) at depths 1 and 2 since \(z-4e_4\in Y\). It disappears at depth 3 by (4). Use only depths 1,2 at 2 and depth 1 at 3,5,7. The two diagonal output columns \(56z+e,15z+e\) have minor 41 on rows \(1,5\). Splitting the first into \(35z+e\) and \(21z\) gives three terms, each charged once. Thus \(D=5,\Delta=2,R_{b=1}=3\). The ordinary two-term decomposition fails the budget.

All 26 cases appear here. Each list of lengths is ordered by \(h=0,\ldots,d\). The first four values of \(q\) use initial segments of \(3,5,7,11\), together with 2.

| \(d,q\) | \(k\) | minor order and ordinary rank | exact constrained lengths | \(H\) |
|---|---:|---:|---|---:|
| 1,1 | 1 | 1 | 2, 1 | \(h\) |
| 2,2 | 1 | 2 | 6, 5, 4 | \(h\) |
| 2,2 | 2 | 4 | 12, 11, 8 | \(4h\) |
| 2,2 | 3 | 8 | 24, 23, 16 | \(12h\) |
| 3,3 | 1 | 3 | 12, 11, 10, 9 | \(h\) |
| 3,3 | 2 | 9 | 36, 35, 32, 27 | \(6h\) |
| 4,4 | 1 | 4 | 20, 19, 18, 17, 16 | \(h\) |
| three steps | 1 | 3 | 11 | 1 |
| common lift | 1 | 2 | 3 | 2 |

**Replay.** [verify_shtuka_tensor_height_exact.py](verify_shtuka_tensor_height_exact.py) lines 82–163 check saturation, Gram volumes and integral diagonalization. Lines 168–260 calculate local minors, common lifts, charges and the squared bound, with \(m=3,s=1,U=\max(1,9H^2)\). Lines 262–304 construct the examples. Lines 305–370 check 16 common charts and eight covector frames. The four zero-increment boundary cases \((p,n,t,u)\) yield \((\rho(\mathrm{id}),\rho(D),\text{allowance})\) as follows.

| parameters | exponents | exact triple |
|---|---|---|
| 2,4,2,1 | 1,2 | 5,2,3 |
| 3,3,1,1 | 0,2 | 3,1,2 |
| 2,7,4,2 | 1,3,0 | 16,8,8 |
| 5,8,5,2 | 2,1,4 | 22,10,12 |

The other four use the full module. In both sets \(B\) is cyclic shift. The first two parameter choices also get direct cardinality enumeration. The verifier reads [shtuka_height.json](certificates/shtuka_height.json), multiplies the 96 finite-field minors and the 16 rational diagonal minors by their supplied inverses, compares a fresh arithmetic reconstruction, and executes 22 mutation tests (lines 398 onward). Indices in JSON are zero based. An atom `[i,c]` denotes \(c x_i y_i\) and an event `[p,a,l,bad]` lists a prime, depth, lift-space dimension and charged atom indices. The numerical checks use only integers, rational arithmetic and modular operations. N1 concerns these quantitative certificates, with no literature-priority claim or extension to unrestricted CP rank.
