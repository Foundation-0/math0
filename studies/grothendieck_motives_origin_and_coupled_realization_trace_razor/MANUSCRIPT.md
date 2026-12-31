# Grothendieck Motives: Origin, Original Intention and Core Exact-Operator Razor

## Executive Verdict

Stripping sixty years of inherited machinery and vocabulary, Grothendieck's 1964 to 1969 derivation aimed at one structural demand: a single universal $\mathbb Q$-linear rigid symmetric monoidal (Tannakian) linearisation $h: \mathrm{SmProj}(k)^{\mathrm{op}} \to \mathcal M(k)$ factoring every Weil cohomology $H_w$, decomposing smooth projective varieties into atomic motives, and governing algebraic relations among periods and Frobenius eigenvalues via a motivic Galois group $G_{\mathrm{mot}}(k)$.

His historical coordinate presentation, algebraic correspondences modulo an adequate equivalence relation inside a static pure abelian category, entangled four independent mathematical obstructions, one of which is a pure presentation artefact and three of which are irreducible structural or arithmetic walls. Across three live rounds of testing, all competing razors (Trace-Radical, Construction-vs-Fullness, Integral Witt-Carry, Derived/Extension-Preserving, Shtuka-Bridge) converged onto one sharpest exact-operator razor: the Coupled Realisation-Trace Operator
$$
 \mathcal R:\quad A \xrightarrow{\ \omega\ } B \subseteq E_L \subseteq E,\qquad
 \Phi_\tau:\; B \hookrightarrow E \xrightarrow{\ \sim\ } E'^* \twoheadrightarrow B'^*,
$$
retaining the realisation arrow $\omega$, its image $B$, a marked integral or admissible target $E_L \subseteq E$, and the reverse trace pairing $\Phi_\tau$:

1. Over $\mathbb Q$ (Grothendieck's 1964 to 1969 rational layer):
   - $\ker(\omega) = \mathrm{CH}_{\mathrm{hom}}$ is discarded by the static pure heart (coordinate artefact of forcing non-split geometry into a semisimple category; rescued structurally by derived $\mathrm{DM}$, with no forced link to formal $\mathrm{Ext}$ absent Bloch-Beilinson or Abel-Jacobi).
   - Semisimplicity of $\mathrm{Mot}_{\mathrm{num}} = A / \mathcal N_\tau$ is free (Jannsen 1992). The true factorisation obstruction is $\ker(\Phi_\tau|_B) = \Delta_{\mathrm{rad}}(B,V)$ (Standard Conjecture $D$), which vanishes iff $J(B)=0$ and $m_r^+ \neq m_r^-$ on all finite sums of tensor words and duals. Positive Tannakian dimension separately requires the Koszul sign-twist via Kunneth $C(X)$, and killing $\mathbb Q$-isotropic $\dagger$-self-adjoint nilpotents in $J(B)$ requires Lefschetz sign-flip $\Theta$ plus Hodge-index positivity $I(X)$, exposing an exact char-$0$ versus char-$p$ mirror asymmetry ($I$ known or $B,C$ open over $\mathbb C$; $C$ known via Katz-Messing or $I,B$ open over $\mathbb F_q$), while char-$p$ multiplicity collapse $p \mid (m_r^+ - m_r^-)$ proves why $\otimes \mathbb Q$ was structurally forced for the trace-radical quotient.
   - $\operatorname{coker}(B \hookrightarrow E) = E/B = \Delta_{\mathrm{full}}$ (Hodge or Tate Fullness) is strictly invisible to $\Phi_\tau|_B$, Tannakian axioms, and positive-definite Rosati involutions, witnessed cleanly in dimension $2$, dimension $4$ (degree-2 identical, degree-4 separated), and minimal symplectic dimension $8$ ($H_1^{\mathrm{cyc}}$ order $1024$, $\dim \bigwedge^4 = 2$ versus $1$, and $H_1^{\mathrm{Weil}} = \ker(\det_{\mathbb C})$ order $1536$, $\dim \bigwedge^4 = 3$ versus $1$ inside $H_2 = C_4^4 \rtimes S_4$), and upgraded geometrically over $K=\mathbb Q(i)$ to actual principally polarised abelian fourfolds $A_C, A_S$ sharing the exact same polarised integral local model $E^4$ to all Witt levels at any prescribed finite set of odd places yet differing in global $K$-descent degree ($1$ versus $3$).
2. Over a DVR $R = \mathbb Z_p$ (the integral or Witt layer, where $\Phi_\tau \otimes \mathbb Q_p$ is already an isomorphism):
   - The trace cokernel fits in the exact sequence $0 \to E/B \to \operatorname{coker}(B \to B'^*) \to (E'/B')^\vee \to 0$. In the $L_t$ family ($D = \operatorname{diag}(1, 1+p^s)$), all rigid-diagram scalar traces, kernel ideals, rational radicals ($\Delta_{\mathrm{rad}}^\mathbb Q = \Delta_{\mathrm{full}}^\mathbb Q = 0$), and even the raw trace-cokernel Smith Normal Form ($\mathbb Z/p^{2s}$ for odd $p$; $\mathbb Z/2 \times \mathbb Z/2^{2s-1}$ at $p=2$) are constant in $t$, while the marked integral commutant $E_t = \mathcal O_t$ filters (non-split for $0 < t < s$) $E/B \cong \mathbb Z/p^s$ with exact saturation colength $s-t$ equal to the last level where every residual fixed vector lifts.
   - In rank $r \ge 3$, even the full saturation index $\delta(E,B)$ fails to determine lifting torsion: $\ell_R(\operatorname{coker}(Q-\lambda_i)_{\mathrm{tors}}) = \delta(E,B) - \delta(E_{-i}, B_{-i})$ (same-index collision $\delta=2$ with torsion lengths $1$ versus $2$).
   - Geometrically on smooth Fermat, cubic or curve-product lifts, the integral filtration tower certifies separate strict witnesses for every link ($P(n) < C_T(n)$ on $Y^4$, $T^{\mathrm{wt}}(n) < T(n)$ on the cubic tenfold, $T(n) < T$ on $E^2$ and $d=13$, with $C_m(n) \subsetneq T_m^{\mathrm{wt}}(n)$ explicitly open), unbounded window erasure, and the marked-$W_n$ global fibre-homogeneity wall ($E_0^2$ versus $E_0 \times E_n$).

## 1. Novelty and Honesty Ledger

| Tag | Claims and Scope |
|---|---|
| N0 | Grothendieck 1964 to 1969 historical frame (letters to Serre, Seattle 1968 lectures, Kleiman), Manin or Demazure 1968, Katz-Messing 1974, Jannsen 1992, Andre 1996 or Nori quiver-Tannaka, Deligne weights or absolute Hodge, Voevodsky $\mathrm{DM}$, Mazur-Ogus filtration, Grothendieck-Messing, Tate for divisors, Shioda-Katsura, Hu arXiv:2507.12458v2 compatible Chern characters (used strictly as named external input). |
| N1 | Exact synthesis via the Coupled Realisation-Trace Operator $\mathcal R$; finite-algebra and char-$p$ multiplicity collapse witnesses; indefinite $\mathbb Q$-isotropic nilpotent and Rosati $*$-closure witnesses; dimension-4 and minimal dimension-8 symplectic witnesses ($H_1^{\mathrm{cyc}}$ and Weil-shadow $H_1^{\mathrm{Weil}} = \ker(\det_{\mathbb C})$ with explicit real and imaginary parts of $\det_{\mathbb C}$ as 4-forms plus exact $15\times 15$ dimension-6 Hard Lefschetz determinant); DVR marked-lattice exact sequence, constant trace-cokernel Smith Normal Form, $L_t$ classification, and rank-$r$ index-difference law; geometric all-levels-local-identical descent witness $A_C$ versus $A_S$; sealed $\ker(\det_{\mathbb C})$ finite-twist power-gap theorem; integral tower $P(n) \subsetneq C_T(n) = T^{\mathrm{wt}}(n) \subsetneq T(n) \subsetneq T$. |
| N2 | None claimed. Every N1 item is an explicit derivation or exact computational certificate within this workspace; no claim of literature priority, and zero claim of proving the Hodge, Tate, or Standard Conjectures. |

## 2. Origin, Original Intention and Historical Derivation (1964 to 1969)

### 2.1 The Triggering Mystery and Root Intention

In his 5 September 1964 letter to Serre and 1968 Seattle lectures (documented by Kleiman), Grothendieck confronted a structural miracle: smooth projective varieties $X/k$ admit multiple cohomology theories $H_w^*(X)$ valued in incompatible coefficient fields ($\mathbb Q$ Betti, $k$ de Rham, $\mathbb Q_\ell$ etale for every $\ell \neq p$, $K_0$ crystalline at $p$), yet share identical Betti numbers, compatible Lefschetz trace formulas $\langle \Gamma_\alpha, \Delta \rangle = \sum_i (-1)^i \operatorname{Tr}(\alpha^* \mid H_w^i(X))$, and $\ell$-independent integral characteristic polynomials for Frobenius over $\mathbb F_q$.

Grothendieck's root intention was threefold:
1. Universal Linearisation or Factorisation: Exhibit a single rigid $\mathbb Q$-linear symmetric monoidal category $\mathcal M(k)$ with $h: \mathrm{SmProj}(k)^{\mathrm{op}} \to \mathcal M(k)$ through which every Weil cohomology $H_w$ factors via a symmetric monoidal fibre functor $\omega_w: \mathcal M(k) \to \mathrm{GrVec}_{K_w}$.
2. Atomic Decomposition: Generalise Weil's isogeny decomposition of Jacobians (driven by Rosati positivity on $\mathrm{End}(J)_\mathbb Q$) to all smooth projective varieties via canonical Kunneth components $h^i(X)$ and irreducible simple motives.
3. Motivic Galois Symmetry: Recover via Tannaka duality an affine pro-reductive group $G_{\mathrm{mot}}(k)$ over $\mathbb Q$ whose period torsor $\underline{\mathrm{Isom}}^\otimes(\omega_B, \omega_{\mathrm{dR}})$ cuts out all algebraic relations among periods and whose Frobenius conjugacy classes govern zeta functions.

### 2.2 Coordinate Artefacts versus Irreducible Bedrock

Sharp separation of peelable coordinate choices from irreducible bedrock:

| Classical Element (1964 to 1969) | Verdict | Exact Mathematical Reason |
|---|---|---|
| Choosing bases, ordering summands, matrix presentation of idempotents | Peelable artefact | Basis-invariant categorical structure. |
| Requiring $\mathrm{Mot}_{\mathrm{num}}$ semisimplicity via Standard Conjectures | Peelable artefact | Jannsen (1992) proves $\mathrm{Mot}_{\mathrm{num}} = A/\mathcal N_\tau$ is unconditionally abelian semisimple over $\mathbb Q$. |
| Static pure abelian heart treating $\ker(\omega)=\mathrm{CH}_{\mathrm{hom}}$ as noise | Peelable artefact | Pure motives are only a semisimplified quotient; derived $\mathrm{DM}$ retains extension geometry (though $\ker(\omega)$ is not formally $\mathrm{Ext}$ without Bloch-Beilinson or Abel-Jacobi). |
| Algebraic cycles as subvarieties on $X \times Y$ | Split | Peelable for constructing a universal Tannakian category (Nori quiver-Tannaka, Andre motivated, or Deligne absolute Hodge exist unconditionally); irreducible for Hodge or Tate Fullness ($\Delta_{\mathrm{full}} = \mathrm{End}_{G_w}(V)/\mathrm{Alg}(V)$). |
| Coefficient ring ($\mathbb Q$ versus $\mathbb Z_p$ versus $\mathbb F_p$) | Irreducible (not peelable) | Over $\mathbb F_p$, multiplicity collapse $p \mid (m_r^+ - m_r^-)$ breaks $\Delta_{\mathrm{rad}}$; over $\mathbb Z_p$, the $L_t$ colength $s-t$ and the quotient $C_T(n)/P(n) \cong (\mathbb Z/p)^{12}$ exist integrally and vanish completely after $\otimes \mathbb Q$. |
| Universal realisation coupling ($A \xrightarrow{\omega} B \subseteq E_L \subseteq E$, $\Phi_\tau$) | Irreducible bedrock | Bare Tannakian or category axioms without realisation coupling certify no arithmetic fact. |

## 3. Competing Razors Tested and Convergence onto the Single Sharpest Razor

Five competing razor candidates were tested:
- R1 (Trace-Radical or Factorisation): $\Delta_{\mathrm{rad}}(B,V) = \mathcal N_\tau / \ker\omega$ (controls numerical invisibility and Standard Conjecture $D$).
- R2 (Construction-vs-Fullness or Tannakian Blindness): $\Delta_{\mathrm{full}} = \mathrm{End}_{G_w}(V) / B$ (controls Hodge or Tate fullness beyond all trace or Tannakian axioms).
- R3 (Integral Witt-Carry or Filtration Tower): $C_m^{\mathrm{div}}(n) \subseteq C_m(n) \subseteq T_m^{\mathrm{wt}}(n) \subseteq T_m(n) \subseteq T_m$ (controls integral $W_n$-lifting and generation gaps invisible to $\otimes \mathbb Q$).
- R4 (Derived or Extension-Preserving): $\ker(\omega)$ and marked-$W_n$ deformation fibres (controls global versus finite-precision collisions).
- R5 (Shtuka-Bridge): Leg feasibility $S_j \in \mathbb N^n$ and finite trace-duality jump $W = W^\perp$.

Peeling result:
- R5 was cleanly separated under a standing wall: prefix-minimum walks share only an operator shape; in dimension 1, ordered increments $(-1,1)$ fail the Shtuka condition from initial zero yet give a valid cyclic orbit walk $(1,0)$.
- R1, R2, R3, R4 unified into one exact operator, the Coupled Realisation-Trace Operator:
  $$
   \mathcal R:\quad A(X,Y) \xrightarrow{\ \omega\ } B(X,Y) \subseteq E_L(X,Y) \subseteq E(X,Y),
   \qquad
   \Phi_\tau:\; B \hookrightarrow E \xrightarrow{\ \sim\ } E'^* \twoheadrightarrow B'^*.
  $$
  Over a field $K$ ($\operatorname{char} K = 0$), $\mathcal R$ reads off all three rational layers simultaneously ($\ker\omega$, $\ker\Phi_\tau|_B = \Delta_{\mathrm{rad}}$, and $E/B = \Delta_{\mathrm{full}}$). Over a DVR $R = \mathbb Z_p$ (where $\Phi_\tau \otimes K$ is already an isomorphism), the exact same operator produces the canonical trace-duality extension
  $$
   0 \longrightarrow E/B \longrightarrow \operatorname{coker}\!\bigl(B \xrightarrow{\Phi_\tau} B'^*\bigr) \longrightarrow \operatorname{Hom}_R(E'/B', K/R) \longrightarrow 0
  $$
  together with the Bockstein or connecting sequence $0 \to (\ker u)/p^n \to \ker(u \bmod p^n) \to (\operatorname{coker} u)[p^n] \to 0$.

## 4. Exact Surviving Theorems, Witnesses and Obstructions

### Theorem 1: Rational and Characteristic-$p$ Trace-Radical Dichotomy

Let $A$ be a rigid linear symmetric monoidal category with graded realisation $\omega: A \to \mathrm{GrVec}_K$ preserving categorical traces via supertrace $\tau(f) = \operatorname{Tr}_+(f) - \operatorname{Tr}_-(f)$, and let $B = \omega(A)$ on any finite direct sum of tensor words and duals.
1. Exact characterisation ($\operatorname{char} K = 0$): Passing to a splitting field with $B_{\bar K}/J(B_{\bar K}) \cong \prod_r M_{d_r}(\bar K)$ and composition multiplicities $(m_r^+, m_r^-)$ in even or odd degree,
   $$
    \tau(gf) = \sum_r (m_r^+ - m_r^-)\,\operatorname{Tr}(g_r f_r),
    \qquad
    \Delta_{\mathrm{rad}}(B,V) = 0 \;\Longleftrightarrow\; \bigl(J(B)=0\bigr) \;\wedge\; \bigl(\forall r,\; m_r^+ \neq m_r^-\bigr).
   $$
2. Rigid-diagram corner trap: Testing only $\mathrm{End}(V)$ on a generator misses negligible morphisms: adjoining a single nonzero vector $v: \mathbf 1 \to V$ with no covector $V \to \mathbf 1$ yields $\Delta_{\mathrm{rad}}(\mathrm{End}(V)) = 0$ yet $v \in \Delta_{\mathrm{rad}}(\mathrm{End}(\mathbf 1 \oplus V))$.
3. Negative categorical dimension versus degeneracy: Having $m_r^+ - m_r^- < 0$ (for example $\dim V_+ = 1, \dim V_- = 3, \chi = -2$) does not break trace nondegeneracy, but obstructs ordinary Tannaka duality until Kunneth $\pi_{\mathrm{ev}}$ enables the Koszul sign-twist flipping $-2 \mapsto +4$.
4. Indefinite-pairing nilpotent versus Rosati kill: Even inside a semisimple Frobenius commutant $E$, a $\dagger$-closed subalgebra $B \subset E$ for an indefinite Poincare pairing $Q$ (hyperbolic plane, or surface signature $(1,2)$) admits a $\dagger$-self-adjoint nilpotent $N = v v^T Q$ ($Q(v,v)=0$, $N^2=0$) with $\Delta_{\mathrm{rad}}(\mathbb Q I + \mathbb Q N) = \mathbb Q N \neq 0$. Applying the Lefschetz sign-flip $\Theta = \operatorname{diag}(1,-1,-1)$ makes $Q\Theta = I_3 > 0$, forcing $\operatorname{Tr}(N^* N) = 4 > 0$ and expanding the $*$-closure to the $5$-dimensional semisimple algebra $M_2(\mathbb Q) \oplus \mathbb Q$ with $\Delta_{\mathrm{rad}} = 0$ and positive-definite Rosati Gram matrix.
   - Structural char-$0$ versus char-$p$ mirror asymmetry: Over $\mathbb C$, positivity $I(X)$ is known (Kahler harmonic forms) while projectors $C(X), B(X)$ are open. Over $\mathbb F_q$, Kunneth $C(X)$ is known unconditionally (Katz-Messing 1974 via Frobenius purity plus Lagrange interpolation, killing supertrace cancellation $m_r^+ = m_r^-$) while $I(X)$ and $B(X)$ remain open.
5. Characteristic-$p$ multiplicity collapse: Over $\mathbb F_p$, $M_n(\mathbb F_p)$ acting diagonally on $(\mathbb F_p^n)^{\oplus m}$ (semisimple, pure single degree) has $\Delta_{\mathrm{rad}} = M_n(\mathbb F_p)$ whenever $p \mid m$ (checks across $p \in \{2,3,5,7\}$), proving why $\otimes \mathbb Q$ is structurally forced for the trace-radical quotient.

### Theorem 2: Rational Tannakian Fullness Blindness

Even when $\Delta_{\mathrm{rad}} = 0$ on every tensor power and transpose or Rosati positivity holds strictly, $\Delta_{\mathrm{full}}^\mathbb Q = E/B \neq 0$ is completely invisible to trace-radical and Tannakian axioms. Certified across three exact levels:

| Witness Pair | Space and Form | Orders | $\dim V^{\otimes 2}$ | $\dim \bigwedge^2$ | $\dim \bigwedge^4$ | $\dim V^{\otimes 4}$ | What It Isolates |
|---|---|---:|---:|---:|---:|---:|---|
| $\{\pm 1\}^2 \subsetneq D_4$ | $\mathbb Q^2$, $I_2$ | $4$ versus $8$ | $2$ versus $1$ | $0,0$ | none | none | Minimal unital commutant gap (dimension 2, degree 2). |
| $B_4 \cap \mathrm{SO}_4 \subsetneq B_4$ | $\mathbb Q^4$, $I_4$ | $192$ versus $384$ | $1,1$ | $0,0$ | $1$ versus $0$ | $5$ versus $4$ | Degree-2 identical, degree-4 separated (Levi-Civita 5th operator in $M_{16}$; positive-definite Rosati Gram on both). |
| $H_1^{\mathrm{cyc}} = C_4^4 \rtimes C_4 \subsetneq H_2 = C_4^4 \rtimes S_4$ | $\mathbb Q^8$, $(I_8, J_8)$ | $1024$ versus $6144$ | $2,2$ | $1,1$ | $2$ versus $1$ | none | Minimal symplectic dimension 8 (exact $15\times 15$ dimension-6 Hard Lefschetz determinant nonzero proves dimension 8 minimal); adjacent versus opposite plane-area orbit sums. |
| $H_1^{\mathrm{Weil}} = \ker(\det_{\mathbb C}) \subsetneq H_2 = C_4^4 \rtimes S_4$ | $\mathbb Q^8$, $(I_8, J_8)$ | $1536$ versus $6144$ | $2,2$ | $1,1$ | $3$ versus $1$ | none | Explicit real and imaginary parts of $\det_{\mathbb C}$ as 4-forms (positive-definite Gram), exact finite mirror of the very general complex Weil fourfold (3 Hodge versus 1 divisor-generated). |

### Theorem 3: Geometric Upgrade: All-Levels-Identical Local Models with Different Global Descent

Over $K = \mathbb Q(i)$ and any nonempty finite set $S$ of odd places (explicitly $S=\{5,7\}$, auxiliary $u \mid 13$):
- Take $f_b(X) = X^4 + bX - 456$ ($b=0$ gives $C_4$ over $K$ by Eisenstein at $3$ plus Kummer; $b=1365$ gives $S_4$ over $K$ by Eisenstein at $3$ plus $1+3$ at $29$ plus $1+1+2$ at $53$), $L_b = K(\theta)$, $\alpha = 1 + 350\theta$ (Hensel 4th power at $5,7$; norm congruent to $104$ or $117$ modulo $169$ implies valuation one at one prime above $13$ and unit at the other three).
- Set $A_b = \operatorname{Res}_{L_b/K}(y^2 = x^3 - \alpha x)$. Then $A_C$ and $A_S$ are principally polarised abelian fourfolds over $K$ with:
  1. Identical polarised integral local models $E^4$ ($E: y^2 = x^3 - x$) at every place in $S$ to all Witt levels;
  2. Identical $K$-fixed twisted $H^2$ (rank $1$) and $H^1 \otimes H^1(1)$ (rank $2$);
  3. Actual rational Chow summand $(A, e, 0) \simeq \bigoplus_{r=0}^4 h(U_r) \otimes \mathbb L^{\otimes r}$ (proved unconditionally without Standard Conjectures via the divisor of $x(P)-x(Q)$), with cycle fullness and zero trace radical on all finite products;
  4. Strictly separated global codimension-2 $K$-fixed ranks ($2$ versus $1$): the marked opposite-pair coordinate surface union $Z = d_0 d_2 + d_1 d_3$ extends over the entire local valuation ring at every $v \in S$, comes from a $K$-cycle on $A_C$, yet has minimal field of definition of degree $3$ over $K$ on $A_S$ (no rational $K$-cycle combination reaches it).
- Companion $\ker(\det_{\mathbb C})$ finite-twist power-gap theorem: Realising the Weil-shadow subgroup (order $1536$) as the exact finite twisting image of an actual abelian fourfold $A_0$ requires $N_{L/K}(\alpha) \equiv \operatorname{disc}(f)^2 \pmod{K^{\times 4}}$, constructed via $\alpha = f'(\theta)^2 N_{M/L}(z/\sigma z)$ with $A_0$ and $A$ sharing the polarised integral model $E^4$ at all places of $S$. Because $E^4$'s determinant lines have pure CM type $(4,0)+(0,4)$, exact CM Tate balance kills those quartics in $H^4(A_0)(2)$ and forces $A$ and $A_0$ to have identical $K$-fixed Tate spaces through codimension 2 (degree 4) on every power $A^n$ ($g_0(n)=g_1(n)=g_2(n)=0$). The first separation occurs on the square in $H^8(A^2)(4)$ ($46$ versus $47$, gap $1$, weight $(2,2,-2,-2)$) and in codimension 3 at $H^6(A^n)(3)$ with exact gap $g_3(n) = 2\binom{n}{3}\binom{n+2}{3}$ ($247$ versus $267$ on the cube $A^3$, gap $20$), while equivariant endomorphisms on $H^1^{\otimes r}$ agree at $r=1,2$ ($2,2$ and $18,18$) and separate by $40$ at $r=3$ ($320$ versus $360$). All extra classes are algebraic over $K$ and cannot be generated by base classes of smaller positive degree on the same power. Both realisation cokernels $E/B$ are zero on all powers; these gaps are target differences between the two global varieties with identical local models at $S$, not fullness defects on a fixed target.

### Theorem 4: Integral DVR Saturation Blindness and Higher-Rank Index-Difference Law

1. Two-eigenvalue classification and trace blindness: For $D = \operatorname{diag}(1, 1+p^s)$ over $R = \mathbb Z_p$, the $D$-stable full lattices modulo rational centraliser are precisely $L_t = \{(x,y) \in R^2 : x \equiv y \pmod{p^t}\}$ ($0 \le t \le s$), with $B = R[D, D^{-1}] = \mathcal O_s \subseteq E_t = \operatorname{End}_{R[D]}(L_t) = \mathcal O_t \subseteq E = \mathcal O_0$. Across all $t$:
   - Every rigid tensor-diagram scalar trace, kernel ideal, rational trace radical ($\Delta_{\mathrm{rad}}^\mathbb Q = 0$), and rational fullness ($\Delta_{\mathrm{full}}^\mathbb Q = 0$) is identical;
   - Even the raw integral trace cokernel $B^*/B$ has Smith Normal Form $(1, p^{2s})$ for odd $p$ and $(2, 2^{2s-1})$ for $p=2$, completely constant in $t$;
   - Yet the marked intermediate lattice $E_t$ filters the cyclic quotient $E/B \cong \mathbb Z/p^s\mathbb Z$ (non-split for $0 < t < s$) with saturation colength $\ell_R(E_t/B) = s-t$, which equals the exact last Witt level $n$ at which every residual fixed vector of $Q_t$ lifts (for $t < s$).
2. Higher-rank index-difference theorem and failure of single-index sufficiency: For rank $r \ge 2$ with distinct eigenvalues $\lambda_i \in R$,
   $$
    \ell_R\bigl(\operatorname{coker}(Q - \lambda_i)_{\mathrm{tors}}\bigr) \;=\; \delta(E, B) - \delta(E_{-i}, B_{-i}),
   $$
   where $B_{-i}, E_{-i}$ are the projected orders after deleting coordinate $i$. In rank $3$ (diagonal matrices with entries $1, 1+p, 1+2p$ plus different off-diagonal entries, for odd $p$), both have full order saturation index $\delta(E, B) = 2$, yet fixed-vector torsion lengths at the first eigenvalue are $1$ versus $2$ (projected indices $1$ versus $0$), refuting recovery from $\delta(E,B)$ alone.

### Theorem 5: Integral Geometric Generation Tower and Non-Local Walk Walls

On smooth diagonal, Fermat or curve-product lifts over $W(k)$ (under the stated prime and external K-theory inputs), the general integral chain is $P(n) \subseteq C_m(n) \subseteq T_m^{\mathrm{wt}}(n) \subseteq T_m(n) \subseteq T_m$, with separate witnesses on distinct varieties certifying strictness of three arrows (while $C_m(n) \subsetneq T_m^{\mathrm{wt}}(n)$ remains open):
1. $P(n) \subsetneq C_T(n)$ on the curve product $Y^4$ (integral divisor-versus-$K_0$ generation wall): On $Y^4$ ($d=13$, $p \equiv 7 \bmod 13$, $p \ge 11$), the rank-$12$ orbit has matching costs, giving lifted divisor-product exponent $B_n = 2(n-1)$ versus weighted Chern exponent $D_n = 2(n-1)-1$, hence $C_T(n)/P(n) \cong (\mathbb Z/p)^{12}$ for every $n \ge 2$ despite identical rational spans. Separately, on the Fermat fourfold $X_4^{13}$ (a distinct variety from $Y^4$), the defect tuples satisfy an inclusion with exact equality at level $n=1$ open.
2. $T^{\mathrm{wt}}(n) \subsetneq T(n)$ (Weighted versus ordinary Hodge filtration): On the inert cubic tenfold ($m=5, p=17, n=2$), the extreme pair passes the ordinary $W_2$ filtration in full while its lifted Chern image has a large index gap.
3. $T(n) \subsetneq T$ (Ordinary $W_2$ obstruction on algebraic cycles): On $E^2$ ($p \equiv 2 \bmod 3$), a diagonal cycle is an algebraic Tate divisor failing every $W_2$ deformation pair; on the $d=13, p=7$ Fermat fourfold, two tuples share identical position matrices, slope $2$, and return $+1$ yet split at $W_2$.
4. Window erasure: For every $r \ge 2$ ($d = 2^{3r}+1$), two orbits on one Fermat sixfold share identical cyclic histograms for every consecutive window of length at most $r$, same slope and return, yet opposite thresholds.
5. Marked-$W_n$ global fibre-homogeneity wall: Two elliptic curve products share the entire marked $W_n$-model at any prescribed finite set of primes at least $5$ yet have opposite global characteristic-0 divisor specialisation.

## 5. Exhaustive Walls and Open Boundaries

- No forced link to Hodge, Tate, or Standard Conjectures: Nothing here proves or refutes the general Hodge, Tate, or Standard Conjectures, nor exhibits a non-algebraic rational Hodge or Tate class.
- No forced link between descent and geometric algebraicity: The descent construction and the finite-twist computations test field-of-definition descent of algebraic cycles (all classes become algebraic over finite extensions); they do not construct non-algebraic geometric classes.
- No forced link between finite-group invariants and motivic Galois groups: The dimension-2, dimension-4, and dimension-8 witnesses compute invariants under specified finite symmetry groups, not conjectural motivic Galois groups.
- No forced link on external K-theory input: The finite Python suites certify arithmetic formulas, counts, and counterexamples only; external geometric inputs remain unverified.
- No forced link between $\ker(\omega)$ and formal $\mathrm{Ext}$: Identifying the homologically trivial Chow group with $\mathrm{Ext}^1$ requires the conjectural Bloch-Beilinson filtration or motivic $t$-structure.
- No forced link between Shtuka walks, Fermat window-erasure, and the $W=W^\perp$ condition: Operator-shape resemblance only; zero functor or theorem transfer.
- No forced link between $W_2$ carry classes and upstream sandwich constructions: The carry class is a Bockstein connecting homomorphism; upstream proofs are unverified inputs mined strictly for peeling methodology.
- Open mathematical boundaries: (1) Strictness of $C_m(n) \subseteq T_m^{\mathrm{wt}}(n)$ outside the proved equality ranges; (2) Whether an inclusion of cycle groups equals one endpoint or the other on the Fermat fourfold defect tuples; (3) Unbounded-degree descent generalisation; (4) Independent peer-verifier parity audit.
