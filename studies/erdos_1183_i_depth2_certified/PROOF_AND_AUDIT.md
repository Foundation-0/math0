# Erdős-Ulam 1183(i) depth-2 repaired proof and independent audit

**Ship the statements below with their hypotheses and the independent checker.** The finite minima and first strict separation survive. The submitted numerical ladder can be obtained for Budnitz's construction after repairing its proof. The abstract inequalities alone do not imply the advertised additive term, cutoff, or stopping price. The floor claim also needs a narrower meaning.

| Question | Finding |
|---|---|
| Product potential | Sharp for each fixed height under the abstract rate and growth constraints. The positive-rate infinite product is a supremum over heights. |
| Pure Proposition 11 | The additive constant is **4**. The smaller T0 additive term needs the first-crossing argument. Its coefficient of $K$ survives the cost and prefix steps. |
| T1a, T1b and T2 | Valid using the construction. At an expansion the **coefficient** of the potential in the payment can be zero. The potential itself can be positive. The band restriction applies to expanding vertices. |
| T3a, T3b, T3b-fin | The map omits the copy multiplicity and the support proof for the charges. The supplement supplies both. The mean allowance can even be $31/L$. |
| T4a, T4b, T4c | The general stopping inequality does not imply the proposed payment. Rebuild the reachable graph with a rescaled cost in its stopping test. Section 5 checks the root, every type of stop, continuation and settlement. |
| Scope | For a single admissible cutoff $L$ and $K=2^L+1$, the repaired bounds hold for **every ambient dimension**, including zero. A restriction on a charge index is different from a restriction on the dimension. |
| Floor | $3P-1$ is the sharp common-coefficient bound with zero terminal expense at fixed abstract cap. Its infimum as the cap tends to zero is 2. The construction permits **different** expansion and terminal payments and beats 2 even at the same $L,K$. |
| Finite result | For $n=29,30,31,32$, the pairs $(\mathrm{prk},f_{\rm rank})$ are **(34,18), (36,18), (37,19), (39,20)**. Dimension 29 is the first strict gap. The palindrome contains **30 letters**. |
| Growth | The dimension-32 ratio gives $13/11$. Sharing endpoints gives $19/16$. The earlier paired certificate already implies $9/7$. |

The additional bound in §6.3 is $C_*\le0.000000032+1.000000016K$ for the supplied profile. It keeps the original cutoff and separates the two payments.

The proof below uses the paper's supplied construction and probability estimates as inputs. It is a mathematical audit of the new deductions, with exact finite computations. It does not independently reconstruct the random tables or claim a new machine-checked formalization. No Lean process, GPU, network, push or PR was used.

## 1. Sources, conventions and quantifiers

I read all 75 lines of the submitted discovery map, all 1,433 lines of the submitted depth-2 program and all 545 lines of its results JSON. They remain unchanged. Jacob Budnitz's 20-page *A Linear Bound for Monochromatic Sublattices* (1 January 2027), supplied as a PDF, was readable. Page 3 makes the supplement part of the paper. An archived copy holds the identical PDF, TeX, guide and supplement, and its checksum list verified. In the source references below a module name abbreviates `Erdos1183/<name>.lean` in that archive. I inspected those references as text. The manuscript TeX lines 351-352, 1099-1105 and 1383 confirm the superscript in $2^L$, which is easy to lose in PDF extraction.

The prior study `studies/erdos1183_and_atc_spectral_obstruction/` in this repository, at commit `22a55205a465000bcb516978bee54a7aa0696eca`, identifies the earlier calculation. I read that study at that commit and reran its relevant A1 and A2 functions. Both passed. This identifies the prior calculation without making a claim about current remote merge status.

Letters index ranks $0,\ldots,n$. I use $N$ for the ambient finite construction, $m$ for the length parameter before taking a limit, $n$ for the final dimension, $s=n_v=1+\mathrm{wt}(Q_v)$ for a vertex length, and $j$ for a charge scale. The paper fixes its profile, parameters, hierarchy and initial stage, then a sufficiently large integer $L$, **then** any $N$. Its $K=2^L+1$ is fixed throughout the comparisons. The superscript $L$ makes the numerical value of the bound enormous. Comparisons of multipliers below use the same $L$.

For each $N$ the same word and nonnegative cost must serve every instance in that word. Only the graph and policy may depend on the instance. We derive real bounds $C_*=A+BK$ on the size divided by $n+1$. For the integer in Theorem 1 one can take $\lceil C_*\rceil$, or any larger integer. "Additive" below means $A$ in the multiplier, hence $A(n+1)$ in the size bound.

## 2. The flow inequalities and their exact range

### 2.1 Height, sinks and total payments

In pp. 9-10 let $A_{vu}\ge0$ be mean offspring counts. Row sums may exceed one. Use only positive edges in a finite DAG. Terminals have zero rows. Allow nonterminals with zero rows. Write $TF=\sum_v d_vF_v$ with $d_u=[u=o]+\sum_v d_vA_{vu}$. Topological recursion gives nonnegative visits and
$$
TF=F_o+T(AF).
$$
This also holds for signed functions. In particular $G+AB\le B$ implies $TG\le B_o$. Multiple parents and skipped levels cause no change. Vertices unreachable from the root have zero visit mass. No independence is used.

Let $H$ be the set of positive rows, $F_t$ the restriction to terminals, and $F^\circ$ the restriction to nonterminals, extended by zero elsewhere. Thus $\pi F=F_t+\rho F^\circ$. Suppose
$$
0\le\rho_v\le\tfrac12,\quad \rho_u\ge\alpha\rho_v\ (A_{vu}>0),\quad
F\ge0,\quad AF\le(1+\rho)F,\quad \rho_v\le R\ (v\in H).
$$
For $\alpha=4$, a single child forces $\rho_v\le1/8$. No such conclusion follows for a childless nonterminal. Put $d(v)$ equal to the maximum number of edges from $v$ to a sink, independent of the visit weights. A longest path of length $h\ge1$ has a last positive row after exactly $h-1$ steps. Hence $\rho_v\le r_{h-1}$, where
$$
r_i=R/\alpha^i,\qquad P_h=\prod_{i=0}^{h-1}(1+r_i),\qquad P_0=1,\qquad P=\lim_h P_h .
$$
The exponent is $h-1$, including at a parent of a sink. Every child has height at most $h-1$.

For $G$ in the table use $B_v=b_h F_v$ at height $h$. At a positive row put $r=r_{h-1}$, $p=P_{h-1}$. Each sequence of coefficients is nonnegative and nondecreasing. The last column bounds $(G+AB)_v$ in units of $F_v$, without dividing by $F_v$.

| Payment $G$ | $b_h$ | Bound at height $h\ge1$ |
|---|---|---|
| $F_t$ | $P_h$ | $p(1+r)=P_h$ |
| $\mathbf1_H\rho F$ | $P_h-1$ | $r+(p-1)(1+r)=P_h-1$ |
| $\pi F$ | $2P_h-1$ | $r+(2p-1)(1+r)=2P_h-1$ |
| $2\rho F^\circ+F_t$ | $3P_h-2$ | $2r+(3p-2)(1+r)=3P_h-2$ |

At a terminal the four payments in these units are $1,0,1,1$. At a nonterminal sink they are $0,0,\rho,2\rho$, dominated by $1,0,1,1$ even at $\rho=1/2$. This is why adding the first two bounds does not suffice for the third. If $F_v=0$, the growth condition forces every positive-edge child to have $F_u=0$. The proof includes zero rates, zero costs, terminal roots and height zero. Summing proves all four bounds with $h=d(o)$, then with $P$.

For $\alpha>1$, let $S_k=\alpha r_k/(\alpha-1)$. Once $S_d<1$,
$$
(1+r_k)(1-S_k)=1-S_{k+1}-r_kS_k\le1-S_{k+1},\qquad
P_d\le P\le P_d/(1-S_d).
$$
All denominators are positive. The last strict inequality sometimes used for a finite product becomes equality at $R=0$. The checker independently bounds the elementary symmetric terms of the tail by $S_d^j$ at degree $j$, and sums that geometric series. At depth 24 and $\alpha=4$ it obtains
$$
1.1722664004295<P(1/8)<1.1722664004296,\qquad
1.0003255420264<P(1/4096)<1.0003255420265 .
$$
Here and below $P(R)=P(4,R)$. The infinite product is enclosed by rationals. The arithmetic does not presume that the limit is rational.

For sharpness at finite height $d$, take a path, inner rates $r_{d-1},\ldots,r_0$, terminal rate $1/2$, with $R\le1/(2\alpha)$. Saturate $A_{i,i+1}F_{i+1}=(1+\rho_i)F_i$. Then $d_{i+1}F_{i+1}-d_iF_i=d_i\rho_iF_i$, so the terminal total is $P_d F_o$ and all four inequalities are equalities. For $R>0$ no finite path attains the infinite limiting value. For a larger nominal cap replace it by $\min(R,1/(2\alpha))$ before claiming sharpness. The five-vertex diamond in C01 has root-to-terminal lengths **2, 3 and 4**. Recomputing backward gives $T(\pi F)/F_o=10772393/8882176$.

### 2.2 Proposition 11 and crossings

Equations (6)-(9) suffice for
$$
TU\le n_o^\circ+T(\pi n),\qquad
S_o\le TX+K\{T(U+\pi n)+T(\pi\Phi)\}.
$$
Indeed $T(A n^\circ)=T(n^\circ)-n_o^\circ$ and $T(AS)=TS-S_o$. Thus the pure abstract conclusion is
$$
S_o\le [4+(4P-1)K]n_o+(2P-1)K\Phi_o.
$$
**Counterexample to the abstract T0 additive claim.** One terminal root with $n=1,\rho=0,\Phi=U=K=0,\ X=S=4$ satisfies every displayed assumption, including (9). It violates additive $2(2P-1)<4$. The same objection applies to 706's additive $14/5$ as a deduction from (9) alone. When applied to the construction both reductions have the needed extra premise.

Here is that premise, pp. 13-14, `TreeCrossing` 16-44, `TreePortion` and `TreeFinish` 16-69. Each charge $c_i$ is supported where $n_v<T_i$, shortness persists to descendants, and $0<T_i\le n_o$. With $B_i=c_i+AB_i,\ F_i=\mathbf1_{\rm short}B_i,\ e_i=\mathbf1_{\rm long}AF_i$, short vertices have $AF_i=AB_i$ and long vertices have $c_i=F_i=0$. Hence $c_i+AF_i=F_i+e_i$ and $Tc_i=Te_i$, since $F_i(o)=0$ even if $T_i=n_o$. Without the root condition one must add $F_i(o)$. In particular, at a zero row **release** $e_i$ vanishes, although $c_i$ and $X_v$ may be positive there. With $X\le\sum_i c_i$ and each of two families satisfying $\sum_i e_i(v)\le\rho_v n_v$, we have
$$
TX\le2T(\mathbf1_H\rho n)\le 2(P-1)n_o .
$$
The looser $TX\le2T(\pi n)$ already suffices for T0 with crossings. No division by a length or visit count is needed.

One can attain the crossing bound in this abstract model. On the path above let $n_i=2^{d-i}$, $A_{i,i+1}=2(1+\rho_i)$. In **each** family introduce a separate threshold $T_i=n_i$ and a charge supported at $i+1$ of size $\rho_i n_i/A_{i,i+1}$. It releases only at $i$, in amount $\rho_i n_i$. Set $X=\sum c_i$. This supplies the charges missing from the increasing-length illustration in C02. It does not assert realizability by the grid.

With $U_t=0$ restrict (7) to nonterminals, using that $A n^\circ=0$ on terminals. This gives $U+A n^\circ\le n^\circ+\rho n^\circ$, whence
$$
T(U+\pi n)\le n_o^\circ+T(2\rho n^\circ+n_t)
\le n_o^\circ+(3P_{d(o)}-2)n_o\le(3P-1)n_o .
$$
On a terminal root the first bound gives $n_o$. Equality for a positive-height path uses $U=0$ except at the last parent, where $U=(1+\rho)n$. At $d=0$ an isolated open root with $\rho=1/2,\ U=3n/2$ also saturates the coarse bound. These are extremizers of the inequalities. An actual missed chain weight has additional restrictions.

In the construction `TreeNetwork` 35-36 explicitly sets terminal expense to zero. Page 15 and `TreePaid` 24-53 give at an expanding vertex the sum of the two missed-ideal charges, bounded after averaging by $X+(K-1)U+K\rho n$. Adding child scores costs $AS$. There is no potential charge in this line. At stops the paper gives $S\le X+K(n+\Phi)$. Thus one can use $K\Phi_t$ throughout, and (6) gives $T(\Phi_t)\le P\Phi_o$. This is the T1b improvement over T1a. A positive constant site cost makes the potential positive even at an expanding vertex.

## 3. The band and the two growth hypotheses

These checks concern the inputs to the new recursion. They use Budnitz's accepted grids, margin test, and supplied local estimates. Changing the cost in the stopping test will not change the geometric inequalities.

Set $\lambda=\lfloor\log_2 s\rfloor$, $h=\lfloor\sqrt{\lambda}\rfloor$, $\rho=1/\max(2,h)$. For an expansion, p. 11 gives $h\ge(64c_0)^2$ with positive integral $c_0$. Thus $R=1/4096$ works at **every positive row**. This follows from `TreeStep` 13-25 and `TreeRate` 118-134. A selected child of length $s'$ has $(s')^{16}\le s$, hence $16\lfloor\log_2 s'\rfloor\le\lambda$ and $4\lfloor\sqrt{\lfloor\log_2 s'\rfloor}\rfloor\le h$. The child cutoff at 2 is harmless since $8\le h$. Thus the rate quadruples, even into a terminal. Every selected edge strictly decreases length since an expanding parent is large. This proves persistence of shortness and acyclicity independently of the abstract argument. The cap $1/4096$ is **not** a consequence of Proposition 11 alone.

For clarity, write $s_g$ for the number of grid levels, $A_g$ for the width bound and $r=\lfloor s_g/4\rfloor$ in this paragraph. The delay $B=\lfloor h/(64c_0)\rfloor$ satisfies $B\ge64c_0$ and $B\le h$. With out-of-range $D_j=0$, the two length conditions yield
$$
(2D_{i+B}+2A_g+1)/D_i\le2/512^B+1/512^h\le3/512^B=\varepsilon .
$$
Also $h+1\le64c_0(B+1)\le(B+1)^2$, so $s_g\le\lambda<(h+1)^2\le(B+1)^4\le16^B\le512^B$. Since $4(4B+9)c_0\le64Bc_0\le h$ and $h^2\le c_0s_g$, the integer $(4B+9)h\le r$. Hence
$$
(4B+3s_g\varepsilon)/r\le1/h,\qquad
(1+1/r)(1+4/r)=1+5/r+4/r^2\le1+9/r\le1+1/h .
$$
This checks all three inequalities (11), including division and rounding.

For a chain entry of span $b=q_x+1-p_x$, extras at level $i$ require $D_i>b$ and have expected count at most $2b/D_i$ before selection. For $b=0$ this is zero. Otherwise the lengths decrease by a factor of at least two, so the sum is at most 4. Designation can depend on the choices since the pointwise excess is bounded by extras among all selected intervals. Each retained $Q_T$ has $|Q_T|\ge D_i-1-A_g\ge r$. This gives $1+\mathrm{wt}(Q_T)\le(1+1/r)\mathrm{wt}(Q_T)$. Apply (11) to all selected intervals for $An$, and to designated ones for $U+A n^\circ$ since every child that continues is designated. The root's extra unit of length can only loosen the bound.

For the cost estimate, each old translation is counted separately with factor $M^{-2}$. With $m_T=|J(R_T)|$, the new relative-rank coefficient is the indicator sum on p. 12 divided by $m_T^2$. In the increasing coupling, the restriction to $R_T$ is uniform by product separation. This leaves weight $1/m_T$ on contributors. The coupling uses the involution on components of the symmetric difference within $U\setminus C'$. A component is on one side, outside predecessors are in both ideals, and the switched difference is unchanged. Each component of $X\setminus Y$ lies inside the switching region. Thus the new second ideal is uniform and contains $X$. This justifies the marginal and monotonicity used in the estimate.

For the first path time $t$ of weight at least the rank, intervals containing $t$ contribute at most $r$ before label division. For the others let $u=t+2A_g+1$. On the left, a variable $x\in Q_T$ missing at $t-1$ forces $t\le q_x+1<p_x+D_i\le c+D_i$. On the far right $b_T>u$, strict growth in size from $t$ to $u$ gives an $x\in Q_T$ with $p_x\le u,\ q_x\ge b_T$, hence $b_T<u+D_i$. The left case never needs $t-1$ at $t=0$, and the far-right case never needs a path beyond its end. There is at most one endpoint of each kind in each of these two ranges and one in $t<b_T\le u$. On a safe level the middle case is excluded. For an element of $P_i^*$ the distance inequalities give $p_x\le c+2D_i,\ b_T\le q_x+2D_i$, so (10) puts it in $R_T$. The respective witnesses above have span at least $D_{i+B}$ and are incomparable with $R_T$. Adjoining one therefore doubles the ideal count in the delayed suborder, using extension of ideals by downward closure. With $a_i=|J(P_i^*)|^{-1}$ and zero beyond the last level, a positive safe contribution is at most $2a_i\le4(a_i-a_{i+B})$. Otherwise the latter bound is still nonnegative. Summing costs at most $4B$, with unsafe origins adding at most $3s_g\varepsilon$ in mean. The path can be sampled independently of the origin. Division by $r$ and (11) give $A\Phi\le(1+\rho)\Phi$ for **any nonnegative site cost**, as in `TreeNetwork` 123-130.

## 4. The cost cut and T3

### 4.1 Why the short argument needs repair

Page 8 has $S_v=M_v|J(Q_v)|$, with $M_v=|J(R_v)|\ge1$, and
$$
\Phi_v(g)=M_v^{-2}\sum_{J\in J(R_v)}\sum_{t=0}^{s-1}g(a_v+\mathrm{wt}(J)+t).
$$
The elementary estimate $|J(Q_v)|\le2^{s-1}$ follows from positive weights, but dropping $M_v$ is invalid. For arbitrary products take $Q_v=\varnothing$ and an $(L+1)$-element antichain $R_v$. Then $s=1$ and $S_v=2^{L+1}>K$. That example cannot be a reached node in the supplied construction. At every reached node
$$
M_v^c\le s,\qquad 1\le M_v\le s .
$$
At the root $M_o=1$. For each allowed child this is the proposed-copy bound from `TreeLive` 73-83 and `TreeFrame` 124-134, independent of the price in the stop rule. Thus $s\le L$ gives $S_v\le s\,2^{s-1}\le2^{L-1}s< Ks$. Equality $s=L$ is safe. This alone would still not justify removing scale indices $j<L$ from a cost fixed before the graph is chosen.

**Why the printed inequalities alone are insufficient.** Let $L=2^d$, $d\ge12$, $N=L+d+4$. Take one deterministic outcome, a constant word, $r(x,1)=15$, all other charges zero. Equation (14) holds, $g(x)=15$. For every feasible instance use a single terminal root with $s=W+1,\ \Phi=15s,\ U=X=0,\ \rho=0$. Since $2^{s-1}/s$ is nondecreasing for integers $s\ge1$,
$$
S\le2^{s-1}\le16Ks,\qquad 2^N=16L\,2^L.
$$
The general stop and (5)-(9) all hold. Yet the unit antichain at full length has $2^N>5K(N+1)$, using $N+1\le5L/4,\ K<2\cdot2^L$. It violates the proposed truncation and the unit-price stopping conclusion even at large dimension. This example tests the logical implication from the displayed inequalities. It is outside the paper's actual trial system.

### 4.2 Support in the supplied construction

For each positive-mass outcome retain the original nonnegative raw fee $f_\omega(x,j)=r_\omega(x,j)+q_0(x,j)$. The following is the support check for the actual law. `TreeStation` 55-91, `TreeGuardTransfer` 24-65 and `TreeWorldGood` 36-60 combine the five random terms with budgets $8+8+4+2(2+1)+4=30$. The price of an event in `TreeFee` 16-18 is a power of $j$ times its indicator.

| Term | Why it is zero when $j<L$ |
|---|---|
| Local, 8 | `TreeSoftCover` 19-20 is the sum of `Pieces.account` and panels. `TreePiecePrice` 16-26 and `TreeSoftPanel` 26-28, 60-62 include $L\le j$ in the failure events. |
| Too many starts, 8 | `TreeSurcharge` 23-26, 53-57 includes $L\le j$ for each color. |
| Rectangles, 4 | `TreeFirmPrice` 50-51, 68-70 requires $L\le j$. |
| Root, 6 | `TreeRoots` 52-54 prices failure of the address with length $j$. Its primitive tests are empty below $L$ by `TreeVotes` 30-32, 74-77 and `TreeVoteFund` 32-34. A recursive failure at positive depth requires a nonempty spread of failing children by `TreePrune` 27-43. Each is strictly shorter by `TreeCatalogue` 31-36 and `TreeAddress` 96-99. Induction from depth zero rules this out. |
| Copy guards, 4 | `WorldThresholds` 42-44 uses the guard bill of `CleanGuardPrice` 32-38. Its event requires $L\le j$. |

The deterministic collar has the same support by `TreeCollarSafe` 16-21. In fact `TreeCollarTier.tier_total` and `TreeCollarSafe.price` 30-52 give for each active $j$ and positive collar index $i$ an aggregate over sites of at most
$(N+1)/(j(j+1)i(i+1))$. Outside the eligibility range it is zero. Telescoping first over $i$ gives $\sum_x q_0(x,j)\le(N+1)/(j(j+1))$.

Consequently the random part costs at most
$$
30(N+1)\sum_{j=L}^{N+1}\frac1{j(j+1)}
=30(N+1)\max\{0,1/L-1/(N+2)\}.
$$
The maximum with zero is essential when $N+1<L$. Retaining only the paper's deterministic allowance gives $C_0=1+30/L$. Using the stronger collar estimate yields **$C_0=31/L$**. Either is uniform in $N$. Nonnegativity and the finite expectation guarantee a positive-mass outcome of total cost at most $C_0(N+1)$, with no exceptional event on p. 19. This argument selects a single outcome before examining any poset or offset. Without exploiting support, the paper's $C_0=31$ works. Its 64 is a further relaxation.

## 5. Repair of the unit potential price at stops

Page 15 gives a sufficient example of a charge paying all of $S$. The general stopping predicate in `TreeFrame` 64-66 is $S\le X+K(s+\Phi)$. Even $s=\Phi=1,\ K=2,\ S=4,\ X=0$ defeats the inference to $S\le X+Ks+\Phi$. One cannot change that coefficient on an arbitrary already chosen graph.

**Construction with a different stopping test.** Keep the sample, word, raw fees $f(x,j)$, full bill $g(x)=\sum_{j=1}^{N+1} f(x,j)$, comparison charges $X$, profile and all tests unchanged. Give the board site cost $g/K$. Thus its existing closure predicate becomes
$$
\text{close }v\quad\Longleftrightarrow\quad
 S_v\le X_v+K n_v+\Phi_v(g).
$$
This uses linearity of the potential and $K>0$. The board's rate field is $K-1=2^L$, distinct from $\rho_v$. Use $K\cdot\text{board fee}=g$ in place of the gate's old price identity. A new reachable set, policy and graph are required. Here are the obligations for this replacement.

1. **New reachable states.** A root is separated and feasible, has one copy and length at most $N+1$. A child is reached only from an unpaid live parent by a proposed tile with a passing address. The separation, feasible translations, fuel bound, inherited offsets and copy bound follow by induction on this definition. These arguments use the live parent and tile data, with no lower bound on the old price. See `TreeFrame` 68-144, `TreeLive` 45-83 and `TreeHistory`. Every actual copy start $y$ satisfies $y+s\le N+1$.
2. **Small stop or local tests.** The small case in §4 gives $S\le Ks$. Otherwise $s\ge L$. For a failed local alternative, `TreeGate` 22-43, 85-122 gives a fee at one actual start $y$ of at least $s^3|J(Q)|$. Since $M\le s$, this is at least $M^3|J(Q)|=M^2 S$. That single summand at $t=0$ gives $M^2\Phi(g)\ge g(y)\ge f(y,s)\ge M^2 S$, including coincident shifts. Hence the new test closes. If it does not, every shifted window has the native and test certificates. The shift zero belongs to the shifts, so the same healthy-score estimate gives $S\le s^k$, with $k$ the fixed exponent of the profile. These are precisely the alternatives needed in `TreePending` 28-52.
3. **Eligibility and primitive tests.** At an unpaid reached state, any fee $f(y,s)\ge s^{k+2}$ would pay $M^2 S$ because $M^2\le s^2$. Therefore all the strict cheapness tests still hold at every copy. This is the comparison needed in `TreeClockEligible` 39-62. Address tests use the original $f$, with its original majorizations. Passing is inherited from the root or the nonfailed child, independently of the closure comparison. The projection and service statements therefore apply to all newly pending states.
4. **Root outside the policy.** Apply the same small/local dichotomy before assuming that the root address passes. A root with a polynomial score and a failing catalogue has its own charge $s^{k+2}$ at its base, and $M=1$. It therefore satisfies $S\le\Phi(g)$. These cases admit a singleton graph with $U=X=0$. For a passing root use the board construction. This checks `TreeContract` 41-62, `TreeLaunch` 17-38, `TreeRoots` 84-109 and `TreeDefect` 18-43.
5. **Other closures.** A remote claim with $S\le X$ still closes by nonnegativity, so at unpaid states the exclusions used in `TreeFees` 32-38 and `TreeAuction` 42-47, 71-76 are still valid. A heavy pending state is impossible. The two cases of `TreeShortStop` 76-111, via `TreeShortPlan` 74-84 or the remote count, give $S\le D s$ for some $D\le K$. This suffices for `TreeReport.Gate.linear` 71-79. The price identity in the remote and linear steps was used only to obtain nonnegativity. The upper bounds on $D$ are the last two inequalities of `TreeClockMoment.charge`, used in `TreeStaticRows` 48-69.
6. **Expansion and settlement.** All remaining unpaid states are light and have the required live data. The tests, history, cheapness, and absence of an unpaid remote claim give the same served-state hypotheses of `TreeStaticContract` 36-65. The high-ideal and low-ideal bounds apply before averaging. Selection still rejects the same failed proposals and designates light children. Every continuing child is light by the preceding step, including children that the old rule would have stopped. This proves the needed designation inclusion, with no converse required. The policy chooses such a move at each unpaid reached vertex. Fuel decreases, all actual children are reached, and shortening gives a finite DAG. See `TreePending` 96-107 and `TreePolicy` 41-91. The cap and the two crossing settlements hold for **every** policy satisfying these conditions. Their combination is `TreePortion.combine` and `TreeFinish.Settlement`. In particular any vertex actually using a remote claim still stops. The length and cost bounds of §3 hold for both $g/K$ and $g$.

This verifies the uses of the original price identity in `TreePending`, `TreeClockEligible`, `TreeReport` and `TreeAuction` and the separate root branch. The price substitution is confined to the stopping decision. Scaling the raw tests down would have invalidated their majorizations. The new score inequality is
$$
S\le X+K(U+\pi n)+\Phi_t(g)+AS.
$$
It yields
$$
S_o\le\big[2(P-1)+(3P-1)K\big]n_o+P\Phi_o(g).
$$
This is the T4 repair. It neither assumes that every terminal was forced by failure nor requires a new random construction.

## 6. Passage to one word, the ladder and sharpness

### 6.1 Prefix cut with all boundary cases

For $m\ge0$, integer $\theta\ge2$, let $H=N+1=\theta(m+1)$, $g\ge0,\ \sum g\le C_0H$, $\lambda=C_0\theta/(\theta-1)$. When $C_0=0$, take $j=0$. Otherwise maximize $E(t)=\sum_{x<t}g(x)-\lambda t$ over the **inclusive** range $0\le t\le H$. Since $E(j)\ge0$,
$$
j\le C_0H/\lambda=H-(m+1).
$$
Thus $j+n+1\le H$ for every $0\le n\le m$, even at the right endpoint. Subtraction gives $\sum_{z=0}^n g(j+z)\le\lambda(n+1)$. Translating the prefix shifts a model at offset $a$ and weight $W$ to offset $j+a$. Its root length $W+1\le n+1$ and root cost $\sum_{z=0}^Wg(j+a+z)\le\lambda(n+1)$ since $a+W\le n$. This covers $W=0$, either color, and the empty family directly.

For a limiting cut take, for example, $\theta=m+2$ and an increasing subsequence of these finite words extended arbitrarily, stabilizing every fixed prefix by diagonal selection. At fixed $n$ all its finite instances are eventually the same and $\lambda\to C_0$. Taking the limit gives the claimed nonstrict bound on a **single** word, with no interchange of a changing dimension and a limit. For the finite row $\theta=1024$ keep that value for every $m$. The front-loaded example in C03 tests just one input. A vector equal to $\lambda$ up to the last allowed cut has ties in $E$ and does not force a unique last cut.

### 6.2 Exact ledger

Write $G=P(1/8)$, $B=P(1/4096)$, $\lambda_*=2063/2048=1+30/4096$. Then $1024\lambda_*/1023=2063/2046$. The following bounds have been rounded **up** at six decimals. The formula column gives the exact expression for the coefficient of $K$. The upper enclosure and the partial product have identical six-place upward roundings for every entry.

| Row | $A$ upper | Coefficient of $K$ | Upper | Inputs beyond abstract flow |
|---|---:|---|---:|---|
| Budnitz | 4 | $5+2\cdot128$ | 261 | 64 and double-length cut |
| 706 | 2.800000 | $19/5+31(7/5)$ | 47.200000 | crossings, 31 and limiting cut |
| T0 abstract | 4 | $66G-32$ | 45.369583 | cost 31 and limiting cut |
| T0 with crossings | 2.689066 | $66G-32$ | 45.369583 | $TX\le2T(\pi n)$ |
| T1a | 0.344533 | $65G-32$ | 44.197317 | zero terminal $U$, releases only at positive rows |
| T1b | 0.344533 | $34G-1$ | 38.857058 | $K\Phi_t$ |
| T2 | 0.000652 | $34B-1$ | 33.011069 | band, 31 |
| T3a | 0.000652 | $5B-1$ | 4.001628 | band, support, $L\ge30$ |
| T3b | 0.000652 | $(3+\lambda_*)B-1$ | 3.008629 | band, support, $L\ge4096$ |
| T3b-fin | 0.000652 | $(3+2063/2046)B-1$ | 3.009614 | as above with finite cut |
| T4a | 36.684792 | $3G-1$ | 2.516800 | new stopping rule, 31 |
| T4b | 31.010743 | $3B-1$ | 2.000977 | new rule, band, 31 |
| T4c | 1.008304 | $3B-1$ | 2.000977 | new rule, band, support, $L\ge4096$ |

The unrestricted flow version of T0 is first a bound with a root cost term. Neither a word nor a cost budget follows just from Proposition 11. The prior linear calculation uses $c-\beta\rho$ with $c=7/5,\ \beta=4/5$. At a sink it is at least 1. On a positive row the difference after charging is $(1+c-3\beta)\rho-4\beta\rho^2\le0$, and the child bound $c-4\beta\rho$ is positive. Thus $T(U+\pi n)\le(1+2c)n_o$. With $\theta=32$, $31\theta/(\theta-1)=32$, giving $243/5$. The limiting value is $236/5$.

For the T0 crossing row the additive part is $2(2G-1)$, then $2(P-1)$ through T3b-fin. T4 uses $2(P-1)+\lambda P$. The T0 coefficient is $4G-1+31(2G-1)$, T1a replaces $4G-1$ by $3G-1$, and T1b through T3 use $3P-1+\lambda P$. These formulas reproduce the table. **33.01 is too small** for the stated T2 formula, and **3.009 is too small** for the finite T3b formula. Use 33.02 and 3.010 at those precisions. Ratios in the map compare coefficients alone. To compare the complete bounds, include $A$ as well. In particular the rise in the additive term matters when comparing T4 rows.

**Scope decision.** T0 through T2 need no truncation. T4b likewise needs none. The band is supplied wherever the actual construction expands. T3 and T4c use a cutoff fixed by the construction before $N$, plus the support proof of §4. The numerical lower thresholds in the table do not assert that 30 or 4096 by itself is an admissible construction cutoff. All repaired rows are uniform in $n$. For $n+1\le L$ one can also use $|\mathcal L|\le2^n\le2^{L-1}$ for any word. For $n\ge L$, acting on the ambient dimension alone would not fix either missing implication in §§4-5. Only the cut ratio and any improvement obtained by varying $L$ involve limits.

### 6.3 What is sharp, and a stronger same-$K$ estimate

In the abstract terminal-zero model with common price $K$, the exact supremum of $T(U+\pi n)/n_o$ is $3P(R)-1$ for $0<R\le1/8$. The upper bound and path giving the matching limit were proved in §2. To make these actual score inequalities tight take $X=\Phi=0$ and define $S$ backwards by equality in (8). No uniform additive constant independent of $K$ can reduce that slope for arbitrary $K$. At one edge with $\rho_o=\epsilon>0$, saturated length and a terminal child the value is $2+3\epsilon$. Also $1\le P(R)\le(1-4R/3)^{-1}$, so the infimum of the sharp bounds as $R\downarrow0$ equals 2. A single finite epsilon test in C03 could not prove either direction of this limit.

Even with true contraction and $U_o\le n_o-1$ the abstract obstruction persists. For $h\ge1024$, let $b=2^{h^2},\ n_t=b,\ n_o=b^{16},\ A_{ot}=n_o/n_t$. The specified rates are $1/h$ and $1/(4h)$ at child and root. Put $U_o=n_o-1,\ U_t=0$. Then $T(U+\pi n)/n_o=2+1/(4h)-1/n_o$. This example respects (6)-(9) with the same backward construction. It makes no claim of realization by an actual poset.

**A separate price for expansion disproves a more general floor.** Keep the very same $L,K$, the policy of §5 and its terminal payments. `TreeStation.Cutoff.room` bounds the setup rate by $L$. The first inequality of `TreeClockMoment.charge` 50-61 is available for *any* real rate at least the setup rate. Apply it at $L$ in the active line of `TreeStaticRows` 35-45. Specifically, the last step of `TreeShortPlan.active` 86-111 is `TreeHighClose.absorb` 16-20. Its input has the form
$$
a\le x+z+c(b+z),\quad x\le X,\quad b,z\ge0,\quad c+1\le L.
$$
Thus $a\le X+L(b+z)$, with $b$ the missed weight and $z=\rho n_v$. Nothing preceding this last absorption uses the larger numerical coefficient for that payment. The low part is at most $z$. Consequently the very same expansions admit a local bound with $D=L+1$ multiplying $U+\rho n$. The estimate is for each live choice and hence survives averaging. Heavy closures can keep their original coefficients.

Since $D\le K$, the total length payment is bounded by
$$
D\,T(U+\pi n)+(K-D)T(n_t)
 \le [KP+D(2P-1)]n_o .
$$
This grouping also handles childless nonterminals. Simply subtracting two unrelated upper bounds would be invalid. With the stronger mean of §4 a valid all-dimension multiplier is
$$
\boxed{2(P-1)+(31/L)P+KP+(L+1)(2P-1)} .
$$
Even the coarse band here gives a multiplier of $K$ strictly below 2 for the actual cutoffs.

For an explicit check of the spare margin, `TreeProfile` 57-66 gives $c\ge144$, `TreeRealize` 10-12 gives $\mathrm{lower}\ge(64c)^4$, and `TreeSurcharge` 17-21, `TreeStation` 21-26 and `WorldThresholds` 19 imply $L\ge2^{\mathrm{lower}}\ge2^{144}$. Any unpaid vertex has $n_v\ge L$. Thus $R\le1/(64\cdot144)^2=1/84934656$ via the log and square root, without identifying two differently named profile parameters. Substitute $P\le p=(1-4R/3)^{-1}$ at this cap. For $L\ge5$, $L(L+1)\le2^L$ by induction, so $D/K\le1/L\le2^{-144}$. Exact arithmetic gives
$$
2(p-1)+31p\,2^{-144}<0.000000032,\qquad
p+(2p-1)2^{-144}<1.000000016 .
$$
This proves the additional all-dimension bound **$C_*\le0.000000032+1.000000016 K$**. It is a construction-specific improvement in the coefficient. It says nothing about an optimal numerical value of Theorem 1's absolute constant. There is also an independent route to the weaker $2.001$ slope without the new stopping rule. Combine the original $K\Phi_t$ line with $31/L$ and the same cap, giving $3p-1+31p\,2^{-144}<2.000000048$.

## 7. The finite optimization problem

### 7.1 Definitions and exact reduction

Pages 1-3 distinguish all subset colorings from rank colorings. For a word $w$ on the $n+1$ ranks let $S_b=\{i:w_i=b\}$. For a rank support $S$, put
$$
V(S)=\max\{|J(P)|:\ a\ge0,\ \mathrm{wt}(x)\in\mathbb Z_{>0},\quad a+\mathrm{wt}(I)\in S\ \text{for every }I\in J(P)\}.
$$
The offset is an integer, $P$ is a finite poset, $V(\varnothing)=0$, and the empty poset gives one ideal at any allowed rank. All ideals count separately even at equal ranks. The full ideal enforces the span. Write $v_b=V(S_b)$. Then
$$
P_w(n)=v_0+v_1,\quad F_w(n)=\max(v_0,v_1),\quad
\mathrm{prk}(n)=\min_w P_w(n),\quad f_{\rm rank}(n)=\min_w F_w(n).
$$
The paper names $P_w,\mathrm{prk}$ and the unrestricted $f$. The last restricted minimum is the convention of 706. The relation is $f(n)\le f_{\rm rank}(n)$. The separation result concerns rank colorings only. The notation "$\mathrm{prk}(w)$" in the question is interpreted as $P_w(n)$. There is **maximization** over sublattices for a fixed color. A cheaper decomposition cannot lower that maximum.

For exactness of Lemma 3, delete unused coordinate columns and make constant present columns the base. Group equal remaining columns and order the groups by reverse inclusion of the families of sets containing them. Their positive multiplicities give the weights. Each member gives an ideal. Intersecting the sets containing a particular column realizes its principal ideal. Unions give every nonempty ideal, and the intersection of the whole nonempty family gives the empty ideal. Conversely, the base together with the disjoint blocks in each ideal realizes an injective family closed under both operations. Neither ambient endpoint is required.

For nonempty support an optimum uses **both** extreme allowed ranks. If the model starts above the minimum, adjoin a new bottom block of the missing difference and start at the minimum. This adds one ideal while preserving every old rank. Likewise a new top block attains a higher allowed endpoint. Hence translating a support to minimum zero is lossless. A chain using the consecutive differences in the sorted support attains $|S|$. Any linear extension has $|P|+1$ strictly increasing ideal ranks, so $|P|\le |S|-1$ and $V(S)\le2^{|S|-1}$.

Appending a letter at rank $n$ raises that color's optimum by at least one, by adjoining a top or using the singleton if previously absent. The other color's optimum is unchanged because its possible ranks are unchanged. Prepending has the same property by translation and adjoining a bottom. Therefore
$$
e(w)=P_w(n)-(n+1)\ge0
$$
is nondecreasing under extension at either end. Every interval of a surviving word survives the same excess test. Normalizing the first bit to zero by color exchange leaves $2^n$ representatives, without identifying reversals. At $n=29$ this is $2^{29}$ representatives of $2^{30}$ raw words. At $n=30$ it is $2^{30}$ representatives of $2^{31}$ raw words. The original search excludes entire branches by proof and does not visit a billion leaves.

### 7.2 Audit of the original height-layer solver

The losslessness proof is by induction on the largest normalized allowed rank. It covers all integer caps. The invariant for `F_capped(S,c)` is exact return if the optimum is at most $c$, and otherwise return of a feasible lower bound greater than $c$.

* **Representation, lines 526-573.** The 12-bit tables concatenate to 36-bit reversal and drop leading padding. All calls here have length at most 33. Nonempty masks supplied to the solver have bit zero set. The full-rank list removes each subsequent least bit and increments the index by its gap plus one. The empty and singleton base cases are 0 and 1. A cache of certified lower bounds shortcuts only on strict excess. A too-small cached bound never substitutes for an optimum.
* **Constructible lower bounds, 558-593.** Population is a chain. When $d,2d$ or $d,2d,3d$ occur with zero, equal-weight antichains realize 4 or 8 ideals. A chain above the last rank adds exactly the number of later allowed ranks. Repeated weights are legal. None of these tests exclude a model unless a feasible witness already exceeds the cap.
* **Unique minimum, 595-604.** A unique minimal element is below all others by finite descent. Removing its weight $w>0$ leaves the allowed suffix $S\gg w$, and the only ideal omitting it is empty. The optimum in this case is the maximum of $1+F(S\gg w)$. Conversely the ordinal sum with a bottom singleton realizes each candidate. Each suffix is strictly shorter. If a call at cap $c-1$ returns more than $c-1$, the parent exits with a valid lower bound. If the loop finishes, **every** positive allowed shift now has an exact cache entry. This proves the safety of the unguarded lookup at line 614 even with earlier visits at other caps.
* **Decomposability.** There is no optimization over "decomposable words" needed. The decomposition is of a feasible poset. In an ordinal sum $A\oplus B$, all of $A$ lies below all of $B$ and the two ideal lists share exactly the full-$A$ endpoint. The count is $|J(A)|+|J(B)|-1$. The first indecomposable factor exists by taking a smallest nonempty initial ordinal factor, allowing the whole poset. Equivalently, the connected components of the incomparability graph form a uniquely ordered sequence. A vertex outside a component compares in the same direction to the ends of any incomparability edge, by transitivity, hence to that entire component. This orders any two distinct components consistently. Any ordinal cut is between components. Even if one chooses a later cut the first component followed by an optimal suffix is at least as good. A singleton first component is covered by the unique-minimum case.
* **Heights.** In a nonsingleton indecomposable first factor, there are at least two minima. Group elements by longest chain length ending there, counted in edges. Each layer is an antichain and every element of positive height has a strict predecessor in the immediately preceding layer. If all elements of layer $k\ge1$ were above all earlier layers, every higher element would also be above those earlier layers, by following a longest chain down to height $k$. This would split the factor. Therefore the first element in each positive layer may be chosen with a proper predecessor ideal in the union of earlier layers. Within a layer, sort by (above all earlier layers, principal weight, own weight, predecessor mask). All these data are fixed once the earlier layers are numbered. Tied keys may repeat. No relation within a layer is lost. The algorithm need only enumerate every indecomposable factor at least once. Extra valid posets are harmless.
* **Minima, 699-720.** Start with one empty ideal and total weight zero. Minimum weights are nondecreasing, with the same index allowed again. The shifted support test checks every subset sum upon adjoining a new minimum. The bitset is for membership only. The list retains an entry per ideal, including repetitions of weight. After two or more minima the layer search is called with the whole set of minima as the previous layer and an empty current layer. Further minima are still tried when this call returns.
* **Insertion, 611-697.** At any prefix take a downset $D$ of the old poset as the exact strict predecessors of a new maximal point of weight $w>0$. This is precisely what transitivity requires. The old ideals stay. The new ideals are exactly $I\cup\{x\}$ for $I\supseteq D$, of weight $\mathrm{wt}(I)+w$. Removing $x$ is the inverse. The loop over principal ranks $p=\mathrm{wt}(D)+w$ is exhaustive because $D\cup\{x\}$ is itself an ideal. The remaining-weight bound, full-rank bit test and every bit test for an ideal containing $D$ are necessary. The full new ideal proves the suffix lookup uses an allowed shift.
* **Layer changes.** Option A excludes current-layer predecessors, requires a previous-layer predecessor, forbids full earlier coverage on the first insertion, and checks the nondecreasing key. On later insertions the new point can cover all previous layers but remains incomparable to current-layer elements. Option B requires a predecessor in the current layer, makes it the previous layer, requires the first downset to be proper, resets the key and starts a new layer with the new point alone. When the current layer is empty the first insertion is handled by A. Both options keep the entire ideal list. There is no skipped height because each positive height has a predecessor at the preceding height.
* **Evaluation and cache, 613-624, 720-746.** At any visited prefix $A$ of weight $t$, line 614 forms $|J(A)|-1+F(S\gg t)$. All resulting ordinal sums are feasible. This includes the whole indecomposable factor with suffix mask 1. The previous cases show every optimum is covered. A found-over-cap flag returns only a lower bound. Only a completed search records an exact value. Termination follows from positive weights and finite span.
* **Word extension, 728-825.** For new color $b$, reflect its prefix support about the new rank $n$. Dualizing the poset and taking complementary ideals sends rank $a+\mathrm{wt}(I)$ to $n-a-\mathrm{wt}(I)$, with new offset $n-a-\mathrm{wt}(P)\ge0$. This is an involution. The reflected mask contains zero, so its full optimum is the desired value. Taking the maximum with the old $v_b$ is redundant but safe. The other color is unchanged. The cap $n+1+e_{\max}-v_{1-b}$ is exact for both append choices. No candidate with both color scores fitting the budget is removed. The sentinel $10^9$ used for selected words suffices there by the support-size bound. It would not be a general exact cap for a monochromatic 33-letter word. The independent verifier has no such sentinel.

The forward enumeration C06 also has a legal extension order. Strict comparison strictly increases principal weight. For equal principal weights all strict predecessors have already been numbered, so ties may be sorted by own weight and predecessor mask. It shares the mathematical insertion rule with the fast search. Its nine dual checks omit direct evaluation of $w_{31},w_{32}$, which lines 1060-1063 pass to the fast solver alone. C04-C05 in the submitted program cover the global minima only through 30. The new computation removes that limitation.

### 7.3 Independent checker and exhaustive coverage

The checker `verify_erdos_1183_certified.py` imports neither the submitted program nor prior code, and reads no results files. Here is how to verify its different state transitions.

**Method I, `interval`.** Cache one integer $\min(V(S),|S|+6)$ per translated nonempty support. For one or two allowed ranks the chain is exact. Try **every interior ordinal cut** $j\in S$ with the left part through $j$ and the right part from $j$, shifted to zero. Add their optima minus one. If either score saturates, the other part's chain ensures saturation of the parent since populations add with one shared rank. There is no variable-cap cache or unique-minimum lookup.

For models without an ordinal cut start with a least-weight minimal point. Its weight $a$ is allowed and $2a$ is at most the span, since there is at least one other minimum of weight at least $a$. At a nonempty prefix of $m$ points numbered $0,\ldots,m-1$, allow a new point precisely when its strict downset $D$ is contained in the prefix and proper there. For the target indecomposable some remaining minimum is always eligible. Otherwise all remaining minima lie above the whole prefix, hence so does the entire remainder, giving an ordinal cut.

For the integer mask $D$ write $b=\operatorname{bitlength}(D)$ with $b=0$ at zero. The first prefix size at which $D$ is a proper subset is
$$
t(D)=b+[D=2^b-1].
$$
The indicator is the bitwise test `(D & (D+1)) == 0`. Select the least available key $(t(D),w,D)$. An old eligible key stays fixed, and any point first becoming eligible after this insertion has first coordinate $m+1$. Thus the keys never decrease. The special initial minimum has key $(1,a,0)$. This proves existence of the enumerated order without height layers. Every ideal remains distinct by mask. The last entry is always the full ideal since it is the last superset of every $D$. Intersecting $S$ shifted by each superset's weight finds precisely the allowed positive new weights. The new positive top is in $S$. The chain above a partial top gives a sound early saturation test. All other scores are counted at full span. An optimal indecomposable model occurs in this traversal, and decomposable ones were covered by the separate cuts.

The outer search keeps the first bit zero, requires the prefix and the color-normalized suffix in the preceding frontier, then recomputes both scores. The suffix test follows from two-sided heredity in §7.1. Any saturated color forces paired excess at least six. Thus every state at excess at most five carries **exact** scores. At dimension 32 the frontier is empty, giving the lower bound 39, and the supplied witness gives the upper bound. For a nonempty frontier with best maximum $q$, the test $2(q-1)\le n+6$ certifies that any better word would have been searched. In particular the global maximum-color minimum does not rely on restricting a priori to minimum-sum words.

**Method II, `enumerate_models` and `realize`.** Independently take all predecessor ideals, including the full ideal, with no ordinal decomposition or height test. Choose a linear extension of a target by taking the least available pair (weight, predecessor mask) at each step. If a future point has mask $D$, it was available immediately after position $\operatorname{bitlength}(D)$ in one-based counting. Every earlier choice after that position must have key at most its key. The suffix-maximum test imposes exactly these comparisons. Equal keys are allowed. Newly available keys may be smaller than earlier ones. Iterating all next prefix ranks, inserting the new point over each possible $D$, and checking every new set rank therefore contains such an extension of every optimum. All offsets are covered by the two-endpoint argument. For the reported witnesses this search is **uncapped**. It outputs an optimal block model per color, checks transitivity, enumerates all subsets of the blocks anew for downward closure, constructs the actual subsets of coordinates and checks their ranks, cardinality, unions and intersections.

**Brute-force tests.** I enumerated all $2^{16}=65{,}536$ families of subsets of a four-element set directly and compared all 32 rank supports with both methods. Separately, for every $n=0,\ldots,16$ I looped over **every** binary word without color or prefix pruning, $262{,}142$ words total. The separate model oracle computes each color score up to population plus two and compares that truncated score to Method I on all $65{,}536$ normalized nonempty supports. Once a color reaches that cap, its paired excess is at least two. For each dimension the minimum of the truncated lower bounds for each objective was also attained by a word of excess at most one, whose two scores are exact. The checker verifies these lower and upper comparisons separately. Thus the two minima are exact even though the brute-force pass need not compute every large losing score.

## 8. Results, witnesses and the exact first gap

$F_4,F_5$ count words starting with zero and of paired excess at most four or five. Each displayed word achieves both minima. An empty frontier at 32 is combined with the explicit separate witness. The last column uses the supplied $w_{30}$ in its row.

| $n$ | $\mathrm{prk}$ | $f_{\rm rank}$ | $F_4$ | $F_5$ | $(v_0,v_1)$ | Word |
|---:|---:|---:|---:|---:|---|---|
| 0 | 1 | 1 | 1 | 1 | (1,0) | `0` |
| 1 | 2 | 1 | 2 | 2 | (1,1) | `01` |
| 2 | 3 | 2 | 4 | 4 | (2,1) | `001` |
| 3 | 4 | 2 | 8 | 8 | (2,2) | `0011` |
| 4 | 5 | 3 | 15 | 15 | (3,2) | `00101` |
| 5 | 6 | 3 | 29 | 29 | (3,3) | `001011` |
| 6 | 7 | 4 | 53 | 56 | (4,3) | `0010011` |
| 7 | 8 | 4 | 96 | 106 | (4,4) | `00101101` |
| 8 | 9 | 5 | 166 | 193 | (5,4) | `001011001` |
| 9 | 10 | 5 | 281 | 343 | (5,5) | `0010110011` |
| 10 | 11 | 6 | 465 | 600 | (6,5) | `00101100110` |
| 11 | 13 | 7 | 733 | 993 | (7,6) | `001001110010` |
| 12 | 14 | 7 | 1035 | 1550 | (7,7) | `0010011100101` |
| 13 | 15 | 8 | 1393 | 2245 | (7,8) | `00100111001011` |
| 14 | 16 | 8 | 1840 | 3138 | (8,8) | `001001110010110` |
| 15 | 17 | 9 | 2422 | 4386 | (9,8) | `0010011100101100` |
| 16 | 18 | 9 | 2830 | 5595 | (9,9) | `00100111010011001` |
| 17 | 19 | 10 | 3091 | 6785 | (9,10) | `001011001110100101` |
| 18 | 20 | 10 | 3081 | 7670 | (10,10) | `0010110011101001100` |
| 19 | 22 | 11 | 2781 | 8085 | (11,11) | `00110010111000101101` |
| 20 | 23 | 12 | 2201 | 7787 | (12,11) | `001001110010110001101` |
| 21 | 24 | 12 | 1576 | 6676 | (12,12) | `0010011100101100011011` |
| 22 | 26 | 13 | 1042 | 5529 | (13,13) | `00100111010011100110100` |
| 23 | 27 | 14 | 625 | 4191 | (14,13) | `001001110100110001101001` |
| 24 | 28 | 14 | 338 | 2840 | (14,14) | `0011010011101001101010010` |
| 25 | 30 | 15 | 187 | 1923 | (15,15) | `00100011101001011100011011` |
| 26 | 31 | 16 | 96 | 1182 | (16,15) | `001000111010010111000101101` |
| 27 | 32 | 16 | 37 | 617 | (16,16) | `0010110001110110100011001011` |
| 28 | 33 | 17 | 8 | 250 | (17,16) | `00110100111010010001110100101` |
| 29 | 34 | 18 | 1 | 89 | (18,16) | `010010111000101101000111010010` |
| 30 | 36 | 18 | 0 | 28 | (18,18) | `0100101110001011010001110100101` |
| 31 | 37 | 19 | 0 | 6 | (19,18) | `00101101000111010010111000101101` |
| 32 | 39 | 20 | 0 | 0 | (19,20) | `001011010001110100101110001011011` |

For every word $F_w\ge\lceil P_w/2\rceil$, so $f_{\rm rank}\ge\lceil\mathrm{prk}/2\rceil$. Every row through 28 has a witness with the two color scores differing by at most one and attaining the minimum sum. This proves equality throughout that interval. At the earlier endpoints, up to color exchange, dimension 10 has one reversal pair, 18 has four $(10,10)$ words, 21 has two self-complementary reversals of scores $(12,12)$, and 24 has one reversal pair of scores $(14,14)$. All are listed by the checker. The 706 comparison to the **chain** lower bound $\lceil(n+1)/2\rceil$ is a different question. It holds with equality exactly at $0,\ldots,10,12,14,16,18$, since $\mathrm{prk}(19)=22$ forces $\mathrm{prk}(n)\ge n+3$ thereafter.

### The palindrome

For `010010111000101101000111010010` the two supports are

$$
\begin{aligned}
S_0&=\{0,2,3,5,9,10,11,13,16,18,19,20,24,26,27,29\},\\
S_1&=\{1,4,6,7,8,12,14,15,17,21,22,23,25,28\}.
\end{aligned}
$$

On the chain through $S_0$ replace the two unit steps at each of $(9,10,11)$ and $(18,19,20)$ by the two incomparable unit blocks of a square. Each square contributes one extra middle set. For $S_1$ do the same at $(6,7,8)$ and $(21,22,23)$. All earlier blocks lie below all later blocks. These give $16+2=18$ and $14+2=16$ by hand. The two exact searches exclude larger models.

At $n=29$, a word with sum at most 34 has excess at most four. There is exactly **one** such word after fixing the first letter, and its sum is 34. The only other raw possibility is its complement, with exchanged scores. A maximum at most 17 would imply sum at most 34, hence would have to occur in that pair. Neither qualifies. This proves $\mathrm{prk}(29)=34,\ f_{\rm rank}(29)=18>17$. In particular the conclusion does not follow merely from finding an unbalanced minimizer. The palindrome equals its reversal and has 30 bits because 29 is the dimension.

At $n=30$ no word has sum at most 35. The 28 surviving words at excess five all have sum 36, including the requested balanced extension. At 31 the six survivors all have sum 37, with both $(17,20)$ and more balanced score pairs represented. At 32 the empty frontier excludes every sum at most 38. The direct witnesses finish both objectives by the ceiling bound.

### Models for independent reproduction

An entry `w/d` means weight `w` and decimal predecessor mask `d` on the previously listed blocks, starting with bit zero. The model lists below, each with an indicated base size, are sufficient for direct lower-bound checks. Enumerate all block subsets $I$, retaining precisely those for which every selected block's mask is contained in $I$. The checker also verifies the maximizing upper bound by exhaustive search.

```text
A   2/0 1/1 2/3 4/7 1/15 1/15 2/63 3/127 2/255 1/511 1/511 4/2047 2/4095 1/8191 2/16383
B   3/0 2/1 1/3 1/3 4/15 2/31 1/63 2/127 4/255 1/511 1/511 2/2047 3/4095
C   3/0 2/1 1/3 1/3 6/15 7/7 2/63 7/7
D   1/0 2/1 6/3 1/7 6/15 7/1 7/3
E   2/0 1/1 2/3 4/7 1/15 1/15 2/63 3/127 2/255 1/511 1/511 4/2047 2/4095 1/8191 3/4095
```

| Word | Color 0, model and base | Color 1, model and base | Sum | Maximum |
|---|---|---|---:|---:|
| $w_{29}$ | A at 0, 18 ideals | B at 1, 16 ideals | 34 | 18 |
| $w_{30}=w_{29}1$ | A at 0, 18 ideals | C at 1, 18 ideals | 36 | 18 |
| $w_{31}$ | D at 0, 19 ideals | A at 2, 18 ideals | 37 | 19 |
| $w_{32}=w_{31}1$ | D at 0, 19 ideals | E at 2, 20 ideals | 39 | 20 |

## 9. Other claims and adversarial controls

**Growth.** Disjoint coordinate blocks with one shared rank endpoint yield Budnitz (3),
$$
P_w(k)+P_{T^kw}(m)\le P_w(k+m)+1.
$$
Indeed, the second family's sets contain the whole first block, so cross pairs are comparable. At most one set in one color can be duplicated. This proves Proposition 7 by telescoping the prefix differences. The independent checker verifies all $31\cdot32/2=496$ subintervals of $w_{30}$ with minimum step 1. Applying (3) twice around a one-coordinate block gives the weaker disjoint-rank inequality $\mathrm{prk}(k+1+m)\ge\mathrm{prk}(k)+\mathrm{prk}(m)$. All 465 submitted pairs and the extension through 32 pass. For each jump $11,19,22,25,30,32$, the gap over the best proper split is one with either convention.

By definition $\Gamma=\sup_n\mathrm{prk}(n)/(n+1)\ge39/33=13/11$. By (3), $q(n)=\mathrm{prk}(n)-1$ is superadditive in the dimension. Iteration gives $\mathrm{prk}(32k)\ge38k+1$. Dividing by $32k+1$ and taking $k\to\infty$ gives **$\Gamma\ge19/16$**. Equivalently use Theorem 6 at 32. The analogous bounds from 19 and 30 are $21/19$ and $35/30$. None is a literature record.

**The 9/7 comparison in C07.** A lower bound on the larger of two numbers does not alone lower-bound their sum by twice that bound. The hardcoded comparison in line 1121 needs the **paired** prefix statement of Budnitz [4]. I checked the earlier certified source of that paired statement, lines 104-124. Every word through rank 89 has a prefix $h\ge1$ with $7(P_w(h)-1)\ge9h$. Apply this to the word of Theorem 6 with $P_w(h)\le\Gamma h+1$.

A separate local CPU replay of [4] gave 2,083,563 visited nodes, 1,041,782 terminal prefixes, four leaves at depth 89, none still active, and scaled Kraft sum $2^{89}=618970019642690137449562112$. For reproducibility, its lower score starts with the population, tries every interior shared-endpoint split, and tries the products $2v(S\cap(S-a))$ and $3v(S\cap(S-a)\cap(S-b))$ for positive distinct shifts below the span, skipping intersections of sizes below 2 and 3 respectively. These products use a disjoint chain factor of ranks $0,a$ or $0,a,b$. At spans 7 and 9 it also takes 8 if the support contains the full-span spectrum $\{0,1,2,4,5,7\}$ or $\{0,1,2,5,6,9\}$ respectively, or its reflection. These are the ideals of $a<b,\ c<b,\ c<d$ with weights $(1,2,1,3)$ and $(1,3,1,4)$. Translate each nonempty support to zero, cap the lower score at 122, fix rank zero, branch both ways and stop at the first positive $h$ meeting the paired test. This supplementary comparison is separate from the delivered Python proof of the dimension-32 result.

### Controls T01-T08

| Control | Audit |
|---|---|
| T01 | The depth-12 path gives $2P_{12}-1>1.34453$, below $7/5$. This excludes the proposed smaller **abstract** cap. |
| T02 | At $\alpha=1,\ R=1/8$, $P_d=(9/8)^d$ grows exponentially, not linearly. At $\alpha=5/4,\ R=1/2$, $S_2=8/5$ rejects the depth-two tail estimate, but $S_5=512/625<1$. The product converges. The actual positive-row cap with terminal ceiling $1/2$ is at most $2/5$ in this example. |
| T03 | On the two open vertices of lengths $1,9/8$ with rates $1/8,1/2$ and edge weight 1, $T(\rho n^\circ)=11/16>P-1$. With expenses $0,27/16$ one gets $19/8=3P_1-1$. Scaling the lengths gives integers. This is an abstract test. |
| T04 | Nonzero terminal expense $U_t=n_t$ is allowed by (7) in isolation and adds exactly $P_6 n_o$ on a tight path. The actual network uses zero. |
| T05 | Through $j=4201$, the sums from 1 and 4096 are $30(1-1/4202)$ and $30(1/4096-1/4202)$. Their difference illustrates the need for the support proof. |
| T06 | The first strict gap is the uniqueness argument in §8. |
| T07 | Two **disjoint** two-point chains with weights $(2,5)$ and $(5,2)$ yield the multiset $0,2,5,7,7,7,9,12,14$. The code comment misses one 7. Exhausting all offsets and nondecreasing antichain weights with prefix and suffix chains gives 8. Both full solvers give 9. For `0111` the color-1 mask 14 must be translated to 7 or reflected. Its true score is 4. An isolated call to the original `F_capped(14,10**9)` returned 8 because the shortcut assumes zero. The original trap never calls the invalid direction. The production inputs meet the precondition. |
| T08 | Closing the 706 table under disjoint-rank concatenation gives 33 at dimension 30. Shared endpoints already give $22+13-1=34$ from dimensions 19 and 11. Repeated shared concatenations also give 34. The gain over that stronger extrapolation is two. |

**C08.** The direct uncapped oracle finds $(66,12)$ for Thue-Morse and $(24,8)$ for Rudin-Shapiro on 21 ranks, versus $\mathrm{prk}(20)=23$. The ranks $0,3,6,9,12,15,18$ are a **seven-term** progression with six steps. Six disjoint 3-blocks supply 64 sets. The direct model also accounts for the other two. The alternating example uses ten disjoint pairs and gives a Boolean cube of size 1,024, a lower bound as claimed.

## 10. Reproduction and limits of certification

The independent verifier is `verify_erdos_1183_certified.py` in this study directory. From this directory, the following commands produce the full JSON record on stdout. The original program writes beside itself, so I ran byte-identical copies in separate temporary directories and compared the regenerated artifacts with the originals. The new verifier writes only stdout.

```sh
python3 -I -B verify_erdos_1183_certified.py
python3 -I -O -B verify_erdos_1183_certified.py
python3 -I -B -W error verify_erdos_1183_certified.py
```

On Python 3.14.8 all three invocations exited zero. The three stdout streams compared byte-identically with `cmp`, with zero stderr bytes in every mode. The computation took 41.042-41.164 seconds, including the independent word search, brute-force comparison, construction of families, 1,620 small numerical DAG cases, and 14,794 prefix-cost cases. It makes no ten-second claim. AST inspection found zero bare assertions, floating-point literals or `float` references. Integer masks, exact rational operations and explicit exceptions keep all tests active under optimization.

| Artifact | SHA-256 |
|---|---|
| Certified source verifier (audit input) | `f426af4200b54b929853c37506ace9d446b4c71d4ba53d88eb82e1ec42577ae8` |
| Packaged verifier `verify_erdos_1183_certified.py` | `a5687af0ccbf08c1edae341632b5623be4a6f50f9ad254836d4ebc07d1225253` |
| Verifier stdout, all three modes, byte-identical, 20,318 bytes | `cc13d0012a67e32e6d5fd50ea74b51e21f1eaedbcb7e00a668205528c3da5470` |

**State comparison.** I also ran a temporary instrumented copy of the original search through 32 with excess five, and recorded its excess-four search. For reproducibility change only the outer excess constant and dimension bound in `run_exhaustive_emax4`, and log the sorted tuples of each completed `nxt`. For each $n\ge1$ in increasing order, sort by the integer word with bit $i$ at rank $i$. Each line is `n w v0 v1` in decimal, with single spaces and a final LF. Exclude the initial state at zero. For the independent run filter its exact excess-five states to the desired threshold. Both full logs agreed byte-for-byte, **including both color scores**.

| Excess bound | Rows | SHA-256 |
|---|---:|---|
| 4 | 26,436 | `43785a148f6010c86823692c308ccd00d7a49c9a2263b980c57a8cad5f859b02` |
| 5 | 72,921 | `4984ad37b621019c9e2f22431b30fce352c54bfbadc2a20609d7bb1ab1fee49d` |

**Adversarial cache replay.** A separate local harness visited every odd mask from 131071 down to 1 with one shared fresh instance of the original solver. For population $b$ it queried caps $b-1,b+1,b,b+1$, in order. It compared the exact value if within cap and the strict overflow condition otherwise to Method II stopped at $b+2$. All 262,144 calls passed. The original reversal routine also passed on every single-bit vector at each width 1 through 36, 666 cases. Its table and shift operations act independently on the bits.

The state digests are post-computation regression checks. The checker computes all scores and survivors from scratch. It never uses a digest to merge or eliminate states. Separate checks reconciled the JSON's original cache sizes (13,039 exact, 13,400 lower), all nine C06 rows by the new direct oracle, the original product endpoints, printed floor ratios, upward coefficient roundings and extremal lists. The original JSON reflects the program's results accurately within its stated live range. Its fields `height_induction_exact`, `finite_lemma5_theta1024_verified` and `structural_floor_2_verified` describe finite tests or arithmetic examples, and cannot supply their missing universal arguments. Those arguments and the hypotheses for the repaired construction are in §§2-6.

**Release scope.** Use the all-dimension construction statements with the fixed-cutoff quantifier, the corrected abstract T0 additive term, the restricted meaning of sharpness and the rank-only finite conclusions. Withdraw the original implication from a generic stop, the unqualified floor, and any suggestion that an upper witness alone established a minimum at 31 or 32.
