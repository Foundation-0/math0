# Logarithmic independence by deterministic cuts in neighborhoods

The target is the upstream challenge repository at revision `a2bbc6fd79ca59f967fa6599169d1e688ca75185`, `lean/ComparatorChallenges/CliqueFreeLog.lean:11-16`.

```lean
theorem logarithmic_independence_bound (r : ℕ) (hr : 4 ≤ r) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
        G.CliqueFree r → 2 ≤ averageDegree G →
        c * (Fintype.card V : ℝ) * Real.log (averageDegree G) / averageDegree G ≤
          (G.indepNum : ℝ) := by
```

**Provenance and status.** This is a formalization of a known result. Earlier reading included the logarithmic independence manuscript and part of its formal reduction. The potential, neighborhood growth, vertex splitting and independent set argument are indebted to that work. The proof here uses a deterministic perturbation and a modified volume for successive cuts. This allows all original edges to survive each split. The full declaration is proved in [CliqueFreeLog.lean](CliqueFreeLog.lean) using the local modules, starting from Mathlib. The formal dependencies of this theorem are propositional extensionality, classical choice and quotient soundness.

Write $n=|V|$, $d=2|\mathcal E|/n$ for edge set $\mathcal E$, and $\alpha(G)$ for the maximum size of a pairwise nonadjacent vertex set. By finiteness this is `indepNum`, including zero when there are no vertices. In lines 7-9 of the target, real division at zero gives average zero for $n=0$, so $d\ge2$ forces $n>0$. A forbidden clique means $r$ distinct pairwise adjacent vertices. Logarithms are natural.

We use these constants, in order to make uniformity in $G$ explicit.
$$
 C=4r+10,\qquad K=100C^2+1,\qquad A=6+3K=9+300C^2,
$$
$$
 H=2(e^{128}+A),\qquad Q=6H+A,\qquad
 B=H/3,\qquad D=3+3B/2,\qquad c=1/(32D).
$$

## 1. Weights and the variational identity

For real vertex weights $w$ define
$$
 w(S)=\sum_{v\in S}w_v,\qquad
 M(w)=\sum_{\{u,v\}\in \mathcal E}w_uw_v,\qquad
 T(w)=\sum_{\{u,v,z\}\text{ a triangle}} w_uw_vw_z .
$$
Both graph sums use unordered sets. The neighborhood $N(v)$ is open, so it excludes $v$. Define $s_v=w(N(v))$. For nonnegative $w$ let
$$
 F_G(w)=\sum_v w_v(1-\log w_v)-M(w),\qquad F_G^*=\max_{w\ge0} F_G(w),
$$
where $0\log0=0$. With all but the $v$ coordinate fixed the varying term is $t(1-\log t-s_v)$. Its derivative for $t>0$ is $-\log t-s_v$, so the unique maximum is at $e^{-s_v}\in(0,1]$, where the value exceeds that at zero. Thus clipping every coordinate above one to one cannot decrease the objective. Continuity on the compact unit cube gives a global maximum, and every maximizer satisfies
$$
 0<w_v\le1,\qquad -\log w_v=s_v. \tag{1}
$$
The empty graph has $F_G^*=0$. At a maximizer $w$ and any nonnegative vector $q$ we have
$$
 0\le F_G(w)-F_G(q)
  =\sum_v\big(q_v\log(q_v/w_v)-q_v+w_v\big)+M(q-w). \tag{2}
$$
Indeed, expansion of $M(q)-M(w)$ gives $M(q-w)$ plus $\sum_v(q_v-w_v)s_v$, and (1) combines the latter with the logarithms. When $q_v=0$ the corresponding summand in (2) is $w_v$.

### Coordinate proof used in the formal reduction

The cube maximum suffices even for arbitrary nonnegative comparison vectors. For fixed neighbor sum $s$ put $p=e^{-s}$. At $t=0$ the coordinate term is zero, strictly less than $p$. For positive $t\ne p$, multiply $\log(p/t)<p/t-1$ by $t$ to obtain $t(1-\log t-s)<p$. Thus every cube maximizer satisfies (1). Starting from any nonnegative vector, replace coordinates larger than one by their current coordinate optima, one at a time. Each step increases the objective and reduces by one the number outside the cube. This proves global maximality. In `CliqueFreeStationary.lean` the function `cross` is the oriented sum
\[
 C(w,q)=\sum_{v}w_v\sum_{x\in N(v)}q_x.
\]
Exchanging the endpoints gives symmetry, so $C(w,w)=2M(w)$ and changing one coordinate gives exactly the coordinate term above. Formula (2) follows by expanding $C(q-w,q-w)$. Setting weights to zero outside a vertex subset gives the induced graph potential, since every other summand vanishes.

## 2. A deterministic estimate for edges between sets

Write $e_w(S,J)=\sum_{v\in S}w_v w(N(v)\cap J)$. This counts oriented edges, hence includes both orientations of edges in $S\cap J$. We claim that every maximizer on a $K_r$-free graph satisfies
$$
 x\ge1,\quad w(S),w(J)\le e^x
 \quad\Longrightarrow\quad
 e_w(S,J)\le Cx w(S)+e^{-x}. \tag{3}
$$

Fix such $S,J,x$ and put $L=e^x$ and $\delta=e^{-4x}$. Let $A_0$ consist of vertices in $S$ whose neighbors in $J$ have weight greater than $Cx$. Suppose $w(A_0)\ge e^{-2x}$. Start with $U=A_0$. Whenever some $v\in U$ has neighbors of weight greater than $\delta w(U)$ in $U$, replace $U$ by $N(v)\cap U$. Each replacement reduces the excluded clique size by one since $v$ can be adjoined to any clique in the new set. There cannot be $r$ replacements because the empty set is always a clique of size zero. At termination, writing $m=w(U)$,
$$
 e^{-(4r+2)x}\le\delta^r w(A_0)\le m\le L,\qquad
 w(N(v)\cap U)\le \delta m\le1\quad(v\in U).
$$
Put $J'=J\setminus U$. The second inequality gives $e_w(U,J')\ge(Cx-1)m$ even when the original sets overlap. Also $e_w(U,U)\le\delta m^2$ and $e_w(J',J')\le L^2$.

Put $k=L^3/m$. In (2) take $q=(1+k)w$ on $U$, zero on $J'$, and $w$ elsewhere. The vertex sum is at most $km\log(1+k)+w(J')$, since $\log(1+k)\le k$. The quadratic term is
$$
 \tfrac12\big(k^2 e_w(U,U)+e_w(J',J')\big)-k e_w(U,J').
$$
Now $1\le k\le e^{(4r+5)x}$, so $\log(1+k)\le(4r+6)x=(C-4)x$ by $2\le e^x$. Using $k^2\delta m^2=L^2$, (2) implies
$$
 (Cx-1)L^3\le(C-4)xL^3+L+L^2.
$$
This contradicts $(4x-1)L^3\ge3L^3>L+L^2$. Thus $w(A_0)< e^{-2x}$. The vertices in $A_0$ contribute less than $e^{-x}$ to $e_w(S,J)$ and the others contribute at most $Cxw(S)$. This proves (3), formalized as `good_max` in [CliquePerturb.lean](CliquePerturb.lean).

## 3. Reducing the neighborhood weights

We now require just $0<w_v\le1$, symmetric adjacency, and (3). These properties constitute `Good` in [CliqueWeights.lean](CliqueWeights.lean). Define
$$
 c_{uv}=w(N(u)\cap N(v)),\qquad h_u=e_w(N(u),N(u))=\sum_{v\in N(u)}w_v c_{uv}.
$$
Use the ordered edge and triangle masses
$$
 E=\sum_u w_u s_u=2M,\qquad F=\sum_u w_u h_u=6T. \tag{4}
$$
Here $F$ without a subscript counts triangles, while $F_G$ is the potential. The equalities to twice the unordered edge mass and six times the unordered triangle mass use the absence of loops, which holds in the original simple graph and is preserved by the construction. Choose a first vertex and order the others. For arbitrary symmetric neighborhoods, only the ordered sums are used in the proof of the bounds. For $x\ge128$, assume $s_u\le L=e^x$ for all $u$. We will split the graph into copies of its vertices, retaining all edges and obtaining
$$
 s'_b\le e^{x/2}\quad\text{for all new vertices }b,\qquad
 E'=E,\qquad F\le F'+(6F+AE)/x . \tag{5}
$$
The formal induction only needs $E'\le E$.

### 3.1 Exceptional incidences

Set $R=\lceil x^3\rceil$ and define
$$
 S_0(v)=N(v),\qquad
 S_{i+1}(v)=S_i(v)\cup\{y:w(N(y)\cap S_i(v))>x^{-8}/L\}.
$$
For any set $S$, $\sum_y w_y w(N(y)\cap S)=\sum_{z\in S}w_zs_z\le Lw(S)$. Thus
$$
 w(S_R(v))\le L(1+L^2x^8)^R\le e^{9x^4}.
$$
Indeed $10\log x\le x/2$ for $x\ge128$ by $\log(x/128)\le x/128-1$ and $\log 2<4/5$, the latter from $1+4/5+(4/5)^2/2>2$. Consequently $x^8\le x^{10}\le e^{x/2}$, $1+L^2x^8\le 2L^3\le L^4$, and $R\le 2x^3$.

Call $(u,v)$ exceptional if $u\in N(v)$ and $w(N(u)\cap S_R(v))>x^{10}$. For fixed $v$ let $B_v$ be the set of such $u$. We claim
$$
 e_w(B_v,N(v))=\sum_{u\in B_v}w_uc_{uv}\le K s_v/x. \tag{6}
$$
For $s_v\le1/x$ the left side is at most $s_v^2$. Otherwise (3) with parameter $9x^4$ gives
$$
 x^{10} w(B_v)\le e_w(N(v),S_R(v))\le9Cx^4s_v+e^{-9x^4}\le10Cx^4s_v,
$$
since $Cx^4s_v\ge1$. In particular $x^2 w(B_v)\le10Cs_v$. Apply (3) with parameter $x$ to $B_v,N(v)$, using $e^{-x}\le 1/x^2\le s_v/x$. This gives (6) since $10C^2+1\le K$. Exchanging the order of summation, the sum of $w_uw_v c_{uv}$ on all exceptional incidences is at most $KE/x$. This is `growth` in [CliqueGrowth.lean](CliqueGrowth.lean).

### 3.2 Choosing groups inside each neighborhood

Fix a center $u$. For $J\subseteq N(u)$ define
$$
 \nu(J)=\sum_{z\in J}w_z\max(c_{uz},1/x).
$$
The common-neighbor masses always refer to the graph before cutting. In particular $\nu(N(u))\le h_u+s_u$. Start with $U=N(u)$. While some nonempty $J\subseteq U$ satisfies
$$
 w(J)\le x^{10},\qquad e_w(J,U\setminus J)\le \nu(J)/x, \tag{7}
$$
record $J$ as one group and remove it from $U$. Each step removes at least one vertex, so the process terminates. The sum of weights of edges crossing from each removed group to vertices still present then is at most $(h_u+s_u)/x$ by disjointness.

Write $U$ for the final remainder. We claim that every $v\in U$ gives an exceptional incidence $(u,v)$. Otherwise $w(N(u)\cap S_R(v))\le x^{10}$. Since $w_v\le1$, failure of (7) for the singleton $\{v\}$ gives
$$
 w(N(v)\cap U)\ge w(N(v)\cap (U\setminus\{v\}))>
 \max(c_{uv},1/x)/x\ge x^{-2}.
$$
Hence $J_i=U\cap S_i(v)$ has $\nu(J_0)>x^{-3}$. Each $J_i$ for $0\le i\le R$ is nonempty and weighs at most $x^{10}$. By failure of (7), $e_w(J_i,U\setminus J_i)>\nu(J_i)/x$. For $i<R$ the part going outside $J_{i+1}$ is at most
$$
 \sum_{y\in U\setminus S_{i+1}(v)}w_y w(N(y)\cap S_i(v))\le w(U)x^{-8}/L\le x^{-8}.
$$
The rest goes to $J_{i+1}\setminus J_i$ and is at most $\nu(J_{i+1}\setminus J_i)$ because $J_i\subseteq N(u)$. Thus
$$
 \nu(J_{i+1})>(1+1/x)\nu(J_i)-x^{-8}\ge (1+1/(2x))\nu(J_i).
$$
Use $\nu(J_i)\ge\nu(J_0)>x^{-3}$ and $x^{-8}\le x^{-3}/(2x)$. Integrating $1/(1+t)$ gives $\log(1+t)\ge t/2$ for $0\le t\le1$. Therefore $\nu(J_R)>x^{-3}e^{x^2/4}$. But $\max(c_{uz},1/x)\le e^x$, so $\nu(J_R)\le e^x x^{10}$. This contradicts $x^2/4>x+13\log x$ by $\log x\le x-1$ and $x\ge128$.

Put each vertex left in $U$ into a singleton group. Write $f_u(v)$ for the group assigned to $v\in N(u)$. Let $L_u$ be the sum of $w_vw_z$ on **ordered** adjacent pairs $v,z\in N(u)$ in different groups. Charge both orientations of an edge at the first removal of a group containing an endpoint. For edges entirely in the remainder, charge each orientation to its first vertex. The proved exception property yields
$$
 L_u\le 2(h_u+s_u)/x+\sum_{v:(u,v)\text{ exceptional}}w_v c_{uv}.
$$
This is `groups` in [CliqueGroups.lean](CliqueGroups.lean), using `sparse_step_exists` from [CliqueFreeCuts.lean](CliqueFreeCuts.lean).

### 3.3 Splitting all vertices

Take vertices $(u,J)$, of weight $w_u$, for all vertices $u$ and all subsets $J$ of the old vertex set. Unused copies remain isolated. Each old edge $uv$ contributes one edge between $(u,f_u(v))$ and $(v,f_v(u))$. This yields a bijection on ordered edges under first-coordinate projection and preserves $E$. The neighbors of a copy project injectively into its group, of weight at most $x^{10}\le e^{x/2}$. Any two new vertex sets project to sets of no greater weight, and the edges between the sets project injectively to edges between their images with weights unchanged. Thus (3) persists with the same constant. For the first term of its upper bound use $Cx\ge0$.

An old ordered triangle survives if and only if at each of its three centers the other two vertices have equal assigned groups. That condition gives three consistent copies and each lifted edge has already been fixed. The sum over ordered triangles failing the condition at the first center equals $\sum_u w_uL_u$. Cyclically rotating the ordered triangle gives the same bound at each other center. Consequently
$$
 F-F'\le 3\sum_u w_u L_u\le 3(2(F+E)+KE)/x=(6F+AE)/x.
$$
This proves (5). The projection and the three counts are formalized in [CliqueSplit.lean](CliqueSplit.lean).

## 4. A uniform bound through repeated splitting

For $x\ge128$ put $b(x)=H-Q/x$. This is at least $e^{128}$, since $H=2(e^{128}+A)$ and $Q=6H+A$. For each $x=128\cdot 2^j$ we prove that $s_u\le e^x$ for all $u$ implies $F\le b(x)E$. At $j=0$ this follows from $c_{uv}\le e^{128}$ in (4). At a successor, apply (5) and induction at $x/2$ to obtain
$$
 (x-6)F\le xF'+AE\le (x b(x/2)+A)E
 =\big((x-6)b(x)-6Q/x\big)E\le(x-6)b(x)E .
$$
Division by $x-6>0$ proves the step. Finiteness supplies a large enough $j$, including when the vertex set is empty. Since $b(x)\le H$, (4) gives
$$
 6T\le H(2M),\qquad T\le B M . \tag{8}
$$
This proves the uniform estimate used by [CliqueDyadic.lean](CliqueDyadic.lean) and [CliqueFreeLog.lean](CliqueFreeLog.lean). The auxiliary geometric sum in `dyadic_triangle_bound` is unnecessary for this induction.

## 5. Independent sets

Let $\Delta\ge3$ be any real upper bound for all degrees. We prove by induction on the number of vertices that
$$
 \alpha(G)\ge F_G^*/(D\log\Delta)
$$
for $K_r$-free graphs, keeping $\Delta$ fixed. The case $n=0$ holds directly. Otherwise choose a maximizing $w$ and write $W=\sum_v w_v>0$. From $\log t\le t-1$ at $t=\Delta w_v$ and (1),
$$
 \Delta W-n\ge n\log\Delta-\sum_v s_v
 \ge n\log\Delta-\Delta W,
$$
since $\sum_v s_v=\sum_v\deg(v)w_v$. Thus $W\ge n/\Delta$ because $\log\Delta\ge1$. Here $e<3$ follows by summing the exponential series with $j!\ge2^{j-1}$ for $j\ge2$, strictly for $j\ge3$. Applying the logarithm inequality to $1/(\Delta w_v)$ and multiplying by $w_v$ gives
$$
 2M=\sum_v w_vs_v\le W(\log\Delta-1)+n/\Delta\le W\log\Delta.
$$

For $A_v=\{v\}\cup N(v)$, use $q=0$ on $A_v$ and $q=w$ elsewhere in (2). Then
$$
 L_v:=F_G^*-F_{G-A_v}(w|_{V\setminus A_v})=w(A_v)+M_{G[A_v]}(w).
$$
Summing with weights $w_v$ yields
$$
 \sum_v w_v L_v=\sum_v w_v^2+2M+\sum_v w_v^2s_v+3T
 \le W+(4+3B)M\le W D\log\Delta .
$$
For the equality, an edge lies inside $A_v$ precisely when $v$ is either endpoint or a common neighbor. The inequality uses $w_v\le1$ and (8). Thus $L_v\le D\log\Delta$ for some $v$. Maximizing on the remaining induced graph gives $F_{G-A_v}^*\ge F_G^*-D\log\Delta$. This graph still excludes the clique and has degrees at most $\Delta$. We can adjoin $v$ to any of its independent sets. The induction follows from
$$
 \alpha(G)\ge1+\alpha(G-A_v)
 \ge 1+F_{G-A_v}^*/(D\log\Delta)\ge F_G^*/(D\log\Delta).
$$

Put $t=\log\Delta$ and use constant trial weights $p=t/(2\Delta)$. Since each edge contributes twice to the sum of degrees, $|\mathcal E|\le n\Delta/2$. Hence
$$
 F_G^*\ge np(1-\log p-\Delta p/2)
 =np(1+3t/4-\log(t/2))\ge np\,t/4,
$$
using $\log(t/2)\le t/2-1$. Thus $\alpha(G)\ge n\log\Delta/(8D\Delta)$.

Finally let $d\ge2$ be the average degree in the statement. The sum of all degrees is $nd$, so at least $n/2$ vertices have degree at most $2d$. Their induced graph $H$ still excludes $K_r$, has degrees at most $2d\ge3$, and every independent set in it is independent in $G$. Consequently
$$
 \alpha(G)\ge\alpha(H)\ge\frac{|V(H)|\log(2d)}{16Dd}
 \ge\frac{n\log d}{32Dd}=c\,\frac{n\log d}{d}.
$$
The constants were fixed from $r$ alone, and $c>0$, as required.
