# Six-point pricing for Erdős #23 and the Clebsch obstruction

**Conditioning on an induced matching recovers the Clebsch minimum of $1/32$.** With all four-root types priced separately and unlabelled flag squares imposed, the six-point relaxation has supremum $R_6$ satisfying

$$
\frac1{25}=0.04
< L=\frac{11671}{250000}=0.046684
\le R_6 \le U=\frac{1439239867102465721211261}{30829263991528490352508928}
<0.046684212<\frac3{64}=0.046875.
$$

The interval has width less than $0.000000212$. The lower endpoint comes from a 74-orbit probability law. It fails an independence identity required of every fixed graph. The upper endpoint gives a deletion bound for every triangle-free graph. Neither endpoint is claimed to be the exact optimum. The graph lower bound remains $1/25$.

## Problem and normalization

Erdős #23 asks whether every triangle-free graph $G$ on $n$ vertices can be made bipartite by deleting at most $n^2/25$ edges. With vertex probabilities $x_v$, define

$$
\rho=2\sum_{uv\in E}x_ux_v,\qquad
P(c)=\sum_{uv\in E}x_ux_v[c(u)=c(v)],\qquad F=\min_{c:V\to\{0,1\}} P(c).
$$

Each edge occurs once. For uniform weights $F=D_2(G)/n^2$, where $D_2$ is the minimum deletion count. Equivalently, the certificate gives $\operatorname{MaxCut}(G)\ge |E|-Un^2$. The balanced complete blow-up of $C_5$ has $F=1/25$ and $\rho=2/5$. A cut constant on each class suffices because the cost is affine in the fraction of each class on one side. The odd cycle forces one uncut interface and one suffices.

## Why the old tests stop at Clebsch

Use $\mathbb F_2^4$ with generators $S=\{1,2,4,8,15\}$ in binary notation. Adjacency means XOR difference in $S$. The only nonempty dependence among them is the sum of all five. Thus the graph is triangle-free, with 40 edges, degree 5, density $5/16$ and independence number 5. Its character eigenvalues are $5,1,-3$ with multiplicities $1,10,5$. For a sign vector $z$ the number of monochromatic edges is $20+z^TAz/4\ge8$. Parity on mask 7 attains 8, so the maximum cut has size 32 and the true price is $8/256=1/32$.

Mix parities on masks 7 and 1 with probabilities $3/4$ and $1/4$. They give one and three same-side neighbours at every vertex. The prices $1/32$ and $3/32$ average to $3/64$, with expected same-side degree mass $3/32=2f$ at the proposed value $f=3/64$. The radius-one test also passes since $(5/16)^2\ge 2f(5/16)$. The original competitor minima are

| Choice of roots and rule | Least price on Clebsch |
|---|---:|
| Nonadjacent pair, ternary biases | $135/2816$ |
| Adjacent pair, ternary biases | $27/512$ |
| Four independent roots, one common Boolean rule | $215/4096$ |

All exceed $3/64$. For an edge, a random root has endpoint adjacency bits $10,01,00$ with counts $5,5,6$. Taking the fourth tensor power averages out the edges among the roots. The verifier compares branch and bound with all 81 ternary rules per pair type and 32,768 Boolean rules up to sign.

The mixture has price variance $3/4096$. Requiring zero variance excludes that mixture. A single cut with mask `0x18e7` still has 12 monochromatic edges and at most two same-side neighbours at each vertex. Random translations preserve its cost and restore pointwise stationarity. There is even a constant-price witness at $135/2816$. Take 11 clones per vertex, flip bits 0 and 1 of the mask-7 parity labelling, then flip one clone of vertex 6. The cost is $1485/176^2$. Translations and cyclic clone shifts give the required degree average. Both constructions use suboptimal cuts.

## The induced matching rule

Draw four ordered roots independently, allowing repeats, and condition on exactly the edges $03,12$ among them. This is one ordering of $2K_2$. Give a vertex sign $+1$ if it sees exactly two roots and $-1$ otherwise. Two more independent draws score an edge. The conditioning event has positive probability on Clebsch.

Translate the first root to zero and write the fourth as $c\in S$. Write the remaining generators as $a,b,d,e$. The six vertices adjacent to neither endpoint of $0c$ are the pair sums of $a,b,d,e$. Two such sums are adjacent precisely when the pairs are disjoint, since then their difference is $c$. Thus the other edge has endpoints $a+b,d+e$ after renaming. There are $16\cdot5\cdot6=480$ ordered choices.

The four generators other than $c$ form a basis. The roots are $0,a+b,d+e,c$ with $c=a+b+d+e$. The eight words of odd basis weight each see exactly two roots. Each odd word has a unique neighbour in each of the pairs $\{0,c\}$ and $\{a+b,d+e\}$, since its Hamming distances to the two members of each pair are 1 and 3 in some order. The roots themselves see one, and the other four even words see none. Hence the rule cuts every edge in the four basis directions and leaves exactly the eight edges in direction $c$. This meets the spectral lower bound for every eligible tuple. It forces $F\le1/32$ on the Clebsch marginal, including balanced clone blow-ups. A translated optimal parity cut attains equality.

## The six-point relaxation

The variables describe a probability law on triangle-free graphs on six draw positions with a side label at each position. The law is invariant under position permutations and global label reversal. There are 5,789 adjacency masks, 1,031 orbits before reversal and 538 after it. The unlabelled marginal has 38 orbits. Define $R_6$ by maximizing the proposed price $f$ over the following tests, varying $\rho$.

1. Impose normalization and edge probability $\rho$. For each of the 35 unlabelled five-position types with one distinguished position, the joint probability of the type and a monochromatic edge from that position to the sixth equals $2f$ times the type probability.
2. Require $\mathbb E[M_{12}M_{34}]=4f^2$ for the monochromatic edge indicators $M$. The first test gives $\mathbb E M_{12}=2f$. For iid draws with a common random labelling this equation is precisely $\operatorname{Var} P(c)=0$.
3. Include the three original competitor families and every Boolean rule conditional on each induced four-root type. A rule depends only on adjacency to the ordered roots. Ternary biases $-1,0,1$ allow a fair coin at zero. For an event $H$ on the roots and endpoint masks $i,j$, the row is
   $$
   \mathbb E[1_H\,1_{xy\in E}(1+s_i s_j)]\ge4f\,\Pr(H).
   $$
   The factor four accounts for ordered endpoints and the sign equality indicator. The undivided row remains valid for absent events.
4. Require positive semidefiniteness of the unlabelled flag matrices for 0, 2 and 4 shared ordered roots. Split the remaining positions into two equal groups and record the induced type on the roots and each group, ignoring edges between groups. Each matrix records joint type probabilities for a specified root graph. There are 44 blocks including all root labellings.

For a fixed graph, independent extensions conditional on the actual roots give the square inequalities. For ternary rules draw one sign per vertex, independently with the indicated mean. Endpoints of an edge are distinct, so the expected price satisfies the displayed row. The stationarity equations hold at an unconstrained maximum over vertex weights on the positive support. Indeed, unless a mixture of active minimum cuts has constant expected same-side degree mass, separation gives a simplex tangent improving every active price. Averaging over the vertices fixes the constant at $2F$. No density endpoint multiplier is needed for the upper bound below, which uses only tests 3 and 4.

### Pricing and the exact upper certificate

The oracle accumulates nonnegative edge weights $w_{ij}$ by endpoint masks. It minimizes $\sum w_{ij}(1+s_i s_j)$ by branching on masks up to global sign. For each unassigned mask it minimizes the diagonal and the interactions with assigned masks together. Dropping the remaining nonnegative cross terms gives a valid lower bound for pruning. A zero-diagonal ternary coordinate can be pushed to an endpoint by linearity. A violated rule adds a row to the probability LP, or a column to its dual.

The seven root representatives have masks $0,1,3,7,12,13,30$ in lexicographic pair order starting at bit zero. The certificate uses five priced rules with masks $3,7,0,1,13$ and 33 positive multiples of flag squares. **The matching rule separates Clebsch directly.** The uniform bound uses other root types, with the matching type still present among the squares.

For each six-vertex representative $g$, sum over all 720 permutations. Let $D_h(g)$ count orders of root type $h$, and let $C_{h,s}(g)$ sum $1+s_i s_j$ on those orders whose final pair is an edge. For a flag vector $u$, let $Q_u(g)$ sum $u_i u_j$ over orders with the specified root graph and extension types $i,j$. The `conditioned` section of `six_flag_squares.json` gives positive integer multipliers $\alpha,\beta$ and the corresponding rules and vectors. Form

$$
A_g=\sum_r\alpha_r C_r(g)+4\sum_u\beta_u Q_u(g),\qquad
B_g=4\sum_r\alpha_r D_{h_r}(g).
$$

The exact check gives $B_g>0$ for all 38 masks and $\max_g A_g/B_g=U$. Every feasible law has $f\,\mathbb E B_g\le\mathbb E A_g\le U\,\mathbb E B_g$. This proves the upper bound without a density restriction or any numerical solver assumption.

### A non-Clebsch ghost below $3/64$

The `masses` array gives all 38 marginal numerators in increasing canonical mask order, summing to $10^{13}$. The `lift` array gives 74 indices in the verifier's orbit order. Solving the 38 marginal equations, 35 stationarity equations and one second-moment equation at $f=L$ gives 74 strictly positive masses. The verifier rechecks the equations, the original pricing families and every conditioned type. All 44 unlabelled matrices have positive pivots. The density is $4320901249043/15000000000000$. The smallest conditioned price, on the three-edge star, is $4070075932607/87183528532284>L$. The matching price is $1607307776897/34360860245520$.

For edge indicators $E_{ij}$ this law has

$$
\mathbb E[E_{12}E_{34}]-\rho^2
=\frac{62680306140642491584151}{225000000000000000000000000}>0.
$$

Disjoint draw pairs in a single weighted graph are independent. This positive excess proves that the witness is a pseudo-distribution. No new extremal graph is identified. Enforcing the missing equality would exclude this particular law.

## What the original pricing system proves

Removing the conditioning on four-root graphs changes the answer substantially. The following comparisons retain the labelled variance equation.

* **With unlabelled squares at $\rho=5/16$**, the optimum is $135/2816$. Let $N_g=720-48|E(g)|$ and let $C_g$ be the nonedge rule $(-1,1,1,1)$ in units of $1/720$ as returned by `Model.cut`. The `fixed` certificate expresses $135N_g-2816C_g$ as a positive combination of 35 squares, the indicator of mask 692 and $16|E(g)|-75$. The final term averages to zero at this density. Equality forces all 37 expectations to vanish. Adding normalization gives a nonsingular system, so the clone witness determines the unique unlabelled marginal. The positive density coefficient also gives the same upper bound for $\rho\ge5/16$.
* **With unlabelled squares and variable density**, `window` expresses $uN_g-C_g$ as 37 positively weighted squares. The exact rational coefficient recovered by elimination satisfies $48047775/10^9<u<48047776/10^9$. This certificate alone leaves the $3/64$ obstruction in place.
* **Without squares**, the original pricing LP has the algebraic ceilings below. The printed degree-eight polynomials, in ascending coefficient order, and these open isolating intervals specify the exact values. Each run uses six generated rules including the initial constant, five active rules and 41 positive masses.

| Density cap | Feasible rational probe at the cap | Isolating interval for the ceiling |
|---|---:|---|
| $3197/10000$ | $28/425$ | $(65883625269464,65883625269465)/10^{15}$ |
| $5/16$ | $241/3696$ | $(65205639333393,65205639333394)/10^{15}$ |

For the LP check, fix a candidate $f$ in the equations and maximize the competitor floor $T/720$. Fraction-free elimination and interpolation reconstruct primal and dual vectors. The verifier checks their polynomial identities, isolates a unique zero of $T-720f$ and proves feasibility by coefficient signs after mapping the interval to the positive half-line. It prices every family on every transformed coefficient. Both attaining laws have negative degree variance, since the expected wedge count is less than $60\rho^2$.

The dual also excludes larger feasible prices away from the interpolated basis. At the root $f$ and cap $d=a/b$, normalize the dual by its common denominator. Write $y_d,y_i,y_H$ for the density, stationarity and disjoint monochromatic pair multipliers, and $Y_0,Y_1$ for the sums of nonedge and edge cut multipliers. Testing this dual on a putative law with $\rho\le d$ and $f'>f$ gives

$$
720(f'-f)\le b(\rho-d)\bigl(15y_d+720f'(Y_0-Y_1)\bigr)
+b(f'-f)\bigl(60\max_i y_i+180(f'+f)y_H\bigr).
$$

The 30 ordered distinguished pairs give the factor 60. The first term is nonpositive by the checked signs. The fair coin gives $f'\le d/4$, and the verifier checks $b(60\max_i y_i+90d\max(0,y_H))<720$. This is a contradiction. These are ceilings for the specified LP equations. A constrained graph maximum at a density endpoint need not satisfy unmodified stationarity.

## Cone duality and its limit

A completely positive matrix is a sum of $vv^T$ with $v\ge0$. Its dual cone consists exactly of copositive matrices $H$, since $\langle H,vv^T\rangle=v^THv$. A doubly nonnegative matrix is positive semidefinite and entrywise nonnegative. Conditional iid extension matrices are completely positive by conditioning on the graph, labelling and actual roots and averaging outer products of the extension probabilities. This remains true for all the Clebsch witnesses, even with their suboptimal labels. The pricing oracle optimizes a linear functional over the convex hull of the permitted sign products $ss^T$. The Clebsch obstruction is a restriction on available cuts. It cannot be explained by failure of complete positivity of those flag matrices.

**A separate exact separation exists inside the original LP.** At $(\rho,f)=(5/16,3/64)$ the verifier constructs a 52-orbit law. Its least nonedge, edge and unconditional four-root prices are $378800/7141769$, $820505/14283538$ and $12436125/228536608$. Condition on an induced ordered path $0,1,2,3$ with all root labels one. Both extensions have label zero. Group their adjacency masks as $\{0\},\{1,8\},\{2,4\},\{5,10\},\{9\}$. The grouped joint matrix is $G/19$ where $G=VV^T$ and

$$
V=\begin{pmatrix}
1&0&0\\1&1&-1\\0&1&0\\0&1&1\\1&0&1
\end{pmatrix}.
$$

The full block splits each group uniformly. The first three rows are independent and $G$ is entrywise nonnegative. Put $H=J-2A(C_5)$ in this group order, with $J$ all ones. For $x\ge0$,

$$
x^THx=(\textstyle\sum_i x_i)^2-4\sum_i x_i x_{i+1}\ge0.
$$

Indeed, at fixed total mass, shifting the mass of two nonadjacent support vertices onto the one with larger neighbour sum cannot decrease the edge sum. Iterate to an edge or singleton and apply the two-variable product bound. Thus $H$ is copositive, yet $\langle H,G\rangle=-1$. This proves rank-three $\mathrm{DNN}\setminus\mathrm{CP}$ membership. Grouping preserves complete positivity, so the ungrouped block fails it too.

There are two limits to this connection. The 52-orbit law already fails the degree variance test. It does not witness a gap for the strengthened relaxation. Also the spectral comparison acts on the entrywise square. With $v^{\otimes2}=vv^T$ the verifier checks

$$
G\circ G=\operatorname{diag}(0,5,0,1,1)+(0,0,0,1,1)^{\otimes2}
+\tfrac12\sum_{v\in W}v^{\otimes2},
$$

where $W$ consists of the four nonnegative vectors $(1,2,0,0,0)$, $(0,2,1,0,0)$, $(0,0,1,2,0)$ and $(1,0,0,0,2)$. Thus $G\circ G$ is completely positive. The rank-three separation alone does not transfer a spectral violation or establish an equivalence between pricing and copositivity.

## Reproduction

Keep `verify_braid_b_exact.py` beside `six_flag_squares.json`. Numerical pricing supplied candidate columns for the conditioned certificate. The replay uses only the Python standard library, integers and `fractions.Fraction`. It reconstructs the original LP bases and checks the saved conditioned bounds without rerunning numerical discovery.

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_braid_b_exact.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_braid_b_exact.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_braid_b_exact.py
```

On CPython 3.14.8 all three R4 runs exited 0 with empty stderr and byte-identical 1,730-byte stdout. Each rejected 19 mutations across 16 distinct failure modes, including changed rule signs, dual weights, flag pivots, variance, polynomial identities and the Horn pairing. The stdout SHA-256 is `91835c9494e5c598af83f3d639022733a83a97f4dc513f97ca24ae5b99ef85d8`.
