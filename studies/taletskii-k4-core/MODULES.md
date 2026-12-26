# Degree-five clique components with arbitrary degree-four wiring

Let every degree be 4 or 5, and let H be the graph induced by the degree-five
vertices. Write t = 2^(1/4). Suppose each component of
H is a clique of size at most five, or K6 minus an edge. Then

    D4 ≤ t^|H| i,

strictly if H is nonempty. Here |H| counts vertices.
Thus Φ ≤ 1 with equality precisely for 4-regular graphs in this family.
No restrictions on the arrangement of degree-four vertices or on connectivity
are needed. The statement concerns the potential on surplus graphs.
The original average-degree hypothesis within this band already forces
4-regularity.

## Switching one component

Count complements of dominating sets. A selected degree-four vertex forbids
all its neighbors. Among the selected vertices of H, the allowed induced
degree is at most one. A switch replaces this last condition on one
component by independence. The initial count is D4 and the final count is i.
All intervening families are closed under deletion of selected vertices.

For a clique of size n under consideration, give each admissible outside
configuration equal weight with the clique empty. Let S_j be the set of
degree-four neighbors of clique vertex j, and B_j the event that all of S_j
are vacant (unselected). Write p_j = Pr(B_j). The ratio of counts before and
after the switch is

    1 + sum_{i<j} Pr(B_i and B_j) / (1 + sum_i p_i).

Indeed, the extra choices are precisely the available pairs. For bounds
L_i ≤ p_i ≤ U_i and Pr(B_j | B_i) ≤ C_ij, it suffices to check

    sum_i max(L_i c_i, U_i c_i) - 2α < 0,
    c_i = sum_{j != i} C_ij - 2α.

This bounds twice the numerator of the extra term minus twice α times
its denominator, giving switch cost < 1 + α.

K1 needs no switch. K2 costs at most 4/3 by fixing the outside and counting
its zero, one or two available vertices. In K6 minus an edge, only the two
nonadjacent endpoints have outside neighbors. With zero, one or two endpoints
forbidden, the respective counts are (22,8), (16,6), (11,5) before and
after switching. No triple is permitted. The cost is at most 11/4.
Both nontrivial costs are strictly below t^n.

## Small cliques

A degree-four vertex x adjacent to m vertices of the target clique has at
most 4−m remaining neighbors. Even after conditioning other vertices to be
vacant, its vacancy probability lies between 1/2 and
q_x = 2^(4−m)/(1+2^(4−m)). For the lower bound erase x. For the upper bound
erase its remaining neighbors and insert x, with at most 2^(4−m) preimages
from the configurations avoiding x. Write Q(S) for the product of the q_x
over S. Successive conditioning gives

    L_i = 2^(-|S_i|), U_i = Q(S_i), C_ij = Q(S_j minus S_i).

For K3 and K4 the companion enumerates all multisets of nonempty columns
of the clique-to-outside incidence matrix, each row having sum 6−n.
There are respectively 39 and 139 cases. With α = 1/2 and 1,
respectively, the maximum tested left sides are −19/243 and −22/27.
The fourth powers of 1+α are at most 2^n. This individual K3 or K4
comparison also works with any other components
of H still present.

## Five-clique estimate

Switch K3, K4 and K6 minus an edge first. During the K5
switches keep K2 unswitched. Delete each such internal edge for the duration of the K5 switches.
Both endpoints can always coexist if their other neighbors permit, so
this does not change the counted family. All degrees, neighborhoods and
groups below refer to this graph. The endpoints now behave exactly like
ordinary degree-four vertices. Switch K2 last.
During each K5 switch call the ordinary vertices (including these K2
vertices) zero vertices. All remaining nonzero modules outside the target
are K1, K3, K4 or K6 minus an edge with independence imposed, and
K5 with either constraint. Every edge incident to a zero vertex enforces independence.

Each target vertex has one outside neighbor called its site. The
multiplicities m_y of the distinct sites y sum to 5, each between 1 and 4.
Remove the target. Let a = 8/9 and q(R) = R/(1+R). To bound vacancy of site
y, optionally force a single different site f vacant. Write N for the
neighborhood **within the sites**, b = 4−m_y−|N(y)|, and ε = 1 if f is
specified, 0 otherwise. Define

    W = (1+a^(3−ε))^b,
    R = W × product_{z in N(y), z != f} (1+a^(3−m_z−[f adjacent to z])),

where W is increased to max(W,5) if b = 3. A condition involving an unspecified f
contributes zero. The baseline vacancy bound is q(R). We first prove
it when no K1 or K3 occurs and then bound the correction for those
two types using their unused switch budget.

### Proof of the baseline vacancy bound

Temporarily delete y as well as f if specified. The ratio of all remaining
configurations to those avoiding every remaining neighbor of y is the
odds of vacancy of y in the original conditioned model. To bound this
ratio, force successive groups of these neighbors vacant. At each step
compare all configurations still available with those additionally
avoiding the group. Use the connected components among zero neighbors
first, then the groups of nonzero neighbors in each outside module.

For a zero neighbor z let r be its remaining degree after deleting the
target, y and f. In the absence of any other forced neighbors, the odds
of z being selected are at most a^r. Indeed, after deleting z these odds
are the probability all r neighbors are vacant. Expose those vacancies
in sequence. Each next zero neighbor has at most three remaining neighbors
and hence vacancy probability at most a. A nonzero neighbor w also has
vacancy probability at most a, as follows.

* In an outside K5, the only external neighbor of w was z. Given the exterior,
  w is available and its inclusion probability is at least 1/6. With k ≤ 4
  available mates the fractions are 1/(2+k) or
  (1+k)/(2+2k+binom(k,2)).
* In K6 minus an edge, w is an endpoint and is available. At most eight
  independent sets are possible, including the singleton w.
* In K4, w has just one further external neighbor. Delete the whole K4 and
  consider the uniform remaining family. The probability w is available is
  p ≥ 1/2. Restoring the K4, its inclusion probability is at least
  p/(4+p) ≥ 1/9 since at most three other vertices and the empty choice
  contribute to its avoidance.

These arguments allow any previously forced vacancies other than w itself.
If h neighbors of z are already forced vacant, apply the same argument to
the r−h others for the bound a^(r−h).

A singleton group therefore costs ≤ 1+a^r. For a connected group of two
zero neighbors with remaining degrees r,s, the cost is at most 3 by
erasing the group. If one degree is at most 2 this is at most
(1+a^r)(1+a^s). Otherwise both equal 3 and the cost is at most 1+2a²,
by treating one neighbor as vacant when the other is selected. For a
connected triple the cost is at most 5, enough if any degree is at most 2.
If all are 3, a triangle costs at most 4, and for a path the selection
of just the middle vertex costs at most a relative to all three vacant.
Thus the cost is at most 4+a ≤ (1+a³)^3. In all cases the product of
1+a^r suffices. Here r = 3−m_z−[f adjacent to z] for site z, and
r ≥ 3−ε otherwise.

For g nonzero neighbors in a common outside module (1 ≤ g ≤ 3), delete
that module and take expectation in the remaining family, preserving
previously forced vacancies. All g vertices are available if their
other external neighbors permit. Write T for the number of available
module vertices outside this group. A K4 group costs at most
1 + g/(1+(4−g)/4), since each other vertex has two outside neighbors
and is available with probability ≥ 1/4. In K6 minus an edge the four
internal vertices are always available, and the ratio is at most 8/5.

In K5, all g are available and e = E[T] ≥ (5−g)/2. Independence gives
a cost 1+g/(1+e). Under the relaxed constraint the cost is

    1 + (g(1+e) + binom(g,2)) / (1+e+E[binom(T,2)]).

Conditional on availability of any one outside-group vertex, each other
such vertex is available with probability at least 1/2, since this only
conditions on vacancy. Therefore E[binom(T,2)] ≥ (4−g)e/4. Substituting
this lower bound gives an expression decreasing in e, so use e = (5−g)/2.
In each case for g = 1,2 the cost is ≤ (1+a³)^g, and for g = 3 it is ≤ 5.
A group of three uses all b = 3 neighbors outside the sites. Multiplication
over the groups proves the claimed bound.

### Finite comparison with the baseline bounds

Use L_i = 1/2 and U_i = q(R) for the site of i without f. For C_ij use 1
if the sites agree, otherwise use q(R) for the site of j with the site
of i forced vacant. Enumerate each nondecreasing partition of 5 with parts
≤ 4 and each labeled simple graph on the sites with degrees at most 4−m_y.
Relabeling sites and clique vertices covers every possible boundary.
The 841 cases give maximum left side −125502347/2685049500 for α = 1378/1000.
Since (2378/1000)^4 < 32 this suffices in the absence of K1 and K3.

### Corrections for K1 and K3

Call K1 and K3 small modules. Each edge from a small module of order n
to a zero vertex z supplies one direct factor at z and one indirect
factor at each of the at most three zero neighbors of z. Only factors
at sites are used. Put v = 1+a³. Use the following multipliers.

| n | Direct d | Vacancy cap b for a small-module neighbor | Indirect h = (1+b/a)/2 |
|---|---|---|---|
| 1 | 2/v | 16/17 | 35/34 |
| 3 | (9/5)/v | 12/13 | 53/52 |

The vacancy of a target site y is bounded by q(R times the product of
its factors), with the same option of conditioning on another vacant
site. To see this, first revisit the zero-neighbor groups. In the
argument for z's selection odds, a K1 neighbor now has at most four
remaining neighbors. A K3 neighbor has just two remaining external
neighbors, hence availability probability p ≥ 1/4 after deleting K3.
The independent K3 gives inclusion probability at least p/(3+p) ≥ 1/13.
Thus in the singleton bound 1+a^r each small-module neighbor can replace
one a by b. This increases the factor by at most h each time since the
product inside 1 plus that product is at most one. For connected pairs
and triples the original product already suffices. In the full-degree
pair case use 1+2(16/17)^2. For the full-degree path use 4+(16/17)^2
by bounding the choice of one endpoint alone, which has two remaining
neighbors outside the path. The companion checks both comparisons.

For a group of g nonzero neighbors from one small module, K1 costs at
most 2. A K3 group costs at most 1+g/(1+(3−g)/8) since each other vertex
has three external neighbors. For g = 1 this is 9/5, and for g = 2,3
the cost already fits v^g. Thus the direct factors suffice.

### Summing the corrections, including sites shared by several switches

Use the full factors in each K5 comparison. A site y that can receive
any factor uses at least one incident edge for a small module or for a
zero neighbor. Its total multiplicity in all K5 switches is at most
three. For its multiplicity m in the current switch let

    ρ_m = (1+a²)^(3−m).

Then R ≥ ρ_m with or without the optional forced site. With f specified,
at least 3−m factors remain, each at least 1+a². Without f, use
(1+a³)^(4−m) ≥ ρ_m.

For x ≥ 1 and r ≥ ρ_m ≥ 1,

    q(rx) − q(r) = r(x−1)/((1+r)(1+rx)) ≤ (x−1) ρ_m/(1+ρ_m)².

Thus let δ_y be ρ_m/(1+ρ_m)² times the sum of x−1 over the factors
at y, or zero if none apply. Both its single-site and conditional
vacancy upper bounds increase by at most δ_y. Vacancies at sites
distinct from the conditioning site always have the crude cap a.

First cap each actual p_i and each actual conditional probability
at the baseline U_i and C_ij, respectively. The resulting doubled
gap is at most the verified negative margin. Put

    S = sum of p_i over clique vertices with site different from y,
    A_m = m−1 + (5−m)a − 2α.

Restoring the p_i with site y adds at most m A_m δ_y. Restoring
each conditional probability with y as the site whose vacancy is
tested adds nothing for coincident sites, and a total of at most
m S δ_y for the remaining terms. These estimates can be applied
to every site, restoring the p_i first. The ratio of the switch cost
to 1+α is therefore at most one plus the sum over sites of

    m(A_m+S) δ_y / (2(1+α)(1+m/2+S)),

using p_i ≥ 1/2 in the denominator for vertices with site y. Since
0 < A_m < 1+m/2 this increases with S. Take S = (5−m)a and bound
one plus the sum of the resulting nonnegative terms by the product
of one plus each term. This charges each factor x at y a multiplier
1+k_m(x−1) where

    k_m = m(m−1 + 2(5−m)a − 2α) ρ_m /
          (2(1+α)(1+m/2+(5−m)a)(1+ρ_m)²).

The companion checks k_1 ≤ 0.033, k_2 ≤ 0.0742 and k_3 ≤ 0.104 by
rational arithmetic. Put u = x−1, so 0 ≤ u ≤ 1/5. Across all switches
the three partitions of total multiplicity three give upper bounds

    (1+0.033u)³, (1+0.033u)(1+0.0742u), 1+0.104u.

Smaller multiplicities can be padded with parts of size one. Each
expression is at most 1+cu with c = 108/1000. Expand the polynomials
and check at u = 1/5 after subtracting one and dividing by u.
This bounds the total cost of each original factor at each site.

Finally, each small module of order n has n(6−n) external edges.
With B_1 = 1 and B_3 = 3/2 for their own switches, the companion checks

    ( B_n ((1+c(d−1))(1+c(h−1))³)^(n(6−n)) )^4 < 2^n

for n = 1,3. This accounts for every correction while leaving each
small module strictly under budget. Multiplication now proves the claim.

## Replay

Run `python3 -I -B -W error verify_modules.py`. The script checks the finite
rational inequalities. The counting and conditioning arguments above are
mathematical proofs, not formalized by the script.
