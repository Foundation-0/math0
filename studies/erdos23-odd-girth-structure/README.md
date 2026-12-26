# Odd-girth bipartization beyond the fixed certificates

Write $D_2(G)$ for the fewest edges whose removal leaves a bipartite graph.
A cut pays exactly for the edges with both endpoints on the same side.
Let $g=2k+1$ and write $W$ for total vertex weight in weighted statements.
For a simple graph on $N$ vertices with odd girth at least $g$,
[Füredi and Simonovits, Conjecture 14.12](https://arxiv.org/pdf/1306.5167#page=84)
asks for $D_2\le N^2/g^2$ when $g\mid N$. Blowing each vertex up into
$g$ copies makes this equivalent to the bound for all $N$. A cut lifts
to the copies, and sampling a representative from each class proves the
reverse inequality after dividing by $g^2$.

**The unrestricted sharp bound remains open here for $k\ge6$ and for
$k=2$ ([Erdős Problem 23](https://www.erdosproblems.com/23)).** The results
below are partial. The main all-$k$ result at the conjectured constant
is a **fractional** cover. For unit weights the explicit edge charges are
$$
y_{uv}=\min\left\{1,\frac N{g^2}\left(\frac{1}{\deg u}+\frac{1}{\deg v}\right)\right\}.
$$
They sum to at least one on each odd cycle and to at most $N^2/g^2$
over all edges. An integral cover would give the desired cut. The two
optima can differ, as the [subdivided $K_5$](Packing.md#why-the-general-cut-problem-remains)
shows. In the equality results below the extremizers are complete
blow-ups of $C_g$ with equal class sizes for nonempty graphs with unit weights.

| Scope | Result | Verification |
|---|---|---|
| Every $k\ge2$, all graphs of odd girth at least $g$ | [Sharp fractional cover and harmonic degree inequality](Harmonic.md), [equality](Packing.md) | Written marking argument, [Lean arithmetic](Harmonic.lean), [Lean implication from marks to cover](MarkCover.lean), [finite tests](check_harmonic.py) |
| Every $k\ge2$, graphs mapping into any graph of odd girth at least $g$ without an odd $K_5$ signed minor, including planar targets | [Sharp weighted cut bound and equality](Packing.md) | Written proof using Guenin's theorem |
| Every odd $g\ge5$, fractional optimum or integral optimum on the preceding target class | [Linear edit stability](FractionalStability.md), including an integral result from near equality in the fractional problem | Written proof |
| Every odd $g\ge9$ with fractional optimum at least $(1-1/(4g))W^2/g^2$ or a $g$-cycle seen twice by all but $W/(2g)$ mass | [Sharp weighted cut and equality, linear edit stability](CycleCore.md) using [a linear harmonic gap on longer cycles](LongGap.md) | Written proof, [Lean radius lemma](CycleCore.lean) and [integer polynomial checks](check_harmonic.py) |
| Every odd $g\ge5$, preimages of subdivisions with every core path of length at least six and odd girth at least $g$ | [Sharp weighted cut bound](Resistance.md) with no minor condition | Written proof by effective resistance |
| Every $k\ge1$, all graphs of odd girth at least $g$ | $D_2\le 5N^2/(4k^2)$ | [Lean graph theorem](Bipartization.lean), including the layer estimate and the Boolean cut |
| Every $k\ge6$, same graphs | [Stronger uniform bound](Uniform.md) with leading coefficient $\arccos(13/200)^2/2\approx1.134$ in units of $N^2/k^2$ | Written proof, [Lean](UniformCore.lean) for three integer inequalities only |
| Every $k\ge6$, graphs mapping to any generalized Andrásfai graph $F_{\ell,k}$ | [Sharp weighted bound and equality](Circular.md) | [Lean threshold and cut](Circular.lean), written reduction and equality |
| Every $k\ge9$, graphs of odd girth at least $g$ mapping to $C_{g-2}$ | [Sharp weighted bound and equality](CycleTarget.md), also linear stability for both circular classes | Written proof, [Lean](CycleWindow.lean) for the local inequalities |
| Every $k\ge2$, graphs mapping to the Möbius ladder $M_{4k}$ | [Sharp bound and equality](Ladder.md) | [Lean](Ladder.lean) gives a Boolean cut on every integral weighted ladder. Lifting and equality are written |
| $k=3,4,5$, all graphs of odd girth at least $g$ | [Linear edit stability](Stability.md) and equality, including $g=11$ | Written proof with independent integer checks of [five-point](Five.md) and [four-point](K5.md) certificates |
| Every odd $g\ge7$ | [Local sharp bound](Stability.md) under a degree concentration hypothesis | Written proof |

The two circular hypotheses have different scopes. [Subdividing a tetrahedron](CycleTarget.md)
can separate the strict circular threshold from a homomorphism to $C_{g-2}$.
[Longer subdivisions](Packing.md#beyond-the-two-circular-hypotheses) exclude
even that homomorphism. The packing argument covers those examples.

## Where the proof stops

For $g\ge9$, [a stronger degree inequality](LongGap.md) and a
[family of cuts around a cycle](CycleCore.md) show that any counterexample
to the integral bound must have fractional minimum strictly below
$(1-1/(4g))N^2/g^2$. On every $g$-cycle more than $N/(2g)$ vertices
would have fewer than two neighbors. These conclusions use only the odd
girth condition. In addition, [the low-degree set](CycleCore.md#a-degree-test-without-finding-a-cycle)
$\{v:\deg(v)<(2/g-1/(2g^2))N\}$ would have to contain more than
$N/g$ vertices. For [every optimal coloring](Packing.md#an-exact-routing-criterion-for-equality-of-the-two-optima)
less than a $1-1/(4g)$ fraction of the monochromatic demands could
be routed simultaneously on the crossing edges. The earlier [stability argument](FractionalStability.md)
also works at $g=7$ with the narrower threshold $1-1/(4g^2)$, and
gives smaller edit constants in that range.
At $g=5$ the [Kneser graph example](Rounding.md) rules out rounding the
explicit harmonic charges to a distribution of cuts that respects every
edge probability. That example uses a different cost vector for separation
and does not violate the total product-cost bound.

The [single-root layer calculation](LayerLimit.md) has an exact asymptotic
limit of $\pi^2/8$ in units of $N^2/k^2$. The obstruction is already
visible on an odd cycle. Deleting a ball leaves a path, but the induction
reserves a positive budget for that path even though its true cost is zero.
[Integer profiles](Obstruction.md) checked in [Lean](Profile.lean) show
that adding aggregate degrees, edge counts and a terminal triangle-free
constraint still does not force the desired inequality. These obstructions
are specific to the stated inequalities.

## What changes with k

[#309](https://github.com/Foundation-0/math0/pull/309) uses five samples,
three colours, seven cut rows and six positive semidefinite blocks in its
[Lean proof](https://github.com/Foundation-0/math0/blob/8cee03834ed45f8728ea92480e0ea1c59e6d2eff/studies/erdos23-odd-girth-7-sharp/Erdos23EndToEnd.lean). Shortest positive
walk length, truncated at $k-1$, turns short odd cycles into forbidden
triangles of colours. [#310](https://github.com/Foundation-0/math0/pull/310)
retains five samples and adds a fourth colour for $k=4$. Our checks use
its version of both five-point certificates. Its one-root square controls
degree fluctuations. [#311](https://github.com/Foundation-0/math0/pull/311)
uses four samples, five colours and the labels of a minimizing cut. An
optimal mixture makes the same-side degree stationary. We show that its
two-root squares control degrees even for arbitrary labels. A perturbation
of the weights then gives the missing concentration at $k=5$.

The common implication for all three cases is that sufficiently small
degree deviations let us classify vertices by which large classes they
touch. A cut then charges the irregular vertices only for their edges
to other exceptional vertices. This gives a linear edit estimate regardless
of how slowly degree deviations were proved to vanish.

The short-walk rules extend verbatim to larger $k$.
[Splitting a cycle class](Split.md) gives an exact formula for the
kernel dimensions forced on the two-root squares in the #311 approach.
All ten root blocks in #311 attain the resulting rank caps. At $k=6$
there are 3,126 orbits of which 295 must be tight. An exploratory
numerical search produced no exact certificate or infeasibility proof.
At each new value one still needs positive semidefinite matrices,
cut coefficients and a proof of the signs on every orbit. We have
no induction for those objects.
The two uniform estimates use distance balls and their complements instead.
The stronger estimate retains the same degree of a vertex across different
choices of the root, a constraint used in
[#314, Section A](https://github.com/Foundation-0/math0/blob/cb552937d910743cadfef218e9b02415925641ad/studies/odd-girth-uniform-bound-and-cut-redundancy/REPORT.md).
That study gives coefficient $1152/577$ in units of $N^2/k^2$.
[Komlós, Covering odd cycles](https://doi.org/10.1007/BF01215920)
already established the order $O(N^2/k^2)$.

At $k=2$ the [original Lean proof](https://github.com/Foundation-0/math0/pull/309)
has a separate result under an upper bound of $N^5/60000$ five-cycles.
The local stability argument here uses the exclusion of five-cycles,
and the proof for long circular runs needs $2k-1\ge11$. Neither applies
to general triangle-free graphs. The ladder and packing results above
do have $k=2$ specializations.

## Reading the Lean statements

`OddGirth.bipartize_odd_girth` takes symmetric Boolean adjacency and
excludes odd closed walks of lengths $1,3,\ldots,2k-1$. This is exactly
the required condition on simple graphs, since splitting a repeated
vertex of an odd closed walk yields a shorter odd closed walk in one piece.
The wrapper `OddGirth.odd_girth_bipartization` proves the same result
directly from looplessness, symmetry and the exclusion of simple odd cycles.
Use a list of all vertices once. The theorem counts **ordered** monochromatic
pairs, so $2k^2$ times its cost at most $5N^2$ gives the displayed bound.
The proof of `cheap_layer` compares cumulative ball sizes with
$(60t^2-13t^4+t^6)/48$ at $t=i/k$ using integer inequalities.

`OddGirth.Ladder.ladder_cut` takes $2k$ columns of two nonnegative integer
weights each, extended by swapping the two rows after one turn. It pays for
each rung and both rail edges to the next column, including the twist.
Given a homomorphism, take cell weights equal to the preimage sizes. Pull
back the Boolean colouring of the ladder. Each charged cell pair contributes
at most its product to the original graph. This proves the sharp bound
for these preimages, including $k=2$. Rational weights follow by scaling,
real weights by continuity of a minimum over finitely many cuts.

`OddGirth.Prism.thresholdCut` takes a list of positive integral weights
and sectors in order of increasing within-sector coordinate, with all
$m$ sectors represented, $m$ odd and $m\ge11$. It finds a prefix split
and a periodic Boolean cut paying at most $W^2/(m+2)^2$ for the full
weighted prism. The passage from the strict circular hypothesis to this
input and the equality analysis are in [Circular.md](Circular.md).

## Replay

Run from this directory with Python 3.9+ (standard library) and Lean 4.33.1
(the repository pin). All Lean files are standalone.

```sh
python3 -I -B -W error check_five.py
python3 -I -B -W error check_equality.py data/ERDOS23_K5_CERT.json
python3 -I -B -W error check_split.py
python3 -I -B -W error check_structure.py
python3 -I -B -W error check_cycle.py
python3 -I -B -W error check_cycle_nine.py
python3 -I -B -W error check_harmonic.py
lean Harmonic.lean
lean MarkCover.lean
lean CycleCore.lean
lean Bipartization.lean
lean Profile.lean
lean UniformCore.lean
lean Ladder.lean
lean Circular.lean
lean CycleWindow.lean
```

Expect 127 and 777 orbits with degree constants 650 and 2942, followed
by 1,359 labelled-cut orbits, 190 tight, and ten degree estimates. The
split check recomputes the forced ranks for $3\le k\le10$. The
structure check exercises the circular cut construction on 272 weighted
templates, the numerical inequalities on 995 layer profiles and the
routing example on 14 subdivisions.
The cycle check tests seam and flip charges on the full allowed cell
pairs at selected orders, then computes odd girth and possible endpoint
assignments for both tetrahedron examples. The additional arithmetic checker
verifies the constants, identities and possible positions of failed centers.
The harmonic checker recomputes both sets of polynomial bounds and checks
the proposed cover on all 612 labelled triangle-free nonbipartite graphs
on six vertices and 42 cycle and hub examples, each under two weightings.

The bundled certificates are from #310 and #311, with provenance and hashes
in the corresponding notes and scripts. No checkout of those branches
is necessary.

For an optional clean kernel replay, repeat with each Lean module name.

```sh
out=$(mktemp -d)
name=Circular
lean -DwarningAsError=true -o "$out/$name.olean" "$name.lean"
(cd "$out" && LEAN_PATH=. leanchecker --fresh -v "$name")
```

OpenAI Codex developed these extensions and the independent checking code.
The author sessions replayed the source verifiers and checked the new
arguments. There is no independent human acceptance or claim of priority.
Only the stated Lean results have kernel coverage.
