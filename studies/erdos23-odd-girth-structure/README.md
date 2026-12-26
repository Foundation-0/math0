# Odd-girth bipartization beyond the fixed certificates

Write $D_2(G)$ for the fewest edges whose removal leaves a bipartite graph.
A cut pays exactly for the edges with both endpoints on the same side.
Let $g=2k+1$. For a simple graph on $N$ vertices with odd girth at least $g$,
[Füredi and Simonovits, Conjecture 14.12](https://arxiv.org/pdf/1306.5167#page=84)
asks for $D_2\le N^2/g^2$ when $g\mid N$. Blowing each vertex up into
$g$ copies makes this equivalent to the bound for all $N$. A cut lifts
to the copies, and sampling a representative from each class proves the
reverse inequality after dividing by $g^2$.

**The unrestricted sharp bound remains open here for $k\ge6$ and for
$k=2$ ([Erdős Problem 23](https://www.erdosproblems.com/23)).** The results
below are partial. Equality at the sharp bound means a complete blow-up of
$C_g$ with equal class sizes, for nonempty graphs in the stated classes.

| Scope | Result | Verification |
|---|---|---|
| Every $k\ge1$, all graphs of odd girth at least $g$ | $D_2\le 5N^2/(4k^2)$ | [Lean graph theorem](Bipartization.lean), including the layer estimate and the Boolean cut |
| Every $k\ge6$, same graphs | [Stronger uniform bound](Uniform.md) with leading coefficient $\arccos(13/200)^2/2\approx1.134$ in units of $N^2/k^2$ | Written proof, [Lean](UniformCore.lean) for three integer inequalities only |
| Every $k\ge6$, graphs mapping to any generalized Andrásfai graph $F_{\ell,k}$ | [Sharp weighted bound and equality](Circular.md) | Written proof, including an explicit obstruction to dropping the hypothesis |
| Every $k\ge2$, graphs mapping to the Möbius ladder $M_{4k}$ | [Sharp bound and equality](Ladder.md) | [Lean](Ladder.lean) gives a Boolean cut on every integral weighted ladder. Lifting and equality are written |
| $k=3,4,5$, all graphs of odd girth at least $g$ | [Linear edit stability](Stability.md) and equality, including $g=11$ | Written proof with independent integer checks of [five-point](Five.md) and [four-point](K5.md) certificates |
| Every odd $g\ge7$ | [Local sharp bound](Stability.md) under a degree concentration hypothesis | Written proof |

## Where the proof stops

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
three colours and a finite sum of cut costs and squares. Shortest positive
walk length, truncated at $k-1$, turns short odd cycles into forbidden
triangles of colours. [#310](https://github.com/Foundation-0/math0/pull/310)
retains five samples and adds a fourth colour. Its one-root square controls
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

The short-walk rules extend verbatim to larger $k$. The actual positive
semidefinite matrices, cut coefficients and signs on every orbit still
need a proof at each new value. We have no induction for those objects.
The two uniform estimates use distance balls and their complements instead.
The stronger estimate retains the same degree of a vertex across different
choices of the root, a constraint used in [#314](https://github.com/Foundation-0/math0/pull/314).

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

## Replay

Run from this directory with Python 3 (standard library) and Lean 4.33.1
(the repository pin). All Lean files are standalone.

```sh
python3 -I -B -W error check_five.py
python3 -I -B -W error check_equality.py data/ERDOS23_K5_CERT.json
python3 -I -B -W error check_structure.py
lean Bipartization.lean
lean Profile.lean
lean UniformCore.lean
lean Ladder.lean
```

Expect 127 and 777 orbits with degree constants 650 and 2942, followed
by 1,359 labelled-cut orbits, 190 tight, and ten degree estimates. The
structure check also exercises the circular cut construction on 272 weighted
templates and the numerical inequalities on 995 layer profiles. The
bundled certificates are from #310 and #311, with provenance and hashes
in the corresponding notes and scripts. No checkout of those branches
is necessary.

OpenAI Codex developed these extensions and the independent checking code.
The author sessions replayed the source verifiers and checked the new
arguments. There is no independent human acceptance or claim of priority.
Only the stated Lean results have kernel coverage.
