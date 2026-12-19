# Exact piercing of separated three-direction lattice arrangements

## Statement

Let $b>0$ be an integer and let $n,m\geq 0$ be integers with $b\geq 6n$. Define

$$
S=\{-2m,\ldots,-1\}\cup\{1,\ldots,2n\}
  \cup\{b-4i-3:0\leq i<n\}.
$$

Take the three lines $x=s$, $y=s$ and $x+y=b-s$ for each $s\in S$.
There are $9n+6m$ distinct lines, because the third set of levels lies strictly above $2n$.
The least number of lattice points needed to meet every line is

$$
\boxed{\tau_{\mathbb Z^2}(\mathcal L_{b,n,m})=3(n+m).}
$$

## Proof

A point $(x,y)$ has three associated levels $x,y,z=b-x-y$.
Assign each level weight $w(s)=\max(0,\min(b,b-s))$.
Since $x+y+z=b$, their weights sum to at most $2b$.
Indeed $w(s)=b-\min(b,\max(0,s))$, and the three clamped levels sum to at least $b$.
If any level is at least $b$, its clamped value alone suffices.
Otherwise the clamp can only increase each level.

The positive levels form $n$ disjoint triples

$$
(2i+1,\ 2i+2,\ b-4i-3),\qquad 0\leq i<n.
$$

Each triple sums to $b$ and has weight $2b$, as all three entries lie between $0$ and $b$.
The $2m$ negative levels each have weight $b$.
Thus the lines collectively carry weight $6b(n+m)$, while each point can account for at most $2b$.
Any piercing set must contain at least $3(n+m)$ points.

For any integral triple $(u,v,z)$ summing to $b$, the cyclic points $(u,v),(v,z),(z,u)$ meet each of its three levels in all three directions.
Use the $n$ positive triples above and the $m$ triples

$$
(-2j-1,\ -2j-2,\ b+4j+3),\qquad 0\leq j<m.
$$

The latter include both negative levels in each pair. Together the cyclic points meet every required line using at most $3(n+m)$ points, so the weighted lower bound is attained.

## Verification

[ThreeDirectionLatticePiercing.lean](ThreeDirectionLatticePiercing.lean) represents piercing by three list-inclusion conditions, with all coordinates in `Int`. The theorem `lower` proves the weighted obstruction for any duplicate-free list of levels. The theorem `family` establishes the weight and witness invariants for this arrangement, and `sharp` proves both the lower bound for every piercing and the existence of a witness of the exact length. Enumerating a finite piercing set gives the corresponding list, so the bound also holds for sets.

The file imports only `Init`. All six theorems compile with warnings treated as errors under Lean 4.36.0 and depend only on `propext`, `Classical.choice` and `Quot.sound`. Ordinary and fresh kernel replay verify the module.

[verify.py](verify.py) checks 324 constructions, verifies that deleting any witness point loses coverage, computes 32 exact optima by finite set cover on line intersections and checks three counterexamples outside the separation hypothesis. All three execution modes produce identical successful output, using integers throughout.

To reproduce the checks from this directory with Lean 4.36.0 selected, compile with `lean -DwarningAsError=true -o ThreeDirectionLatticePiercing.olean ThreeDirectionLatticePiercing.lean` and run `python3 -I -B verify.py`.

Publication priority remains unconfirmed.
