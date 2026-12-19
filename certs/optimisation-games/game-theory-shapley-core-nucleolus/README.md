# Exact certificates for cooperative games

This repository checks Shapley values, core feasibility and nucleoli of
transferable-utility games with three to six players. Every game has an
explicit core point or a balanced collection proving that the core is empty.
All mathematical checks use integers or exact rational numbers. Three separate
witnesses test the effect of binary32 rounding.

## Reproduce

Run `make check` on Linux with Python 3.10+, a C11 compiler supporting target
attributes and sanitizers, Make and `sha256sum`. The Python code uses only
the standard library. No network access or package installation is needed.

The target sets `OMP_NUM_THREADS=1`, checks `SHA256SUMS`, regenerates the data
in memory and compares bytes. It runs `verify.py` with `-I -B`, `-I -O -B`
and `-I -B -W error`, then builds and tests optimized and ASan/UBSan binaries.
`make bench` repeats the native benchmark. `make regenerate` rewrites the
three JSONL files and their manifest. `make clean` removes build outputs.

| Checked quantity | Count |
|---|---:|
| Named games / distinct worth tables | 164 / 162 |
| Coalition values / ordered supermodularity tests | 6,736 / 358,400 |
| Permutations of the base games / same-size game pairs including self-pairs | 59,808 / 4,341 |
| Interchangeable player pairs / null players | 834 / 298 |
| Nonempty cores / strict balanced obstructions | 145 / 19 |
| Nonempty cores excluding the Shapley value | 10 |
| Convex games / marginal vectors checked with multiplicity | 132 / 52,134 |
| Proper coalition inequalities at those vectors / tight proper prefixes | 3,075,492 / 255,444 |
| Nucleoli / nonempty upper sets / positive weights | 12 / 38 / 291 |

## Representation and independent checks

Bit $i-1$ denotes player $i$. Arrays run from mask zero to $2^n-1$.
The game is normalized by $v(\varnothing)=0$. Cost games use the negative
of the cost as payoff. Rationals are reduced strings such as `"-1/3"`
or `"0"`. Every JSONL record is one canonical, sorted-key object.

- [games.jsonl](data/games.jsonl) gives the family, parameters, worth table,
  dividends, Shapley vector, all its excesses, convexity flag and balance certificate.
- [nucleoli.jsonl](data/nucleoli.jsonl) joins by game name and contains the
  candidate, each threshold with its masks and weights, and a distinct competitor.
- [drift.jsonl](data/drift.jsonl) includes all inputs, exact and rounded excesses
  and both core decisions.

[games.py](games.py) constructs the entire nonempty unanimity basis for
each player count, strict majority, weighted voting, apex, glove, airport,
minimum spanning tree, convex, bankruptcy and failure cases.
[definitions.py](definitions.py) reconstructs the catalog and checks each
coalition independently. For example, the tree constructor uses Prim's
algorithm and the checker uses Kruskal's algorithm on the induced graph
with source 0. Airport costs are the maximum required runway length, checked
by counting occupied length units. Three-player apex and majority coincide,
as do the three-player weighted vote and single-left-glove market.

To test any exact allocation, run this from the repository root.

```python
from fractions import Fraction as Q
from core import excesses, member
from balance import solve
from certificates import check_balance

v = (0, 0, 0, 1, 0, 1, 1, 1)
x = (Q(1, 3),) * 3
print(member(v, x), excesses(v, x)[3])  # False 1/3
proof = solve(v)
print(check_balance(v, proof), proof["gap"])  # None 1/2
```

## Shapley value and uniqueness

[permutations.py](permutations.py) scales the table once, walks all $n!$
orders and divides each integer marginal total by the scale and $n!$.
[dividends.py](dividends.py) uses direct rational inclusion–exclusion.
The two modules share no project code, helpers, caches or iterators.

$$
\Delta(S)=\sum_{T\subseteq S}(-1)^{|S|-|T|}v(T),
\qquad \phi_i=\sum_{S\ni i}\frac{\Delta(S)}{|S|}.
$$

The checker reconstructs $v$ from its dividends, requires exact equality
of both results, and tests efficiency, symmetry and null players from the
table. It recomputes both formulas on every unordered same-size sum.
On a unanimity game for $S$, outsiders are null, insiders interchangeable,
and efficiency gives each insider $1/|S|$. Additivity implies rational
linearity by integer multiplication and division. Since the 116 tested
basis elements span their respective game spaces, the axioms force the
dividend formula on all these rational spaces.

## Core and balancedness

Write $x(S)=\sum_{i\in S}x_i$ and $e(S,x)=v(S)-x(S)$. Membership requires
$e(N,x)=0$ and $e(S,x)\le 0$ for every nonempty proper coalition.
[balance.py](balance.py) maximizes $\sum_S\lambda_S v(S)$ over these
coalitions with $\lambda_S\ge 0$ and $\sum_{S\ni i}\lambda_S=1$ for every
player. Exact simplex starts at the singleton basis and uses Bland's rule.

[certificates.py](certificates.py) verifies the weights, a covering vector
$y$ with $y(S)\ge v(S)$, and equality $y(N)=\sum_S\lambda_S v(S)$.
This certifies both optima by weak duality. The stored `gap` is $y(N)-v(N)$.
If positive, summing the core inequalities with these weights contradicts
efficiency. Otherwise the solver assigns the remaining slack to player 1
and the checker validates every inequality again. This gives both directions
of the [Bondareva–Shapley criterion](https://doi.org/10.1002/nav.3800140404).

### Convex games and the Weber set

The generator checks increasing differences on elementary squares. The
verifier tests $v(S\cup T)+v(S\cap T)\ge v(S)+v(T)$ for every ordered pair.
With increasing marginals, restricting an order to $S$ can only decrease
its members' marginal contributions. The restricted sum telescopes to $v(S)$.
Thus every marginal vector belongs to the **closed** core, as does their mean.
Every nonempty proper prefix $P_j$ is tight, so strict slack at all coalitions
is impossible. The checker tests every prefix and every proper coalition.

For the reverse inclusion, order players by $c_1\le\cdots\le c_n$ for any
linear objective $c$. Each core point satisfies

$$
c\cdot x=c_n v(N)-\sum_{j<n}(c_{j+1}-c_j)x(P_j)
\le c_n v(N)-\sum_{j<n}(c_{j+1}-c_j)v(P_j).
$$

The corresponding marginal vector attains equality. The two compact convex
sets have equal support functions, proving that the core is the convex hull
of the marginal vectors, the [Weber set](https://www.ams.org/bookstore/pspdf/gsm-238-prev.pdf#page=50).

## Nucleolus

[nucleolus.py](nucleolus.py) minimizes the largest remaining excess over
efficient allocations by exact vertex enumeration for three or four players.
It freezes only constraints tight at every optimal vertex and repeats until
the allocation is unique. It accepts the prenucleolus as the nucleolus only
after verifying individual rationality. This procedure covers the supplied
games. It rejects an individually irrational prenucleolus.

A separate [Kohlberg check](https://doi.org/10.1137/0120009) reconstructs each
nonempty upper set $\{S:e(S,x)\ge\alpha\}$ of proper nonempty coalitions
at every distinct excess. These are all possible nonempty upper sets.
Every member must carry strictly positive weight, with total incidence one
at each player. The producer averages basic balanced covers to find the weights.

For any distinct efficient $z$, singletons ensure some coalition payment
changes. Take the highest level where this occurs. Earlier levels are
unchanged. Positive balance for this prefix makes the weighted change zero
by efficiency. At least one payment at the level falls, adding an excess
strictly above the level while preserving all earlier excesses. Hence the
descending excess vector strictly worsens lexicographically. The verifier
also compares a concrete competitor and checks core membership whenever
the core exists.

For the [Talmud bankruptcy games](https://www.cs.cmu.edu/~arielpro/15896s15/docs/paper8.pdf),
$v(S)$ is the positive part of the estate less outsiders' claims. Claims
$(100,200,300)$ give $(100/3,100/3,100/3)$, $(50,75,75)$ and $(50,100,150)$
at estates 100, 200 and 300 respectively.

## Obstructions

- **Majority.** Rankings `ABC`, `BCA`, `CAB` yield a Condorcet cycle.
  The three winning pairs, each weighted $1/2$, have worth $3/2>1$.
  For every efficient allocation each pair's excess is the omitted player's
  share. Their mean is $1/3$. The unique minimax allocation is the uniform
  Shapley value and nucleolus.
- **Gloves.** With one left glove, every right player's singleton floor
  and complement ceiling are zero. Only $(1,0,\ldots,0)$ survives. The
  Shapley values $(2/3,1/6,1/6)$ and $(3/4,1/12,1/12,1/12)$ both leave
  pair $\{1,2\}$ short by $1/6$. Two gloves on each side give
  a nonconvex game with $(1/2,1/2,1/2,1/2)$ in the core. Convexity suffices
  for the guarantee and is unnecessary for individual examples.
- **Superadditivity.** A unit payoff for every nonempty set gives each
  player $1/n$ below a singleton floor of 1. In the nonmonotone family,
  player 2 cancels player 1's unit payoff and earns $-1/2$.
- **Binary32.** [drift.py](drift.py) rounds inputs, sums shares in player
  order and rounds the subtraction, using nearest with ties to even.
  An exact rational rounding routine cross-checks binary packing. In units
  of $2^{-25}$, mask 3 changes from $+1$ to $-8$, from $-1$ to $+8$,
  and from $0$ to $+8$ at an additive game's unique imputation and nucleolus.
  All other excesses, including the grand coalition's, stay zero.

## Native verification and timing

[export.py](export.py) clears denominators for each worth table and allocation
and separately scales balanced weights by $D$. It emits 352 cases including
boundary inputs. [native/](native/) batches eight equal-size games. Runtime
CPU detection selects all supported paths. The scalar kernel counts
predecessor sets with multiplicity $|S|!(n-|S|-1)!$. The SIMD kernels remove
each possible last arrival and accumulate in four AVX2 or eight AVX-512F
lanes. Each path returns $n!\phi$ in scaled units.

The verifier compares all excesses, scaled Shapley sums and three decisions
with the Python oracle. It compares every output bit across native paths,
including 729,856 ordered-pair slacks before padding, incidence totals and
both sides of the strict dual inequality. Magnitudes of scaled worths and
shares are bounded by $10^8$, and weights and positive $D$ by $10^6$.
Signed widening products are exact. A dual sum is bounded by
$64\cdot10^{14}$ and a Shapley total by $720\cdot2\cdot10^8$, within
signed 64-bit range.

The benchmark reports median process CPU time over five samples of the
complete kernels, including output writes and padded lanes. It excludes
parsing and verification. Auto-vectorization is disabled in the optimized
build. Every path must agree on a checksum. Timings are machine-dependent.

Tests reject 818 Python certificate mutations and 20 corrupted native input
streams. The C tests check five input corruptions and nine bit flips per
available path, totaling 32 faults with both SIMD paths enabled.

Licensed under [Apache-2.0](LICENSE).
