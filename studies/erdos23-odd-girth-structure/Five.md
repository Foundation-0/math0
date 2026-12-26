# Why the five-point certificates give degree control

For $k=3,4$ put $g=2k+1$ and sample $a,b,c,x,y$ independently and uniformly
from a nonempty finite graph of odd girth at least $g$. Use the shortest
positive walk colours from [the four-point argument](K5.md), now recording
lengths through $k-1$. Concatenation and the exclusion of short odd closed
walks give the tests in `legal`. The colour on an isolated vertex paired
with itself is zero. Repetitions are allowed.

[The checker](check_five.py) reads the **decompressed**, otherwise unchanged
`K3` and `K4` JSON payloads of
[#310 at 433237f](https://github.com/Foundation-0/math0/blob/433237f5e94cfcf996dc2a7d099ee195a2684ce3/studies/erdos23-odd-girth-9-and-stability/probe_erdos23_neighbors.py).
It reconstructs all flag indices lexicographically. It ignores redundant
metadata such as the stored flag indices, checks hashes, and enumerates all
$k^{10}$ ten-tuples of colours. Only triples passing the rules survive.

For a three-root block match the **ordered** colour tuple
$(c_{ab},c_{ac},c_{bc})$ exactly to its sorted type. Unsorted tuples give
zero for that term. A vertex's flag is its three colours to the roots.
Given the roots, the two flags for $x,y$ are independent with a common law,
so a matrix entry of $Q=RPR^T\succeq0$ on the two flags has nonnegative
expectation. Each matching cut row assigns each vertex independently to
side one with probability $s/2$ from its flag. The corresponding contribution
for entries $s,s'$ and positive multiplier $\lambda$ is

$$
\lambda\big(2g^2\mathbf 1_{xy\in E}(1+(s-1)(s'-1))-8\big).
$$

Indeed equal-side probability is $(1+(s-1)(s'-1))/2$, and ordered sampling
counts both orientations. With $F=D_2/N^2$ and $\varepsilon=1-g^2F$, the
conditional expected contribution is at least $-8\lambda\varepsilon$.

The remaining block uses one root $a$ and two independent pairs $(b,c)$
and $(x,y)$. Each pair is indexed by its sorted colours to $a$ and its
internal colour. Let $p_a$ be the conditional distribution of this flag.
For its matrix $Q_1$ the checker verifies directly, by exact Schur complements,

$$
g^2 M Q_1-2Luu^T\succeq0,\quad
u_i=g\,(\text{number of root colours equal to one in flag }i)-4,
$$

where $L$ is the sum of all cut multipliers and $M=650,2942$ respectively.
Thus $Q_1\succeq0$ and $u^Tp_a=2g(\deg(a)/N-2/g)$.

On every orbit the sum of these terms over all distinct ordered patterns is
nonpositive. Repeated patterns in the 120 permutations have equal multiplicity
within an orbit, so exchangeability gives total expectation at most zero.
Let $Z$ sum the cut multipliers times the respective root type probabilities.
For a graph with an edge $Z>0$, because the triple of three copies of a
non-isolated vertex has type $(2,2,2)$ with a positive cut multiplier.
Consequently

$$
0\le\mathbb E[p_a^T Q_1 p_a]\le8Z\varepsilon,\qquad
V=\mathbb E[(\deg(a)/N-2/g)^2]\le M\varepsilon
$$

by $Z\le L$. The edgeless case satisfies both the sharp bound and the degree
estimate directly. This proves the hypotheses used in [linear edit stability](Stability.md).
The integer arithmetic is independently checked here. The argument from
sampling to graphs is written, as in #310.
