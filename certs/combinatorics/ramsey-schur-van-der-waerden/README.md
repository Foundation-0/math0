# Exact certificates for finite colourings

Eight exact numbers follow from small witnesses and exhaustive or local
obstructions. The [certificates](data) also give Goodman's sharp triangle
bound on six vertices, a general construction for sum-free partitions and
15 Erdős lower bounds. The proofs use integers and exact fractions throughout.

| Problem | Exact values | Evidence |
| --- | --- | --- |
| Ramsey | $R(3,3)=6$, $R(3,4)=9$, $R(4,4)=18$ | [Graphs, local cases and triangle counts](data/ramsey.json) |
| Schur | $S(1)=1$, $S(2)=4$, $S(3)=13$ | [Partitions and prefix counts](data/arithmetic.json) |
| van der Waerden | $W(2;3)=9$, $W(2;4)=35$ | [Progression-free words and refutations](data/arithmetic.json) |

## Reproduce the results

Run the default `check` target in the [Makefile](Makefile) from the repository
root. It works offline and sets `OMP_NUM_THREADS=1`. The full check needs
Python 3.10 or later with its standard library, a SHA-256 checksum utility
and an x86-64 C11 toolchain with address and undefined behaviour sanitisers.
The processor and operating system must support AVX2 and AVX-512F. The
`proof-check` target runs the mathematical checks independently of the native build.

* [certify.py](certify.py) checks the inventory, canonical JSON and
  [SHA256SUMS](SHA256SUMS). It verifies the stored evidence and regenerates
  every byte, including the manifest, under `-I -B`, `-I -O -B` and
  `-I -B -W error`. Only the `generate` target rewrites the evidence.
* The verifiers reject 53 altered proofs and the output of six
  [faulty generators](proofs/faults.py). Each test passes the changed data
  straight to the mathematical verifier, bypassing the digest comparison.
* The `native-check` target compares all three implementations with a
  separate enumerator in optimised and sanitised builds. The `bench` target
  reports seven-trial CPU-time medians.

## Graphs

Vertices start at zero. Bit $j$ of row $i$ marks a red edge to $j$. All
remaining edges are blue. [The verifier](proofs/ramsey.py) reconstructs both
edge sets and checks every three- and four-vertex subset.

**Triangles.** A red five-cycle and its blue complement are both triangle-free.
On six vertices, each vertex has at least three neighbours in some colour, say red. A
red edge among them closes a red triangle. Otherwise the three form a blue
triangle. The certificate gives a triangle for each of the eight inner
edge patterns.

For red degrees $d_v$, each mixed triangle contributes twice to
$\sum_v d_v(5-d_v)$, once at each vertex where the incident colours differ.
There are 20 triangles, so at least $20-6\cdot6/2=2$ are monochromatic.
A red six-cycle attains two. Enumerating all 32,768 colourings by edge
masks and independently by degrees yields the same histogram. Exactly
1,760 colourings attain the minimum.

**A triangle or a four-clique.** On eight vertices, colour edges at cyclic
distances 1 and 4 red. This avoids both a red triangle and a blue four-clique.
In any such colouring, four red neighbours would have to be mutually blue.
Six blue neighbours would contain a red triangle or a blue triangle that
extends through the centre. The red and blue degrees are therefore at most
3 and 5. On nine vertices all red degrees would equal 3. Their sum, 27,
cannot be twice the number of red edges. This improves the recursive upper
bound $6+4=10$ by one.

**Four-cliques.** In the Paley graph modulo 17, a non-zero square difference
marks a red edge. Each colour has 68 triangles and no four-clique. In a
colouring on 18 vertices, each vertex has at least nine neighbours in one colour.
Apply $R(3,4)=9$ there, exchanging colours if necessary. Either a triangle
extends through that vertex or the opposite colour already has a four-clique.

## Sum-free classes and arithmetic progressions

Read each word from point 1 onwards. Schur triples allow $x=y$ in $x+y=z$.
Progressions have positive common difference. The Schur number is the
largest admissible length, whereas the van der Waerden number is the first
impossible length.

| Avoided pattern | Example | Labelled words at this length | One point longer |
| --- | --- | ---: | ---: |
| Sum, one colour | `0` | 1 | 0 |
| Sum, two colours | `0110` | 2 | 0 |
| Sum, three colours | `0110222220110` | 18 | 0 |
| Three-term progression | `00110011` | 6 | 0 |
| Four-term progression | `0010001110100100011101001000111011` | 28 | 0 |

[The generator](proofs/arithmetic.py) extends prefixes depth first with bit
masks. The verifier lists forbidden tuples by combinations and extends
prefixes breadth first. At each step it tries every colour and checks the
tuples ending at the new point. A violation persists in every extension,
so pruning loses no valid word. The counts include the empty word and both
labellings of each binary partition. The three-term case also includes a
histogram over all 512 words of length nine.

**The Schur recurrence.** Given a partition of $[1,n]$, put $s=2n+1$.
Replace each class $A$ by $A\cup(A+s)$ and use a new colour on $[n+1,s]$.
Two original points cannot sum into the copy. A sum involving one copied
point would give an old violation after subtracting $s$. Two copied points
sum beyond $s+n$, and two middle points sum beyond $s$. This proves
$S(r+1)\geq 3S(r)+1$. The certificate checks the endpoint inequalities
for every $n\geq1$ and gives partitions up to $S(4)\geq40$.

## How valid colourings fail

Each change below creates exactly one forbidden configuration. The last
column gives a separate failure of first fit, which tries red or zero first.
Edges are taken in lexicographic order and points in increasing order.

| Witness | Single change | New configuration | First fit gets stuck |
| --- | --- | --- | --- |
| Red five-cycle | Turn edge $(0,2)$ red | Red triangle $(0,1,2)$ | Neither colour works on $(2,3)$ |
| `0110` | Flip point 3 | $1+3=4$ | `010` cannot extend to 4 |
| `00110011` | Flip point 1 | $(1,4,7)$ | `0010011` cannot extend to 8 |

## The Erdős counting argument

Colour every edge independently with equal probabilities. A fixed $k$-set
is monochromatic in two of its $2^{\binom{k}{2}}$ local colourings. Thus

$$
2\binom{n}{k} < 2^{\binom{k}{2}}
\quad\Longrightarrow\quad R(k,k)>n.
$$

The expected number of monochromatic $k$-sets is then below one, so some
colouring has none. [The table](data/erdos.json) records both sides at the
last successful $n$ and the left side at $n+1$. Monotonicity makes this
cut-off sharp for the inequality. Failure at $n+1$ gives no Ramsey upper bound. At $k=3$, equality already occurs at $n=4$.

| $k$ | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $n_{\max}$ | 3 | 6 | 11 | 17 | 27 | 42 | 65 | 100 | 152 | 231 | 349 | 527 | 792 | 1186 | 1771 |

### Three binary32 pitfalls

[The rounding witnesses](proofs/erdos.py) use integer division with ties
to even. A separate check rounds exact fractions in units of the local
spacing. The string `+inf` denotes overflow.

* **Precision at $k=10$.** The power $2^{45}$ is exactly representable.
  Its predecessor among integers rounds to the same value. At $n=100$,
  $2\binom{100}{10}$ rounds from 34,620,618,912,880 to 34,620,619,882,496.
  This still passes the inequality.
* **Intermediate overflow at $k=15$.** At $n=792$, the falling product
  overflows on the fourteenth multiplication. Dividing by the finite
  rounded value of $15!$ leaves infinity. The exact binomial is in range
  and the exact test succeeds.
* **Overflow on both sides at $k=17$.** At $n=1771$, even the binomial
  coefficient itself and $2^{136}$ both overflow. Comparing infinity with
  itself loses a true strict inequality. The integer test succeeds at
  1771 and fails at 1772.

## Native checks and timings

[The kernels](native/detect.c) process eight independent colour classes in
batches of one, four or eight lanes. Automatic vectorisation is disabled.
For a graph of order at most 17, an increasing edge or triangle indexes a
mask of all possible final vertices. Intersecting forward neighbourhoods
counts every clique once. For subsets of $[1,n]$ with $n\leq64$, bit $x-1$
marks $x$. Intersecting shifted copies of the set locates progression starts
for each difference. For a present $x$, the intersection with the set
shifted right by $x$ gives the possible $y$ in $x+y=z$, retaining $y\geq x$.

[Independent enumeration](native/verify.c) checks every output bit, including
unused high bits in each active row. It covers five certified graphs and
18 class masks, both colours of all $2^{15}$ edge colourings of $K_6$ and
all $2^9$ and $2^{16}$ binary words. It also checks 128 cases at each
supported size, including empty and complete classes. Each build compares
1,041,426,432 bits. [Seven source edits](native/mutate.py) per implementation
must each produce a mismatch in the intended detector. Both builds also
reject 13 malformed input streams.

[The benchmark](native/bench.c) warms each implementation and rotates the
order of measurement. Each timed trial reuses 64 batches, processing
65,536 single-colour graphs of order 17 or 2,097,152 single-colour sets of
length 34. The reported speed-up divides the scalar median by the
corresponding vector median. Input preparation and validation are outside
the timed interval. Timings depend on the host.

## Licence

[Apache-2.0](LICENSE). All data and verification sources are included.
`WEIGHTS=0`
