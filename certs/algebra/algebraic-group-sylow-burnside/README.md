# Exact finite-group certificates

This repository checks 26 explicit finite groups and 14 permutation actions.
The six [JSON Lines files](data) contain multiplication tables, subgroups,
cosets, conjugators, cycle indices and obstruction witnesses. All proof
arithmetic uses arbitrary-precision Python integers. A separate C11 verifier
replays the bounded table and colouring calculations.

## Reproduce

Run `make check` on Linux with Python 3.10 or later, Make, `sha256sum`, and
a C11 compiler with address and undefined-behaviour sanitizers. On x86 the
compiler must support per-function targets and CPU feature detection.
The check runs offline with `OMP_NUM_THREADS=1`.

| Command | Work |
| --- | --- |
| `make python` | Check [SHA256SUMS](SHA256SUMS), regenerate in memory, verify the stored evidence and inject faults under `-I -B`, `-I -O -B` and `-I -B -W error` |
| `make native` | Compile with strict warnings, replay the verified stream and reject corrupted streams |
| `make sanitize` | Repeat native verification and rejection tests under ASan and UBSan |
| `make bench` | Compare median CPU time per batch across available instruction sets |
| `make generate` | Rewrite the JSON Lines files and manifest deterministically |

The producer modules and the mathematical verifiers import no code from one
another. [verify.py](verify.py) checks the file inventory and canonical encoding,
including integer types and unique keys. [mutate.py](mutate.py) changes individual
fields after parsing so a digest failure cannot mask a missed mathematical error.
It tests every conjugator, every order-six obstruction witness and every fixed count.

## Groups and subgroups

[groups.jsonl](data/groups.jsonl) covers $C_1$ through $C_{12}$, $D_3$ through
$D_8$ of order $2n$, $Q_8$, $S_3,S_4,S_5$, $A_4,A_5$, $\mathrm{SL}_2(\mathbb F_3)$
and the order-20 affine group $x\mapsto ax+b$ over $\mathbb F_5$, $a\ne0$.
Indices start at zero, with the identity first. The product $xy$ acts by $y$
then $x$.

[produce.py](produce.py) uses explicit group laws. [verify_groups.py](verify_groups.py)
checks each table against a faithful action, including the action of quaternion
matrices on the eight nonzero vectors over $\mathbb F_3$. It checks closure,
the unique identity, unique inverses and all 1,998,484 associativity triples.
The left translations are distinct permutations. For each recorded generator
$g$ and each $x$, the verifier checks $L_g L_x=L_{gx}$ and confirms generation.

The producer extends subgroups by cyclic generators. The verifier starts at
$H=\{e\}$ and acts on left cosets. The orbit of $H$ under $\langle H,x\rangle$
gives exactly the cosets inside this extension. For any larger target subgroup
one can choose $x$ inside it, and one representative per coset suffices.
This exhausts 400 subgroups. All 6,346 cosets have the required size, with
disjoint coverage for each partition and $|G|=|H|[G:H]$.

Generator orbits under conjugation agree with direct conjugation. For each of
149 classes the cardinality equals the index of the independently counted
centralizer. Summing the noncentral indices and $|Z(G)|$ gives $|G|$ in every case.

### Sylow witnesses

For every prime divisor, write $|G|=p^k m$ with $p\nmid m$.
The producer closes sets of $p$-elements, discarding extensions whose order
does not divide $p^k$. Every subgroup on a path inside a Sylow subgroup survives.
The verifier selects all subgroups of order $p^k$ from the full lattice.
[sylow.jsonl](data/sylow.jsonl) records the least index $g$ with
$gP_i g^{-1}=P_j$ for all 730 ordered pairs, including the diagonal.

| Group | Order | $n_2$ | $n_3$ | $n_5$ |
| --- | ---: | ---: | ---: | ---: |
| $D_6$ | 12 | 3 | 1 | — |
| $Q_8$ | 8 | 1 | — | — |
| $A_4$ | 12 | 1 | 4 | — |
| $S_4$ | 24 | 3 | 4 | — |
| $\mathrm{SL}_2(\mathbb F_3)$ | 24 | 1 | 4 | — |
| $A_5$ | 60 | 5 | 10 | 6 |
| $S_5$ | 120 | 15 | 10 | 6 |

All 41 group-prime cases satisfy $n_p>0$, $n_p\equiv1\pmod p$ and $n_p\mid m$.
For each of the 118 Sylow subgroups, $n_p=[G:N_G(P)]$. In 25 cases the
unique Sylow subgroup is normal. In the other 16 cases none is normal.

## Obstructions

* **Converse of Lagrange.** Each of the 924 six-element subsets of $A_4$, in
  lexicographic order, has a [witness](data/obstructions.jsonl) $x,y,xy$ with
  the product outside the subset. Independently, an index-two subgroup is
  the kernel of the transitive action on its two cosets, hence normal.
  It would contain the identity and all eight elements of order three,
  since their images in $S_2$ are trivial. Nine elements cannot fit in six.
  This is minimal by group order. Below 12, every proper nontrivial divisor
  is prime except $4\mid8$. Cauchy's theorem covers the primes. In order eight,
  an element of order four or eight gives a cyclic subgroup of order four.
  Otherwise all nonidentity elements are involutions, so they commute and
  two distinct ones generate a Klein four-group.
* **Simplicity.** The $A_5$ class sizes are $1,15,20,12,12$. A normal subgroup
  is a union of classes containing the identity. None of the 14 proper nonempty
  selections of the four remaining classes gives a divisor of 60 after adding
  one. The two classes of size 12 are distinct. Thus $A_5$ is simple.
* **Derived series.** The producer closes the commutators $xyx^{-1}y^{-1}$.
  The verifier intersects every subgroup containing them. The result for
  $A_5$ is $A_5$ itself, so the series stays at order 60. For $S_4$ the series
  is $S_4\supset A_4\supset V_4\supset\{e\}$. Since subgroups of solvable
  groups are solvable, $A_5\le S_5$ obstructs solvability of $S_5$.
  The generic quintic in characteristic zero has Galois group $S_5$ and
  therefore has no general formula by radicals. The field-theoretic inputs
  are [Milne, Fields and Galois Theory, Theorems 5.33 and 5.40](https://jmilne.org/math/CourseNotes/FT500.pdf#page=78).
* **Hamiltonian group.** In $Q_8$, $ij=k$ and $ji=-k$, yet all six subgroups
  have equal left and right cosets. Its individual commutators form the
  subgroup $\{1,-1\}$.
* **Failure of commutator closure.** The [separate example](data/exterior.jsonl)
  has elements $(v,z)\in\mathbb F_2^4\times\mathbb F_2^6$ with product
  $(v+w,z+t+f(v,w))$ for inputs $(v,z),(w,t)$, where
  $f(v,w)=(v_i w_j)_{i<j}$. The verifier checks the cocycle identity on every
  vector triple, then checks identity and inverses on all 1,024 elements.
  All $1{,}024^2$ pairs yield 36 commutator values. In the six central bits,
  values 1 and 32 arise from the first and last pairs of basis vectors.
  Their product 33 never occurs as a single commutator.

## Burnside and Pólya

[actions.py](actions.py) decomposes each site permutation into cycles.
A [cycle-index term](data/actions.jsonl) with multiplicity $m$ and lengths
$\ell_1,\ldots,\ell_r$ contributes $m\prod_i a_{\ell_i}/|G|$.
Substituting $a_j=k$ counts each permutation's fixed colourings as $k^r$.
Colours are labelled and can go unused.

[verify_actions.py](verify_actions.py) reconstructs each action from generators,
recovers periods from fixed sites of powers and enumerates orbits starting at
their lexicographically least colourings. Transporting each representative's
stabilizer gives all 540 fixed counts independently. The cube rotations act
as all 24 permutations of its four body diagonals. Tetrahedral rotations act
by the 12 even permutations of four sites.

| Action | 2 colours | 3 colours | 4 colours | 5 colours |
| --- | ---: | ---: | ---: | ---: |
| Necklace, 8 sites | 36 | 834 | 8,230 | 48,915 |
| Bracelet, 8 sites | 30 | 498 | 4,435 | 25,395 |
| Cube faces | 10 | 57 | 240 | 800 |
| Tetrahedron vertices | 5 | 15 | 36 | 75 |

For both polygon families with 3 through 8 sites and both solids, all 56
cases agree exactly on 118,461 orbits of 1,193,376 colourings.

### Binary64 precision loss

The [24-site, six-colour cases](data/precision.jsonl) use exact cycle sums.
The two error columns give the floating result minus the integer count.

| Action | Exact orbits | Convert numerator then divide | Accumulate then divide |
| --- | ---: | ---: | ---: |
| Necklace | 197432555854243976 | −8 | −40 |
| Bracelet | 98716281736491076 | −4 | −20 |

The readings look integral. Binary64 lacks the precision to represent these
integers, while its exponent range is ample. Sequential summation visits rotations
in shift order, then reflections $i\mapsto s-i$ in shift order. An integer
round-to-nearest, ties-to-even calculation checks both evaluations.

## Native replay

[export.py](export.py) writes bounded decimal integers to `build/native.txt`.
The [C verifier](native/verify.c) reconstructs inverses, classes, centralizers,
Sylow closure, conjugacy and normalizers. It evaluates 375 arithmetic identities
and tests every triple. For the 56 colouring cases it checks 6,860 composition
and inverse pairs and directly tests 14,098,212 permutation-colouring pairs.

[Scalar, AVX2 and AVX-512F kernels](native/kernels.c) consume padded eight-byte
site rows, write 32-bit permutation products and produce 64-bit fixed indicators
and equation residuals. Runtime CPU checks enable each supported path.
The verifier compares complete arrays byte for byte, including scalar tails.
Each path sees 35 injected faults. Another 25 corrupt input streams must fail
with the expected diagnostics in both builds.

The benchmark times 8,193 permutation pairs, 8,193 colourings, all triples
for the first tables of orders 24 and 120 ($S_4$ and $S_5$), and the actual
375 equations. It warms up each kernel, rotates execution order and reports
the median of seven samples. Speedup is scalar time divided by path time.
A ratio below one means the scalar kernel was faster.

Licensed under [Apache-2.0](LICENSE).
