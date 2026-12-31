# Two ways to count a carry-free rectangle

Let $F_0=0,F_1=1$ and $F_{i+2}=F_{i+1}+F_i$. A Zeckendorf digit at position $i$ has weight $F_{i+2}$. Legal words have no repeated or consecutive positions. Write $[N]=\{0,\ldots,N-1\}$. A rectangle is an **ordered** pair of subsets $A,B$ of the same $[N]$. Each $x\in A$ must add digitwise to each $y\in B$ without normalization. No restriction applies to additions within one side. The sum may exceed the input cutoff.

**Maximal** means inclusion-maximal on both sides. **Peak** means largest area $|A||B|$ among rectangles with both sides of size at least two. The count of maximal rectangles includes the two one-sided cases. Keeping those conventions separate is essential to the result.

## Discovery record

1. The pilot supplied 101 jobs. It used common cutoffs 8, 16, 24, 32, 64, 96, 128 and each chart's weight cutoffs from 3 through 128. The adapter shuffled the jobs with seed 378. Each graph entry was obtained by encoding the two labels and their ordinary sum. The scorer was given only the resulting zero-one matrix. It computed edge count, closure count, peak, ties, balanced size and undominated size pairs. No Fibonacci objective or candidate formula was used.
2. Inspecting the anonymous scores revealed repeated equalities between two independently computed columns. The table below reconstructs the rows from the pilot. Its final column was attached on decoding. The pilot printed a key after the scores. The reproducible version separates the key from the scores. This was exploratory work with visible window sizes and chosen probes. The chart adapters know their own encodings and the protocol does not conceal them from the experimenter.
3. The first sequence led to the site argument below. A second pass added the period, progression and Beatty tests. A follow-up sweep filled **every** missing cutoff from 3 to 128. It confirmed the equality even inside a partially filled block and exposed a parity change in the number of ties. The dense sweep is a follow-up, with overlap with the pilot. The proof and independent oracle came after the search.

| Job | N | Maximal | Peak | Square side | Peak ties | Decoded |
|---:|---:|---:|---:|---:|---:|---|
| 88 | 5 | 4 | 4 | 2 | 2 | Zeckendorf |
| 45 | 8 | 6 | 6 | 2 | 4 | Zeckendorf |
| 73 | 13 | 10 | 10 | 3 | 4 | Zeckendorf |
| 31 | 21 | 16 | 16 | 3 | 4 | Zeckendorf |
| 66 | 34 | 26 | 26 | 5 | 4 | Zeckendorf |
| 99 | 55 | 42 | 42 | 5 | 4 | Zeckendorf |
| 43 | 89 | 68 | 68 | 8 | 4 | Zeckendorf |
| 35 | 32 | 26 | 26 | 5 | 2 | Zeckendorf |
| 97 | 32 | 26 | 36 | 5 | 2 | Lucas |
| 59 | 32 | 32 | 32 | 4 | 30 | binary |

At 34 labels the frontier was $(13,2),(8,3),(5,5),(3,8),(2,13)$. The central square misses the optimum by one. At 32 labels the second orientation of the end block disappears even though the maximum remains 26. This motivated separate tests of feasibility, equality and multiplicity.

## Theorem 1. Full-window frontier and exact deficit

**N2 candidate.** In $[F_{n+2}]$, sizes $r,t$ are feasible exactly when

$$
\exists a,b\in\mathbb N,\quad a+b=n+1,\qquad r\le F_{a+1},\quad t\le F_{b+1}.
$$

This includes empty sides. For nontrivial sides, $a,b\ge2$ and $n\ge3$. The nontrivial Pareto frontier consists of the corners with $2\le a\le n-1$ and $b=n+1-a$. The largest square has side $F_{\lfloor(n+1)/2\rfloor+1}$. At any such corner,

$$
2F_n-F_{a+1}F_{b+1}=F_{a-2}F_{b-2}.
$$

In particular the peak is $2F_n$. Every peak has a side of size two.

### Proof

Place each digit $i$ on the edge joining sites $i$ and $i+1$ of a path with $n+1$ sites. A word is a matching. Taking or leaving the highest edge shows that the number on $s$ sites is $C(s)=F_{s+1}$. The two cases encode disjoint consecutive integer intervals, since the top edge on $s$ sites has weight $C(s-1)$. This proves existence and uniqueness by induction. The formal statements are `bounded`, `canonical` and `represent`.

For a family $A$ let $S_A$ contain every site touched by any of its words. Two families are compatible iff $S_A\cap S_B=\varnothing$. One common site would give two digits, one from each side, at distance at most one. Conversely those are all the possible violations. The words within a side may overlap arbitrarily.

Order the $a$ sites of $S_A$ and compress them to a path on $a$ sites. Existing edges remain edges. Every matching survives injectively, so $|A|\le C(a)$. If there is a hole between used sites, the new edge across that hole gives a missed one-edge matching and the bound is strict. The same argument works for $B$. Any unused budget can be added to one side by monotonicity. In Lean, `pack_bound` proves the upper bound recursively by splitting on the top pair of sites. A missing site prevents that pair from being taken.

Conversely split the sites into consecutive blocks of sizes $a,b$. Take all matchings on each block, then discard words as needed. This gives every pair inside the stated region. Monotonicity gives the square bound. To check the deficit, write $a=i+2,b=j+2$. Both sides of
$F_{i+3}F_{j+3}+F_i F_j=2F_{i+j+3}$ obey the Fibonacci recurrence in $i$. The cases $i=0,1$ follow by the same recurrence in $j$. Positivity gives equality only at an endpoint. For every full window with at least four digits, equal side sizes therefore lose area.

All cross sums are distinct. Their unique expansions recover the two inputs by restricting to the respective digit supports. Thus the area is also a sharp sumset cardinality in this chart.

## Theorem 2. Partial blocks, multiplicity and a bijection

**N2 candidate.** For every $N\ge4$ let $n$ be determined by $F_{n+1}<N\le F_{n+2}$. Then

$$
\max_{|A|,|B|\ge2}|A+B|=\max_{|A|,|B|\ge2}|A||B|
=\#\{\text{ordered maximal rectangles in }[N]^2\}=2F_n
$$

where both maxima run over carry-free rectangles. One peak is $\{0,F_{n+1}\}\times[F_n]$. The number of ordered peaks is two for $n=3$. For $n\ge4$ it is

$$
2+2\,\mathbf 1\{N\ge F_{n+2}-\delta_n\},
\qquad \delta_n=\begin{cases}1&n\text{ odd},\\2&n\text{ even}.\end{cases}
$$

### Why the optimum survives

The larger complete window gives the upper bound. The displayed peak only uses the top singleton on one side and digits $0,\ldots,n-3$ on the other. All these words remain in the window. For multiplicity, equality leaves no unused site since the capacities strictly increase from two sites onward. Each site set must be an interval by the strict compression argument, and both sides must contain all their matchings. One interval has two sites. It therefore occupies either end. With three digits these two choices already exchange the sides.

For $n\ge4$, putting the two-site interval at the low end requires every word on digits $2,\ldots,n-1$. The largest such integer uses alternating positions from $n-1$ downward to the last allowed position. The full maximum $F_{n+2}-1$ has the same expansion plus digit 0 for odd $n$ or digit 1 for even $n$. The other orientation therefore enters precisely at the stated threshold.

### Why the maximal count agrees

All singleton digits and zero occur in every window under consideration. Colour a digit by the side that uses it, leaving unused positions blank. Opposite colours cannot touch. Maximality forces each side to contain all available words on its own positions. A blank must have neighbours of **both** colours, since otherwise one side can still add the singleton. These conditions suffice. Any missing word on a side would need at least one digit occupied or blocked by the other side. Singletons recover the colours, so different patterns give different rectangles.

Read from the high end. After the first colour the only moves are to repeat it one position later or to jump over a blank and switch colours. The blanks form an independent set on the $n-2$ interior positions. Map a cell $(u,v)$ of the displayed peak to the initial colour specified by $u$ and to blanks at $i+1$ for every occupied digit $i$ of $v$. Conversely, shifting the blanks down one place recovers $v$, and the first colour recovers $u$. This gives the claimed bijection. At $N=3$ the two monochrome maximal patterns exist and no nontrivial rectangle exists. The cutoff four is sharp.

The proof actually tolerates more deletions. Any sublanguage of the complete window retaining zero, all singletons and all words on the lowest $n-2$ digits preserves both the maximal count and the optimum. Arbitrary deletions can destroy the opposite peak.

### Formal boundary

The self-contained file `lean/AntiPriorChartObstruction.lean` proves the matching bounds, exact feasibility for actual distinct families, deficit, endpoint necessity, square size, integer representation and partial-window optimum. It proves completeness, distinctness and cardinality of the saturated pattern enumeration and the explicit list identity `diagram` from the two copies of the low-word list. The theorem `maximal_duality` proves that mutually closed families correspond to mutually closed digit supports, with both maps inverse pointwise. Its singleton hypothesis holds for every cutoff by `window_hereditary`. The final identification of those support equations with the local colour rule, sumset decoding, interval rigidity and the exact tie threshold are written arguments here. The independent oracle checks the correspondence against actual graph closures, witness sumsets and the tie formula through 128 labels.

## Matched comparisons

All entries use the same ordinary labels $0,\ldots,N-1$. An edge requires the digit vector sum to equal the encoding of the integer sum. In a base larger than two, several pairs may give the same sum. The reported area always counts ordered pairs.

| Chart | Maximal at 32 | Peak at 32 | Square side at 32 | Beatty peak | Laver peak | Count equals peak /125 | Beatty unchanged /6 | Laver unchanged /6 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Zeckendorf | 26 | 26 | 5 | 16 | 16 | 125 | 3 | 0 |
| Lucas | 26 | 36 | 5 | 20 | 10 | 0 | 1 | 1 |
| Binary | 32 | 32 | 4 | 32 | 24 | 125 | 6 | 2 |
| Ternary | 27 | 144 | 12 | 144 | 12 | 0 | 6 | 0 |
| Decimal | 10 | 340 | 17 | 340 | 16 | 0 | 6 | 0 |
| Pell | 30 | 77 | 8 | 64 | 10 | 0 | 0 | 0 |
| Tribonacci | 66 | 40 | 6 | 34 | 14 | 1 | 0 | 1 |
| Plastic | 16 | 20 | 4 | 10 | 6 | 5 | 1 | 2 |

The first rate ranges over $4\le N\le128$. The other rates use $N=4,8,16,32,64,128$ and count unchanged peak area, including cases with no nontrivial rectangle before or after filtering. These are deterministic frequencies. They carry no sampling significance. The one Tribonacci coincidence occurs at 4, and the plastic coincidences occur at 7 through 11. Binary also has equality at every tested cutoff. In binary every digit independently chooses a side in a maximal rectangle. For $d$ available digits there are $2^d$ assignments, with peak $2^d$ attained by separating the highest digit. At a complete binary window every nonconstant assignment is optimal. The deficit and multiplicity distinguish the Fibonacci case.

### Charts and exact gates

* The all-ones continued fraction gives the Fibonacci Ostrowski convention with weights $1,2,3,5,\ldots$. The digit automaton remembers whether the preceding digit was occupied. A pair also fails whenever the coordinate sum exceeds one. The Lucas variant uses $2,1,3,4,7,\ldots$ with the additional incompatibility of positions 0 and 2. Greedy selection is in decreasing weight order.
* Pell uses $1,2,5,12,\ldots$, digit 2 forcing a zero immediately below it, and units at most one. Tribonacci starts $1,2,4$ and excludes three consecutive ones. Plastic starts $1,2,3,4,5$ and adds the preceding and fifth preceding weights. Its ones have distance at least five. Its growth root satisfies $\rho^3=\rho+1$ and $\rho^5=\rho^4+1$. The two cubic controls are separate. The three rational bases use ordinary positional digits.
* The Beatty gate retains $B(x+y)=B(x)+B(y)$ for $B(x)=\lfloor\beta x\rfloor$. Use $\varphi$ for both Fibonacci systems, $1+\sqrt2$ for Pell, the positive cubic roots for the other two recurrences, and the radix itself in integer bases. The stored 128 successive differences start at $B(1)-B(0)$. The engine tests homogeneous polynomial signs. The oracle uses integer square roots or enclosing fractions and requires equal lower and upper floors.
* For $N=2^m$ reflect ordinary Laver coordinates by $p=-a\bmod N$, writing the reflected product as $\star$. Define $R_m(w)=\log_2\operatorname{period}((w+1)\bmod N)$ using the left row. The gate tests $R_m((x+y)\bmod N)=R_m(x)+R_m(y)$. It attaches a binary mask to the **integer label**. The Fibonacci digits themselves are never treated as the bits of that label.

## Obstructions and finite quotients

### The first shared failure, N1

In Zeckendorf notation $1+3=4$ uses positions 0 and 2. The gate accepts the sum. Yet $B(1)+B(3)=1+4\ne6=B(4)$ and $R_3(1)+R_3(3)=1+2\ne1=R_3(4)$. The three rows 2, 4, 5 of the reflected eight-element table have least periods 2, 4, 2. There is no wrap at this width. The only positive pairs of sum below four, up to order, repeat digit 0 or use adjacent digits. Thus this is also the first positive legal test. This minimality alone is weak evidence for any deeper connection.

Both failures persist in the scan at widths 2 through 7, with wrap at width 2. The peak sizes after the two gates differ. For example, at 128 labels the unfiltered and Beatty peaks are both 110 while the rank peak is 24. The first binary rank failure at width 4 is $(1,12)$ in lexicographic order. The Fibonacci counterexample relies on the chosen transfer by ordinary integer labels.

The formal `table_laws` checks all 512 triples of the reflected table and its generator and closure laws. `common_break` uses consecutive integer sign brackets for $z^2-xz-x^2$ to certify the floors and tests every smaller positive cyclic period. `first_pair` excludes smaller sums in the complete three-digit window. Every integer in a positive pair of sum at most four has its expansion there.

### Period lattice and lifting, N0 inputs with an N1 comparison

Let $M$ be the companion with first row $c_1,\ldots,c_d$ and subdiagonal ones. The polynomials are $X-r$ for each radix, $X^2-X-1$, $X^2-2X-1$, $X^3-X^2-X-1$, and $X^3-X-1$. Lucas and Zeckendorf share the same polynomial. For $X=M^j$, record three contents in order,

$$
\gcd(X-I),\qquad \gcd(X+I),\qquad \gcd(X-X_{11}I).
$$

Here gcd runs over all entries, with all-zero content 0. Divisibility by $q$ detects identity, negative identity and arbitrary scalar return respectively. In degree two with final coefficient 1, the first content is $\gcd(U_j,U_{j-1}-1)$ for $U_0=0,U_1=1,U_{i+2}=c_1U_{i+1}+U_i$. The full degree comparison at step 12 gives $(8,18,144)$ for gold, $(140,198,13860)$ for Pell, $(2,2,2)$ for Tribonacci and $(1,1,1)$ for plastic.

For an independent verification, reduce $X^j$ modulo the monic polynomial over the integers. The gcd of the nonconstant coefficients detects a scalar. Include the constant coefficient shifted by $-1$ or $+1$ for the first two tests. This works modulo **every** integer because the transpose companion in the reversed monomial basis represents multiplication by $X$. Applying a scalar operator to 1 recovers its polynomial remainder, and a scalar remainder acts by that scalar on the whole ring.

The search walks exact identity and scalar returns modulo $p,p^2,p^3$ for $p=2,3,5,7$. For a nonunit radix the program skips both clocks and records zero. At modulus 8 the Fibonacci identity period is 12 and the scalar period is 6. At 25 they are 100 and 25. The quadratic norm histograms count every residue of $a^2+c_1ab-b^2$, with $0\le a,b<q$. The oracle multiplies by the conjugate in the quotient ring. With $b=-1$, a norm zero corresponds to a root of the quadratic. The root 3 modulo 5 has no lift modulo 25, since
$(5k+3)^2-(5k+3)-1=25(k^2+k)+5$.
Lean proves this obstruction in `no_lift`. Pell also loses its root 1 from 2 to 4.

### Left distributivity and masks, N0 inputs with N1 tests

For $1\le m\le8$ the engine fills ordinary rows downwards using $a*(b+1)=(a*b)*(a+1)$ and $a*1=a+1$ modulo $2^m$. In reflected coordinates $p\star(-1)=p-1$. The oracle starts with the identity row, increases $p$ and walks backwards via $p\star(q-1)=(p\star q)\star(p-1)$. Both check all **19,173,960** triples across the eight widths for left distributivity and for composition of translations. In reflected coordinates $p\circ q=p\star(q-1)+1$, with all operations reduced at that width. Both verify adjacent projections and compute idempotents. No growth assumption on periods enters any computation.

A maximal output mask $w$ has every submask in the image of row $w+1$. The counts by width are $2,4,8,14,24,38,58,84$. A different test asks when **the map** $x\mapsto x\mathbin{\&}w$ preserves $\star$. Only low prefixes pass, giving $m+1$ maps at each width. At width 2 all four output masks are maximal but the map for $w=2$ fails on $(1,2)$. These are different predicates.

One can also read the latter test from the usual finite-table properties in [Biane, *Laver tables and combinatorics*](https://arxiv.org/abs/1810.00548). Projection followed by inclusion of stable low rows gives the prefix maps, equivalently left translation by a cut. For a nonprefix mask, choose a discarded bit $i$ below a retained bit $j$. Then $2^i\star 2^j=0$ by truncation, whereas $0\star 2^j=2^j$. This is an explanation using known row properties. Only the stated finite mask census is part of the executable claim.

### Progression-free families, N1 bounded comparisons

For $5\le q\le19$ the ground set is $\mathbb Z/q\mathbb Z$ using least nonnegative representatives. Forbid all triples of distinct labels with $x+z=2y$ modulo $q$. For a chart-restricted family, every distinct pair must additionally add without carry as ordinary representatives. The subset search branches include or exclude and removes all newly forbidden third vertices. It prunes only when the best possible cardinality is strictly below the incumbent, so ties survive. The oracle instead enumerates all progression-free subsets first and filters them by chart.

At 19 the unrestricted optimum has size 6 with 57 ties. Zeckendorf, Lucas, binary, ternary, decimal, Pell, Tribonacci and plastic give sizes $4,4,5,5,6,5,4,3$. The Zeckendorf optimum has three ties and smallest witness mask 267, representing $\{0,1,3,8\}$. These are finite extrema with density given by size divided by $q$. They imply no asymptotic density claim.

## Structural derivation

| Test | Candidate explanation | Check and consequence |
|---|---|---|
| T1. Implementation or structural surprise | Repeated scores could come from counting the same objects twice. | Peak uses sizes of nontrivial rectangles. Closure count includes both one-sided cases. The independent enumerator uses a different closure traversal, then reconstructs each predicted maximal rectangle from the proposed bijection. At 32 the Lucas counts are 36 and 26, separating the measures. |
| T2. Hidden basis | A digit belongs to one side and costs one independent place. | Binary fits this assumption. Fibonacci digits at positions 0 and 1 already violate it without overlapping. Charging both endpoints converts adjacency to disjointness. The coordinate-independent quantity for this proof is the size of the union of touched sites. The path is still an explicit assumption. |
| T3. Dual and boundary | The visible phenomenon might require complete blocks, equal sizes or additive transfer of every invariant. | Turn the extremum around and count saturated colourings. Deleting high mixed words preserves the peak and all patterns while changing the ties. The first shared failure is $(1,3)$. At $N=3$ the equality itself fails. Lucas and Pell disprove a general rule for quadratic bases. |
| T4. Certified stopping point | A better packing of fragmented supports might make the bound an artifact. | Compression embeds each matching family into an interval of the same site count. Consecutive disjoint intervals attain every corner. The exact deficit certifies the endpoint obstruction. Blanks give a reversible map onto the saturation patterns. No stricter universal bound can hold on these windows. |

The next question after T2 is why disjointness should imply interval optimality. Compression can add edges but cannot delete a matching. The next question is why counting patterns recovers an extremum. Every blank must be blocked from both sides, forcing a switch with one forbidden neighbour in the list of blanks. This leaves the same independent-set language as the low part of a peak. These are statements about the chosen problem. The experiments cannot establish a psychological cause for research difficulties or a universal advantage of any radix.

## Law 4 novelty audit

The tags describe the scope of this audit. Worldwide priority remains open. N0 denotes established input or reproduction, N1 a comparison or refinement, and N2 a candidate new exact result with no matching statement or formalization located.

* Prior treatments cover coding, queues, unequal costs and waves. The accompanying analysis also treats gap masks, coherent rows, period controls and the sparse maximal-mask obstruction. Those results are excluded from the novelty claim.
* Other prior treatments already have the metallic gcd, cell counts and carry examples, and also maximal-mask partitions, cuts, composition, stable periods and a larger table census. Those are baselines.
* A wider local search of documents and proofs found the standard representation equivalence in `Mathlib/Data/Nat/Fib/Zeckendorf.lean` and Zeckendorf-weight statements in `Math0/Frontier/OEIS/A373359.lean`. Neither states the rectangle tradeoff. The new proof imports only the core library.
* A targeted public search covered carry-free Zeckendorf sumsets, independent families, maximal bicliques and Cartesian products in Fibonacci cubes. [Ball et al., §4](https://msp.org/involve/2019/12-7/involve-v12-n7-p12-s.pdf) already discuss carry-free addition and digital dominance. [Klavžar's survey](https://users.fmf.uni-lj.si/klavzar/preprints/FibonacciCubesRevised.pdf) covers the binary word graph and its structure. The cited Laver article supplies the standard table background. These checks did not locate the joint arbitrary-family frontier, prefix theorem and peak-to-saturation bijection. Equivalent results under other terminology remain possible.

## Reproduction

Run from the distributed directory. The programs use Python 3.10 or later, a C++17 compiler with the standard bit-count intrinsics, and the toolchain specified in `lean/lean-toolchain`. The checked environment used Python 3.14.8, a GNU 16.2 compiler and Lean 4.35.0. This version was selected after dependency tracing in the newer installed toolchain found choice in routine arithmetic proofs. A direct extraction lemma replaces a library cardinality lemma. The proof audit admits only propositional extensionality and quotient soundness.

```sh
python3 -I -B run_all.py --blind > /tmp/chart-scores.json
python3 -I -B run_all.py --key > /tmp/chart-key.json
python3 -I -B run_all.py --audit > /tmp/chart-replay.json
cmp results.json /tmp/chart-replay.json
python3 -I -B verify_exact_oracle.py --check > /tmp/chart-oracle.json
cmp results.json /tmp/chart-oracle.json
sha256sum -c SHA256SUMS
```

Each of the two main scripts emits the same canonical JSON under `-I -B`, `-I -O -B` and `-I -B -W error`. The audit runs all three configurations of the harness and the independent oracle, checks saved bytes, builds in a temporary copy, queries all named theorem dependencies and replays the compiled module from a fresh environment. The default runner compiles and compares both computations for the current mode. All computations run sequentially. The C++ worker is single-threaded. For a direct proof-only replay, inside `lean/` run

```sh
export LEAN_NUM_THREADS=3
lake build
lake env leanchecker --fresh AntiPriorChartObstruction
```

### Data conventions

* The anonymous stream has rows `[job,mode,N,result]`. The key has pairs `[job,chart]` with empty chart for unconditioned probes. There are 1,008 rectangle jobs R, 120 restricted progression jobs A, 15 unrestricted jobs U, 8 table jobs L and 7 companion jobs Q. The latter use a placeholder size of zero. Job order affects only the anonymous stream.
* `rectangles[chart][N].plain` includes ordered edge count, maximal count, nontrivial peak, tie count, largest square side and the Pareto frontier in decreasing first coordinate. The witness minimizes the right-side bit mask among peaks. Empty frontiers use zero for the numerical extrema. The two filtered records include a new score and the lexicographically first removed edge, with $[-1,-1]$ meaning none. `hits` gives the three rate numerators in table order.
* For a fixed graph, every intersection of row neighbourhoods determines one maximal rectangle by taking all rows containing that intersection. Every maximal rectangle arises this way, since either side is the common neighbourhood of the other. The oracle adds rows recursively and rejects any extension whose closure adds an earlier row. The least newly added row specifies the unique branch for each closed set.
* `rows[order]` stores ranks indexed by output mask, maximal masks, composition idempotents in row coordinates, all bit masks preserving the operation, and one first bad pair per failed mask. `progression_free[chart][q]` gives size, tie count and least witness as a bit mask.
* `towers[system].content` lists steps 1 through 18. Each tower record is `[modulus,identityPeriod,scalarPeriod,roots,deadParents,normHistogram]`. Dead parents have no children in the next root fibre. Nonquadratics use an empty histogram. Single-variable companion arithmetic is included for all three rational controls. The bounded matrix calculation fits signed 64-bit integers, with $10^{18}+1$ the largest absolute content input. The oracle uses unbounded integers. Read the JSON with an integer-preserving parser because some exact contents exceed $2^{53}$.
