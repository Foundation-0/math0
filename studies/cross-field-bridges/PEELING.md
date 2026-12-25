# What kind of thing is each bridge?

The first pass of this study asked one question of each bridge: are both sides explicit objects, and does the map between them run? This second pass asks the harder questions from the Aletheia method. Why does the bridge exist? Would any object of the same type pass the same test? What moves across it, and in which direction? Where does it stop?

The short answer: the five tested bridges are five dictionaries. Each joins two names for one object. None is evidence of hidden shared structure. Asking why one of them has an odd peak led to a result the first pass missed.

## The questions

The method is the cross-field audit of `Foundation-0/aletheia` (commit `304cdf9`): Gate 5 in `spec/LAWS_AND_GATES.md`, the five-check transfer list in `domains/README.md`, and the label-stripping stage in `THEORY.md`. The first pass covered typed objects, a runnable map and a clean-room check. It skipped three things, which this pass runs as six layers.

1. **Words.** Remove the field names from both sides. What bare object is left?
2. **Map.** Is the map a theorem, or a definition unfolded? Does every object of this type pass?
3. **Owner.** Which field already owns the bare object, and with what theory?
4. **Flow.** Does knowledge move out of this repository, into it, or neither way?
5. **Residual.** Take away what the owner's standard tools already give. What is left?
6. **Break.** Where does the correspondence stop holding?

Layer 2 is the test that sank an earlier claim in the method's own record. A sentence that is true of every system of a type has no power to pick out a link. The method's wording: "A criterion that every applicable system passes, such as an exact textbook identity, is not evidence of a bridge."

## Finding 1: five dictionaries

| Bridge | Bare object | The map is | Passes on every object of its type | Owner of the object | Flow | Residual |
|---|---|---|---|---|---|---|
| R1 | Subgroups of $(\mathbb Z/n)^k$ and the cubes that fit around their points | A definition unfolded | Yes | Codes in the maximum metric, geometry of numbers | Both ways | Exact packing values below the volume bound |
| R2 | Kernel vectors of a two-row integer matrix with bounded columns | A definition unfolded | Yes | Integer programming | Mostly inward | One exact constant, $4mn-\delta(m,n)$ |
| R3 | A distance-shrinking map on the 2-adic integers acting on one residue class | The same object | Yes | 2-adic ergodic theory | Inward | None found |
| R4 | A sign pattern on a graph and the cheapest way to satisfy it | A textbook identity | Yes | Spin-glass physics and signed graphs | Inward | Exact values on one family |
| R5 | The trace of a word in $2\times2$ matrices of determinant one | Matrix multiplication | Yes | Floquet theory | Neither | None |

The earlier runs already serve as the null test for layer 2. The energy identity of R4 held on all 300 random signed graphs. The trace law of R5 held on every random pair, 400 in the probe and 3000 in the independent check.

R1 and R2 hold by unfolding the definition, so a panel would add nothing. The period law of R3 does separate maps that pass from maps that fail, but that separation is the known theorem, not the bridge.

So the honest reading of the five entries marked "ran here" is narrower than the first pass suggested. Each test confirmed that a translation is correct. A correct translation is worth what moves across it, and that is the last two columns.

- **R1 and R2 carry a residual outward.** The source knows exact values where the other field has a bound.
- **R3 and R4 carry theory inward.** The outside field already has the theorem or the neighbouring result, and the source studies do not cite it.
- **R5 carries nothing.** Both sides have the same textbook fact.

### Why the bridges exist at all

The results in this repository are exact statements about small finite objects: kernels of integer matrices, orbits modulo prime powers, sign patterns on graphs, words in small matrices. Applied fields reduce their problems to the same objects when they discretise. Two fields naming one finite object is therefore expected, and finding such a pair says little.

There is also a selection effect in the first pass. Its admission rule was "explicit objects on both sides and a map that runs". That rule admits identifications and nothing else. A bridge of the stronger kind joins two objects defined in different ways by a map the definitions do not force, and its commuting relation fails on unrelated systems. No entry in this study has been shown to be of that kind.

The ten stated bridges were not put through this pass. On their statements alone, S1 is an identity and S10 is classical, so both are dictionaries. The other eight are unclassified.

## Finding 2: peeling R1 explains its peak

The first pass recorded an anomaly. The worst-case shortest vector $\mu(n,2,3)$ is 3, 4, 3 at $n=7,8,9$. It rises and then falls as the modulus grows. The method says to go back into the source with the anomaly in hand.

### The bare object

A subgroup $K$ of $(\mathbb Z/n)^k$ is the kernel of some map onto at most $R$ coordinates exactly when its image modulo $p$ has dimension at least $k-R$ for every prime $p$ dividing $n$. Take $k=R+1$. Shrinking $K$ can only lengthen its shortest element, and $K$ always contains a cyclic subgroup that still meets the condition. So

$$\mu(n,R,R+1)=\max_{c}\ \min_{0<j<n}\ \lVert jc\rVert_\infty,$$

where $c$ runs over vectors that are nonzero modulo every prime factor of $n$, and the norm is the largest coordinate after centring.

In plain terms: place $n$ points on a torus of side $n$ so that they form a cyclic group, and ask for the largest cube that fits around each point without overlap. If cubes of side $t$ fit, their total volume $n\,t^{R+1}$ is at most $n^{R+1}$. That is Minkowski's bound $t^{R+1}\le n^R$. The bound is attained exactly when the cubes tile the torus.

With the labels removed, R1 is neither number theory nor cryptography. It is a packing question, and the field that owns it is the theory of perfect codes in the maximum metric (Qureshi and Costa, Campello and coauthors). Neither the source studies nor the first pass of this study cite that field.

### The peak is a tiling

At $n=8$ the eight cubes of side 4 fill the torus of side 8 exactly. That is why the value jumps there. A tiling needs $t^3=n^2$, so in rank two it can happen only when $n$ is a cube.

**Family.** Let $m\ge2$, $R\ge1$ and $n=m^{R+1}$. The cyclic group generated by $(-m,-m^2,\dots,-m^R,1)$ has shortest element exactly $m^R$, and its cubes tile.

**Proof.** Take $0<j<n$ and let $m^v$ be the largest power of $m$ dividing $j$, so $j=m^vu$ with $m\nmid u$ and $v\le R$. The coordinate $m^{R-v}j=m^Ru$ is $m^R$ times a nonzero residue modulo $m$, so its centred size is at least $m^R$. The volume bound gives the matching upper bound.

In the language of the source study this reads as follows. With $q=m^R$,

$$D_q(C_n^R)=R+1\ \text{ for } m^R\le n<m^{R+1},\qquad D_q(C_n^R)=R+2\ \text{ at } n=m^{R+1}.$$

Below the family point the volume bound alone gives $t<m^R$. At the family point no free sequence of length $R+2$ exists, because $t^{R+2}\le n^R$ forces $t<m^R$. This family is disjoint from the one in #251, where $q=(m-1)m^{R-1}$: the equation $m_1^R=(m-1)m^{R-1}$ would need two $R$-th powers that differ by one.

### A prediction, then its test

After $n=8$ and $n=27$ the value drops: $\mu(9)=3<4$ and $\mu(28)=8<9$. The volume bound does not force this, since it still allows $m^R$ just above the family point. The guess, written down before the run, was that the drop follows every family point in rank two and above.

| Rank | $m$ | $n=m^{R+1}+1$ | Value there | $m^R$ |
|---|---|---|---|---|
| 2 | 2 | 9 | 3 | 4 |
| 2 | 3 | 28 | 8 | 9 |
| 2 | 4 | 65 | 14 | 16 |
| 2 | 5 | 126 | 23 | 25 |
| 2 | 6 | 217 | 32 | 36 |
| 3 | 2 | 17 | 7 | 8 |
| 3 | 3 | 82 | 25 | 27 |
| 4 | 2 | 33 | 11 | 16 |

The drop appears in all eight cases. It does not appear in rank one, where the value at $m^2+1$ stays $m$ for $m=2..7$. So the peak pattern $(R+1,R+2,R+1)$ of #251 recurs at every $n=m^{R+1}$ tried in rank two and above. The left side and the peak are proved.

At the time of this pass the right side was exact in these eight cases only. The third pass, [WHY_PEEL_AND_UNLOCKS.md](WHY_PEEL_AND_UNLOCKS.md), proves it for every rank from two up.

### The residual

For $2\le n\le64$ in rank two the volume bound is attained at 15 moduli and missed at 48. From $n=23$ the gap is sometimes two. The value falls as $n$ grows only at 8 and 27 in that range.

The first pass set a kill test for R1: the bridge adds nothing if the exact values track the bound with a bounded number of exceptions. The table goes the other way. The bound is missed at most moduli, so the exact values are information the bound does not hold.

### What ran, and its status

[probe_peel_cube_packing.py](probes/probe_peel_cube_packing.py) is exact and uses the standard library only. It reproduces the 19 values of the first probe through the cyclic form, checks the family for 23 pairs $(R,m)$, checks the tiling cell by cell for $m=2,3$, and runs the drop tests. Its controls reject a search without the kernel condition, a perturbed generator, and the value 4 at $n=9$.

A second checker, working without sight of the probe, verified every value, the reduction, the family and the eight drops by its own method. Its search without the reduction reaches $n=14$ in rank two. Beyond that the values rest on the reduction and its proof. The hand proofs are not machine-checked. Details are in [AUDIT_LOG.md](AUDIT_LOG.md).

Novelty is not claimed. Cube tilings of tori and perfect codes in the maximum metric are a known subject. Two searches found no source that states the tiling family as a Davenport constant or records the drop after it, and no outside paper was read in full at the time. Both stay at "treat as known". A later reading found the tiling family for odd $m$ as Corollary 4.9 of arXiv:1512.05908, and the audit log records it.

## Finding 3: the next question for each bridge

Each row replaces a flat verdict with the question the peeling leaves open, and a result that would close it.

| Bridge | Question | What would settle it |
|---|---|---|
| R1 | Why does the value drop just after a perfect tiling in rank two and above, and not in rank one? A lattice tiling by cubes always contains a full column (Hajós). Does one unit of slack per axis still force a column? | Settled in the third pass by a counting proof that does not use Hajós's theorem. |
| R2 | The source counts sequences on three vectors, which are circuits. The full Davenport constant of the box allows more vectors, which are Graver elements. Is the longest one always a circuit? | An exhaustive run on the smallest box, $m=n=2$. |
| R3 | The flow is inward. Do the source studies prove something finer than the known transitivity criterion, such as the exact orbit at every level? | Reading Anashin's criterion in full against the statements of #216 and #231. |
| R3 | The independent check found full period with a constant term divisible by the prime. Is that hypothesis needed? | A proof without it, or a failing case at another prime. |
| R4 | Do the exceptional sizes, where the worst case drops by one bond, match the exceptions in Gadouleau and Zeng on the shared slice? | A side-by-side table on the slice with no paired pages. |
| R5 | The range test is exact because the trace is quadratic in the lens strength. With three lenses it is cubic. Does any finite exact test survive? | A three-lens cell where endpoint and turning-point checks miss an unstable band. |

## Limits

- The peeling ran on the five tested bridges only.
- The owner column rests on search summaries and on memory for the older literature. No outside paper was read in full.
- The drop after the family point was a conjecture in this pass. The third pass proves it.
- The classification into dictionaries is a judgment under the method's wording. A reader who finds a non-forced map in any entry should reopen it.
