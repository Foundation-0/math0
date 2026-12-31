# Late queries, catalytic borrowing and recomputation

## Typed endpoints

Each vertex and relation pair holds a vertex or the missing symbol $n$. A put replaces the row, clear removes it, drop removes it only on equality with its object, and skip leaves all rows alone. Authorization is decided upstream. A query walks a relation sequence, stopping at the first missing row. This section concerns endpoints.

Provenance handles, additive constraints and learned extraction are separate observables.

The direct implementation maintains the rows. The version circuit in `compile_graph` uses constants for initial rows and overwrites. Each guarded drop reads the preceding version. A gather takes the previous endpoint and the $n$ candidate destinations. The first hop reads just the row of the literal starting vertex.

Induction first on events and then on hops proves agreement with direct scanning. Reusing a relation can give a row multiple consumers, including multiple positions of a single gate. Unused input codes receive deterministic results so each gate is total.

The two-cycle test writes $0→1$ and $1→0$ under one relation. Two hops from zero return zero. Exchanging the two row wires at the final gather returns one with exactly the same register budget. Both runs restore the borrowed bits. Restoration alone cannot certify causal wiring.

## Balanced composition

Write $T$ for the event count, $p$ for the walk length, $b$ for the bit length of $n$, and $L(z)=⌈log₂(max(1,z))⌉$.

**Composition theorem.** A read-only event sequence and query admit a circuit of word width $b$, maximum fan-in $d≤n+2$ and height $h≤L(T)+L(p)$. For each key and each interval of events, compute the transfer of every possible incoming row, including missing. A single event gives these constants directly. Bisect longer intervals.

For each input $x$, select from the right transfer at the index returned by the left transfer on $x$. This costs one gate of arity $n+2$ per incoming state, sharing right-hand outputs. Apply the completed transfer to missing. An overwrite can revive a missing row.

Now bisect the walk, using the final rows as single-hop maps. Here missing is absorbing, so only $n$ right-hand outputs are needed. Concatenation of intervals gives composition in time order. This proves the value and height bounds. Zero events or an empty walk require only constants on the corresponding side. The builder `balanced` materializes the circuit for inspection.

Random differential checks compare both materialised circuits with direct scanning. A three-event walk also runs through the catalytic evaluator.

In the registered circuit model the node description is indexed by the current root-to-node path. In a walk interval, child zero descends left with unchanged incoming state. Another child descends right with the selected constant input. At a walk leaf, read its relation and use the current vertex to determine the key. Start the event interval with missing and use the same descent rule.

At an event leaf, apply that event to the specified input. This decoder can be combinational for fixed dimensions. A uniform scan instead needs counters for interval endpoints, path position, key and incoming state, costing an additional $O(log(T+p+2)+log(nr+1))$ bits. Circuit construction and the audit observer are outside the work-tape claim.

Unfold each incoming arc independently. Induction in topological order shows that every occurrence has the same value. The translation invariant at every recursive return restores all non-target blocks even when those blocks hold partially computed sibling values. Thus `space(b,d,h,chunk)` applies unchanged. With chunking the core bound is $O(db+h log(db+2))$.

For fixed $n,r$ the balanced construction takes logarithmic active space in $T+p+2$, including the optional decoder above. A permanent record per event takes linear space for that fixed domain. An ordinary direct table also uses bounded space in this regime.

There is no universal linear lower bound for endpoint computation and no automatic square-root bound for unrestricted random-access DAGs.

## Sharp online obstruction

**Late-query theorem.** Suppose the event stream cannot be read again. The machine must answer any one-hop query announced only after the prefix. It may alter $K$ unknown borrowed bits but must ultimately restore every one. At exactly $T$ events the minimum additional persistent state in a finite-state model is

    L(M) bits,    M = sum from j=0 to min(T,nr) of binom(nr,j) n^j.

Each reachable table has at most $T$ occupied keys. Conversely, write each occupied row once and pad with skips. Two different tables are distinguished by a common query at a differing key. For a fixed table, the machine states reached from all $2^K$ initial borrowed strings must be distinct too, since a common continuation has to restore those strings.

Hence the state space has cardinality at least $M·2^K$. This proves the lower bound even if the borrowed bits are temporarily overwritten. For the matching upper bound, encode the table by rank in this finite family, leave the borrowed string alone and implement transitions and output by combinational lookup. All earlier prefixes also fit.

Time and input boundaries are supplied externally. For $T≥nr$ the count is $(n+1)^{nr}$. Two vertices, one relation and two events require four bits. Storage reductions from rereading immutable input do not contradict the bound.

## Exact Pareto sets

Work counts node invocations, including leaf reads, replays and the root. One catalytic invocation can perform many interpolation operations. This metric tracks recomputation and gives no processor-time prediction.

**Finite DAG game.** A configuration is the subset of vertices with cached $b$-bit outputs. A direct placement requires every distinct predecessor and one fresh slot. Erasure is free. The game ends when the root is present.

For an optional catalytic placement, designate any subset of the resident values as a protected cut, treat each reached cut vertex as a read-only leaf and evaluate the remaining cone by the core algorithm with an allowed chunk. Let $R$ be resident bits, $A$ protected bits, $P$ borrowed capacity of the chosen core plan and $S$ its total register budget. The placement peak is

    R + S − min(P, R − A).

The cut cannot be overwritten since its values must be readable during recursion. Other residents may overlap the arbitrary-state pool bit by bit. They are restored before packing the returned value into a fresh slot. At most $P$ pool bits and at most $R−A$ eligible bits can overlap. This gives both attainability and a matching lower bound under these placement rules.

The routine `frontier` starts at the empty configuration and propagates pairs of peak bits and work. Each edge takes the maximum with its own peak and adds its work. Dominated labels can be discarded because both operations preserve dominance and future choices depend only on the resident subset. Cycles never improve either coordinate.

Direct placement when enabled dominates a macro at that vertex. Exhausting the finite graph gives the exact frontier in this action language. `pebble` disables macros and counts slots. The game charges register capacity, including the core's internal controller for a macro. Moves are externally scheduled.

The planner's search memory and a controller to store a general sequence of moves are outside this game. The next family charges an explicit controller.

On the graph with leaves 0, 1, 2 and parent lists $3←(0,2),4←(1,3),5←(0,4)$, the pairs are $(3,7),(4,6)$ in slots and placements. Three slots force loss of 0 during placement of 4. Recomputing 0 suffices. Four slots keep 0 throughout. Permanent assignment uses six slots. For one-bit words the hybrid game gives the same frontier on this example.

**Complete trees with a uniform split.** For a complete $d$-ary tree ($d≥2$) of height $h≥1$, choose a bottom height $j$ for catalytic evaluation, and run the remaining $H=h−j$ levels by depth-first postorder. Enumerate every chunk from 1 to $b$. Put

    F = d^H,    I = (F−1)/(d−1),    R = b(d−1)H,    C = L(I+F+1).

A $C$-bit postorder index selects an instruction or halt. It stays fixed throughout a macro. The index determines the path, slot addresses and occupied prefix by fixed decoding. There is no second recursion stack for the upper tree. At a bottom call the number of dormant siblings is at most $(d−1)H$ and the all-last-child path attains it. None of these siblings is a dependency.

Direct placements peak at $D=R+2b$ for $H>0$, attained when placing the lowest all-last-path parent while retaining its inputs. Put $D=0$ if $H=0$.

For $j>0$, take $P,S$ from the bottom core and $N$ interpolation samples at each internal node. The exact pair for this register layout is

    peak = C + max(D, S + max(0, R−P)),
    work = I + F · sum from i=0 to j of (2dN)^i.

The index is reserved throughout. Remaining space can be reused across direct and catalytic steps. The pool can overlap dormant siblings even when their bit boundaries cross symbol boundaries. The output compresses to $b$ bits upon return. The work formula follows from the forward and inverse child visits at each sample. For $j=0$ use $C+D$ bits and $I+F$ placements.

These peaks are attained, so sorting all choices and retaining strict decreases of work proves optimality within the uniform family. The instruction decoder, read-only input and combinational arithmetic are outside the registered state.

At $b=32,d=2,h=16$, `uniform_frontier` returns 14 nondominated points. Pure direct traversal uses 593 bits and 131,071 visits. The least space is 395 bits at $j=13$, chunk 8. Here 88 of 96 dormant bits back the entire borrowed pool. The cost is $7+8·∑_{i=0}^{13}8164^i$ visits. This saving is expensive even before accounting for arithmetic.

## One discarded bit

**Precision cliff.** On a live borrowed state, if two possible preimages collapse to the same complete machine state and their required restored outputs differ, deterministic continuation cannot restore both. Non-injectivity on unreachable inputs alone says nothing. Lossy computation inside a pure gate is allowed when the translated output is defined exactly and no information about the borrow is lost.

The function `cliff(h,w)` starts with $x=(0,…,0,1)$ in words modulo $2^w$. At level $i<h$, add $2x_{i+1}$ into $x_i$, recurse, then subtract $2x_{i+1}$. With exact arithmetic all words return unchanged. In the matched trial only the deepest word is truncated to an even integer once. The deepest difference is $−1$ and the unwinding error satisfies

    e_i = −2 e_{i+1},    e_i = −(−2)^(h−i) mod 2^w.

Thus the top error has signed magnitude $2^h$ while $h<w−1$. At distance $w$ and beyond the error wraps to zero, yet the deepest word remains corrupted. At height six with eight-bit words the damaged tape is $(192,32,240,8,252,2,0)$. The damaged tape itself is a second initial tape that collides with the chosen one at truncation.

Indeed the exact forward map is the inverse of the unwinding map, so it sends the damaged tape back to the truncated state. Truncation is idempotent. This is a recursive fixed-point counterexample. It does not predict a universal error rate for other circuits or imply that every floating-point operation destroys restoration.
