# EIM-1 Bronze Dial scheduling theorems

The Bronze Dial turns a four-tile copy program into a timing diagram. This project proves five scheduling results from that diagram and its companion images. The [standalone verifier](verify_theorems.py) uses integers and rational numbers from the Python standard library.

A tile is read into one of $B$ single-ported buffers, then written out of it. A beat is one discrete time step. We use $N$ for the number of tiles, $T$ for the finish time and $H$ for excess holding. The formulas specify how latency, issue order and ports change the result.

## 1. Critical buffer count and buffer parity

Give each read latency $a$ and each write latency $b$, both positive integers. Assume unlimited ports, round-robin buffer assignment and release at write completion. In first order, the program issues each tile's read and write before the next tile's read. Multiple issues can share a beat when their dependencies allow it.

$$
B_c=1+b/a,\qquad
T_{\rm first}=\max\left(Na+b,\lceil N/B\rceil(a+b)+((N-1)\bmod B)a\right),\qquad
T_{\rm story}=\lceil N/B\rceil(a+b).
$$

For read starts $x_i$ with $x_0=0$, first order has edges $x_i\ge x_{i-1}+a$ and $x_i\ge x_{i-B}+a+b$. Omit terms with negative indices. Each $B$-step edge trades $Ba$ for $a+b$. Taking none or as many as fit gives the two terms in the maximum once the last tile finishes. The serial bound $Na+b$ is reached if $N\le B$ or $B\ge B_c$.

Each buffer can finish at most $\lfloor T/(a+b)\rfloor$ tiles. Reading a batch of $B$ together and writing it together attains the resulting bound. At $a=b=1$, the exact optimum is $2\lceil N/B\rceil$. It is 4 for $N=6,B=4$, where dividing the 12 transfers by 4 would give 3.

At $(N,B,a,b)=(16,2,1,8)$, batching takes 72 beats, doubling in first order takes 39, and combining both takes 36. In this unlimited-port model, doubling the buffers in first order strictly beats batching at the original capacity if $N>B$ and $2B\le B_c$. For $(N,B,a,b)=(4,2,2,3)$, $B<B_c$ still holds and batching wins 10 to 11.

For a fixed nonempty buffer word $w$ and beat capacity $k$, a beat may use each buffer at most once. Each minimal forbidden block gives an interval of cut positions that must contain a cut. Choose the right endpoint of the interval that ends first, then repeat on the intervals it misses. The chosen intervals are disjoint, so the cuts attain the lower bound from interval packing.

If $\nu$ is the maximum number of disjoint conflict intervals, this proves $T_{\min}(w,k)=1+\nu$. Each row of the cut incidence matrix has consecutive ones, so the matrix is totally unimodular and the linear relaxation has an integral optimum.

The vertex cover matrix of a five-cycle $C_5$ has determinant of magnitude 2. Half on every vertex and half on every dual edge certify an LP optimum of $5/2$. An integer cover needs 3 vertices.

The vertex cover incidence matrix of an even cycle such as $C_4$ is totally unimodular because the cycle is bipartite. The corresponding matrix of an odd cycle has determinant of magnitude 2.

For cyclic conflict intervals, try each cut in a shortest interval and solve the remaining intervals with the line greedy algorithm. Taking the smallest count gives the exact answer.

## 2. Exact retiming with separate read and write ports

Let there be $P$ read ports and $P$ write ports, each accepting one issue per beat. A write starts at least $L\ge1$ beats after its read and releases the buffer one beat later. Keep each direction in tile order and allow the two directions to interleave. For $m=N-1$,

$$
X_m=\max_{0\le j\le\lfloor m/B\rfloor}
\left[j(L+1)+\left\lfloor(m-jB)/P\right\rfloor\right],
\qquad T_{\rm opt}=X_m+L+1.
$$

A read port gives a $P$-step edge of weight 1 and buffer release gives a $B$-step edge of weight $L+1$. Every feasible schedule obeys these bounds. The longest path over these edges gives the earliest read start $x_i=X_i$. Shifting each read by $L$ gives write starts $y_i=X_i+L$ that obey the same port spacing and attain the bound.

First order at doubled capacity takes $NL+1$. Retiming beats it exactly when $X_m<mL$. For $m>0$ and $B>1$, the strict cases are $L>1$, or $L=1$ with $P>1$ and either $B>2$ or even $N$. With $L>1$ both edge types have weight less than their step length times $L$. At $L=1$ and $P>1$, equality requires $B=2$ and only buffer edges, so $m$ must be even.

| $N,B,L,P$ | First order at $2B$ | Batched at $B$ | Retimed at $B$ |
| --- | ---: | ---: | ---: |
| $16,4,4,1$ | 65 | 29 | 23 |
| $16,4,1,1$ | 17 | 25 | 17 |
| $4,2,1,1$ | 5 | 5 | 5 |

For one read and one write port with $L=1$ and $B\ge2$, first order at $B$ already attains the lower bound $N+1$. A batch of $s\ge2$ tiles spans $2s-1$ beats. At a boundary the next batch can start its first read on the previous batch's last write beat. A final singleton needs two beats. Summing gives $2N-2\lceil N/B\rceil+1+[N\bmod B=1]$.

With $P$ shared ports, unit latency and full batches with $P\mid B\mid N$, each batch takes $B/P$ read beats and the same number of write beats. That fills the ports for the lower bound $2N/P$ beats. Each tile spends $B/P-1$ extra beats in its buffer, so increasing a full batch beyond $P$ at these aligned sizes costs $H=N(B/P-1)$ without speeding up the schedule.

With equal read and write latency $L>1$ on $P$ shared ports, the useful batch cap is $PL$ for aligned full batches. At $PL\mid B\mid N$, batches of size $PL$ already reach the bound $2N/P+L-1$, so larger aligned batches cannot improve it. With $P$ ports in each direction and latencies $a,b$, $B=P(a+b)$ reaches the port limit.

### Certifying in-order schedule linearizer

[`dial_scheduler_ref.py`](dial_scheduler_ref.py) sorts a legal retimed schedule by issue time to produce an ordinary in-order program. Each transfer can issue by its original time because its predecessors have already issued by theirs and the original schedule had enough port capacity at that time. The replay checks matched the retimed finish time on all 6,048 machines.

At $N=16$, $B=4$ and read and write latencies $a=4,b=1$ with one port in each direction, the in-order program runs in 23 beats, down from 65 in first order ($2.83\times$).

Three buffer reuses and three read port steps give $X_{15}\ge 3(4+1)+3=18$. The final read and write take five more beats, proving 23 optimal among legal tile-order schedules.

The planner reaches its lower bound on 4,032 of 4,032 machines with separate ports and 1,849 of 2,016 with shared ports. Optimality for the remaining 167 shared-port cases is open in this check.

At $B=P(a+b)$ the separate ports can run at full rate. In the example a fifth buffer brings the finish time to 20 beats, and a sixth leaves it at 20. For a fixed dial program, the per-beat counter pair `(#I, #O)` records read and write issues and recovers the rhythm. The pair is lossless across the 159 dial schedules. The signed difference alone gives nine collisions.

Run the reference script with the same interpreter flags as the verifier below. It generates the dial schedules locally and skips four codec checks when the optional register is absent.

## 3. The Pareto frontier and the area of unfinished work

There are 159 complete dial schedules. A rhythm lists the number of transfers per beat. Here $B$ counts installed buffers and $H=\sum_i(o_i-i_i-1)$, with $i_i,o_i$ the read and write issue beats of tile $i$ in the unit-latency model. Minimizing $(T,B,H,A/\pi)$ gives three points.

| Program | Rhythm | $T$ | $B$ | $H$ | $A/\pi$ |
| --- | --- | ---: | ---: | ---: | ---: |
| `A` | `11111111` | 8 | 1 | 0 | $43/3$ |
| `story.AB` | `2222` | 4 | 2 | 0 | $43/6$ |
| `story.ABCD` | `44` | 2 | 4 | 0 | $43/12$ |

Every row has $BT=8$ and $A/\pi=43/(3B)$. Filling each beat as far as the fixed word allows completes at least as much work at every boundary as any other schedule on that word. The five dial words attain $H=0$ at these earliest cuts. Front-loading minimizes the area by the integral below. Comparing the five representatives gives the three rows.

Let $R(t)$ be unfinished transfers, interpolated linearly within each beat from 8 down to 0. The dial radius is $1+5R/8$, and one beat sweeps $\pi/4$. With $W_j=\int_0^T R(t)^j\,dt$, polar area gives

$$
8A/\pi=\int_0^T(1+5R/8)^2\,dt=T+\frac54W_1+\frac{25}{64}W_2.
$$

Write $k_j$ for completed work after beat $j$, $z_j=4-k_j$, $U=\sum_{0<j<T}z_j$, $D=\sum_j(k_{j+1}-k_j)^2$ and $V=\sum_j(z_j^2+z_jz_{j+1}+z_{j+1}^2)$. Expanding the integral gives $1536A/\pi=2352T+840U+25V$ and $2V=96+6\sum_{0<j<T}z_j^2-D$.

Equal area fixes $T\bmod5$. The only possible unequal counts are 2 versus 7 and 3 versus 8. Their area ranges are disjoint. At fixed $T$, $V\le132$ forces equal $U,V$, since any nonzero difference in $V$ would be a multiple of 168. Equal $U$ fixes the parity of the second moment. Possible $D$ values at each $T$ span at most 6, so the equation for $V$ forces equal $D$ and equal second moments.

Complementing the interior cut sets in $\{-3,\ldots,3\}$ reduces the problem to sets of at most three values. The only distinct triples with equal first and second moments are the Prouhet–Tarry–Escott pair $\{-3,1,2\}$ and $\{-2,-1,3\}$, with sum 0 and sum of squares 14. They and their complements give `2141` and `1412` at $11383/1536$, then `13112` and `21131` at $6905/768$.

## 4. Stall–bubble duality and the Marionettes timing graph

Ask issues the next transfer. Wait closes the beat. Count each decision prefix separately and require Wait after the last issue. At an empty beat that can issue, only Ask is live. After an issue, Wait is live and Ask may also be live. Counting Ask edges by source and by their unique target pairs each ready empty beat with one nonempty Wait-only state.

If the machine exposes $J$ empty beats where Wait must advance time, those add $J$ blocked Asks. Thus `#blocked Ask - #blocked Wait = J`. The dial has 224 of each and $J=0$. A single read with latency 3 and its write has counts 4 and 2.

In one run, with `blkAsk` and `blkWait` counting blocked moves along that run, `early_waits = blkWait - blkAsk + bubbles`. An early wait closes a nonempty beat while Ask is legal. A bubble is an empty beat that must advance time.

The program `story.ABCD` shows three limits of the identity.

| Rule change | Count or effect |
| --- | --- |
| End on the last Ask | 108 extra blocked Waits relative to blocked Asks |
| Merge prefixes with the same future in a partial DFA | 5 blocked Asks and 8 blocked Waits in the quotient |
| Allow discretionary empty Wait | 116 blocked Asks and 0 blocked Waits on the original decision prefixes |

Give tile $i$ durations $a_i,b_i$ on serial read and write stations, and starts $I_i,O_i$. Earliest starts take the maximum of predecessor finish times or issue constraints. Omit terms with negative indices.

$$
I_i=\max(I_{i-1}+a_{i-1}, O_{i-B}+b_{i-B}, O_{i-1}),\qquad
O_i=\max(I_i+a_i,O_{i-1}+b_{i-1}).
$$

With two buffers and free interleaving, the first two inputs to $I_i$ already have maximum $O_{i-1}$ by the second recurrence. In ordered issue with any $B\ge2$, write serialization gives $O_{i-B}+b_{i-B}\le O_{i-1}$. Both models yield the same starts.

Removing the release and issue-order edges gives the Marionettes serial-station recurrence. In finish times it adds a task's duration to the later finish of its predecessor on the tile or on the station.

## 5. Fast and slow clocks

Issue one frame every $R$ fast beats into $B$ cyclic slots. A frame holds its slot for $L$ beats and releases one beat after consumption. The first reuse is $BR$ beats after its prior issue, so every reuse stays on time exactly when $BR\ge L+1$. At $R=4$ and $L=4,8,12$, the minimum capacities are 2, 3 and 4.

For irregular consumption times, the gap between uses of a buffer must still be at least $L+1$. Startup and port limits can cause stalls even when every gap passes. The $O(N)$ forward plan in `prefetch` checks all three constraints. Feasibility is monotone in $B$, so `size_prefetch` uses binary search to find the smallest feasible capacity.

A balanced carry word schedules a fractional event rate $p/q$. Emit $e_t=\lfloor(t+1)p/q\rfloor-\lfloor tp/q\rfloor$. The error on any window is the difference of two endpoint floor errors. It has magnitude at most $(q-1)/q$ for coprime $p,q$.

Any periodic binary word with $p$ ones has all $q$ distinct residues among its scaled prefix errors modulo $q$, so its error spread is at least $q-1$ in scaled units. The 8:5 colour word reaches the optimal window error bound of $12/13<1$ event. Exactly 13 of the 1,287 placements of eight events in 13 slots attain that spread. Grouping the eight events first raises the spread to $40/13$.

## Honest Falsifications & Nulls


- **Spiral area and buffer energy.** $A/\pi$ charges unfinished work. Buffer residency is $H+2N$. The same `2222` rhythm permits $H=0$ with `RR WW RR WW` and $H=4$ with `RR RR WW WW`. Of 106 areas, 34 admit different $H$. At nine transfers, `113112` and `121131` have the same area $5657/486$ and are distinct even up to reversal.

  Adding minima, maxima and their first positions to $(T,W_1,W_2)$ still gives matching summaries for `1131124` and `1211314` at 13 transfers, the first collision with at most four transfers per beat. A summary mismatch certifies `DIFFERENT`. A match gives `UNKNOWN`.

- **Image 08 writeback.** The trace is `R RW RW RW W`, with four reads and four writes and one full beat per write. The octave between read and write marks identifies the roles. It leaves the issue rate unchanged.

- **Image 10 bank allocation.** On fixed $M=32$ banks with 32 simultaneous requests, unit stride gives peak load 1 and zero colliding pairs. Golden-angle placement gives peak 2 and 2 to 5 colliding pairs, depending on phase.

- **Braille concurrency.** Under independent within-cell rotations, the exact tail for 875 coincident pairs is about 0.0003233. Dropping lines 0 and 55 raises it to 0.0714. Those lines contain the opening and the restart.

- **Braille lag.** The two-slot, 32-second result had an add-one $p=0.0112$ in the seeded rotation experiment. It exceeds the six-test Bonferroni threshold $1/120$. The verifier recomputes the observed lag score and tests the correction using the recorded exceedance count.

- **Companion images.** The visual review found no additional timing diagrams in the 12 companion images.

## Run the verifier

From this directory, use Python 3.10 or later.

```sh
python3 -I -B verify_theorems.py
python3 -I -O -B verify_theorems.py
python3 -I -B -W error verify_theorems.py
sha256sum -c SHA256SUMS
```

The three Python runs give identical output. They check 3,072 asymmetric cases, all 159 dial paths, 200 timing profiles and the rotation distribution using the previously published raster's channel masks. The Image 08 checks use the extracted band scores. The results concern the scheduling model and the recorded artifacts. Chip throughput and power need separate measurements.
