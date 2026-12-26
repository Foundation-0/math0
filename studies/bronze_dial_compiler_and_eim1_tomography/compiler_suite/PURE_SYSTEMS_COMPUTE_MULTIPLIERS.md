# Pure-systems compute multipliers

**Status.** Every number is about an exact model and is checked by the named test. **No copy engine, SRAM or RTL was timed.** Speedups become real only after the Step-0 gate (`copy_engine_calibrator_spec.md`) passes on your engine.

**Notation.** N tiles, B one-tile buffers, read latency a, write latency b, h = a+b, P issues per cycle, v2(x) = number of times 2 divides x. Tests: X = `compute_multipliers.py`, C = `dial_compiler.py`, B = `bank_stride_lint.py`, V = `test_dial_verifier.cpp`.

| # | Multiplier | Best case in the model | Ceiling | Gives nothing when |
|---|---|---|---|---|
| 1 | Half-duplex turnaround | 1.37x speed, or 1.78x fewer buffers | < 1.5x speed, < 2x buffers | a = b |
| 2 | Overlap x residency | 6.4x against oversized buffers, **1.0x** against one-buffer contexts | min(ports, slots/h) | Contexts carry no fixed state |
| 3 | Latest-plan pooling | 5.7x fewer slots, 64 bursty streams | Number of streams | Bursts line up |
| 4 | Bank padding + primitive hash | 32x on a trapped walk | Bank busy time | Strides are already odd |
| 5 | Loop-closed plans | 22 descriptors instead of 2,097,152 | 2f, f = fetch cycles per descriptor | Descriptor fetch is not the bottleneck |

**Build 1 first.** It is new relative to the blueprint, needs only a different program order, and fixes plans that were wrong: 126 of the 167 shared-port plans the blueprint left "not proven" turned out to be slower than necessary, the worst by a third (24 cycles where 18 is possible) [C9].

---
## 1. Half-duplex turnaround (one port pool for reads and writes)

**Idea.** When reads and writes share ports, batching wastes cycles at every direction change. Instead, alternate g reads with g writes, where g is the largest power of 2 dividing the read latency. The latency is then an odd multiple of g, so each write burst lands exactly in the gap between read bursts.

**Formulas**

- Buffers for full rate: `B* = ceil(P*(a+b)/2) + (P odd and (a+b) even and v2(a) != v2(b))`. Separate ports need `P*(a+b)`.

- Schedule: `r = t for each t with (t/g) even`, `w = r + a + d`, `g = 2^v2(a+d)`. Here d = 1 if a is even and v2(a) != v2(b), else 0. For P > 1, the other ports run in read/write pairs with no delay.

- Tiles per period II at spacing s: `gcd(II,s) * floor(P*(II/gcd(II,s))/2)`.

- Long-run speedup over full batches with the same B* buffers: `1/2 + P*max(a,b)/(2*B*)`, exact at P = 1.

**Evidence.** B* buffers allow full rate and B*-1 never do: 72 of 72 machines, by searching the whole state graph [X1.2]. The closed-form schedule is legal on 384 machines [C19].

| a, b (P=1, N=512) | B* | Best old plan | Turnaround | Speedup | Buffers old plans need |
|---|---:|---:|---:|---:|---:|
| 4, 1 | 3 | 1196 | 1026 | 1.17x | 4 |
| 8, 1 | 5 | 1336 | 1030 | 1.30x | 8 |
| 16, 1 | 9 | 1424 | 1038 | 1.37x | 16 |
| 8, 8 | 8 | 1031 | 1031 | 1.00x | 8 |

Even port counts gain too: a=8, b=1, P=2 goes from 712 to 520 cycles (1.37x; a one-off run, not in the test suite). At a = b the closed form can be up to 8 cycles slower than batching, so the compiler keeps whichever is faster.

**Ceiling.** Speed < 3/2, buffers < 2x, both approached as b/a goes to 0.

**Obstructions.** (i) If a+b is even and v2(a) != v2(b), an odd cycle in the slot graph makes P(a+b)/2 buffers insufficient, whatever the order. (ii) A bus that charges idle cycles per direction change favours long bursts; the model charges none. (iii) Short runs: the periodic plans miss the optimum by up to 3 cycles on 23 of 2,016 machines, and exhaustive search covers those [C10].

**Kill gate.** Shared-port engine, a >= 4b, N >= 256, at B* buffers. Kill if the gain over the best batch size is below 10%, or if direction changes cost one cycle or more.

**Prior art.** Fitting operations into a periodic reservation table by adding delays is classic pipeline theory ([Patel and Davidson, 1976](https://dblp.dagstuhl.de/rec/conf/isca/PatelD98.html)). I found no source for the B* formula, but the search was brief.

## 2. Overlap x residency

**Idea.** Buffers above P*h do nothing. Release them, admit more contexts, and use issue-time linearization inside each context.

**Formulas.** S slots, F fixed slots per context, R total port pairs, p port pairs per context:

- `K = floor(S/(B+F))`, `X = min(R, K*min(p, B/h))` tiles per cycle. Retimed plans use B = p*h.

- `gain = min(R, K1*r1) / min(R, K0*r0)`. A simple-order context runs at r0 = 1/a once B >= 1 + b/a.

- For equal contexts sharing all ports, the makespan is exact: `T = h*floor((K*N-1)/(K*B)) + floor(((K*N-1) mod (K*B))/R) + h` for K*B <= R*h.

**Pooling theorem.** K contexts with B private buffers run exactly like one context with K*B buffers: 400 of 400 random machines [X2.1]. Splitting SRAM evenly costs nothing.

**Obstruction (the important one).** Every tile holds a slot for at least h cycles, so **no order and no partition beats `min(R, S/h)`** [X2.2]. Overlap and residency are therefore substitutes: each one reaches the same ceiling, and they do not multiply past it.

| F (S=40, a=4, b=1, R=8, p=1) | vs simple, B=8 | vs simple, B=2 | vs one-buffer contexts |
|---:|---:|---:|---:|
| 0 | 6.40x | 1.60x | **1.00x** |
| 3 | 6.67x | 2.50x | 2.50x |
| 8 | 6.00x | 3.00x | 3.75x |
| 15 | 8.00x | 4.00x | 5.00x |

Quote the last two columns. The first compares against buffers that were already wasted.

**Failure modes.** (i) Too few independent contexts to fill the slots. (ii) Shared ports already full. (iii) Only full fences for sync: the 65 -> 23 example falls to 65 -> 41 [C17]. Two retirement counters (reads done, writes done) are enough to get 23 [C11], so check that the engine has them before promising "zero hardware cost".

**Kill gate.** Measure tiles per cycle at equal S. Kill if the gain over right-sized simple order (B = ceil(1 + b/a)) is below 15%, or if throughput is over 5% from the formula.

## 3. Latest-plan pooling for irregular streams

**Idea.** Issue each prefetch as late as it can safely go. That holds the fewest buffers in every cycle, so many streams can share one pool sized for the peak of the sum, not the sum of the peaks.

**Formulas.** need[i] is when tile i is consumed, L the maximum latency, all in O(N):

- `s[i] = min(need[i]-L, s[i+P]-1, s[i+1])`

- One-time lead-in: `max(0, -s[0])`. Buffers: `max_i (i - #{j : need[j] < s[i]} + 1)`.

- `gain = sum_k B_k / max_t sum_k #{i : s_k[i] <= t <= need_k[i]}`

**Evidence**

- All 542 of 5,000 streams that pass the old margin test and still stall are repaired: 537 by a one-time lead-in of at most 7 cycles, 5 by more buffers. Both numbers are minimal [V5, V6, X3.1].

- The latest plan has the lowest occupancy in every cycle against every zero-stall plan, exhaustively on 150 small streams [X3.2].

- Synthetic bursty streams, slots needed: K=64 needs 1,408 with one worst-case size, 767 with exact private sizes, **247 pooled**. K=4 goes 64, 52, 24.

**Barrier hoisting.** The lead-in is one early start, not a barrier per tile. A stall that needs more buffers cannot be hoisted away, because shifting the consumer moves the buffer releases too.

**Ceiling.** The number of streams K.

**Obstructions.** (i) Eight identical streams in phase gain exactly 1.0x [X3.3]. (ii) Issuing late leaves no slack: any latency above L stalls. Add slack to L and accept a smaller gain. (iii) Shared read ports need one joint plan; these figures give each stream its own port.

**Kill gate.** Replay recorded release traces with maximum latency. Kill on any stall inside the declared limit, or if pooled slots exceed 80% of the private total.

## 4. Conflict-free bank layouts

**Formulas.** M banks, stride s, each access occupies its bank for `busy` cycles:

- Low-order bits, any M: `stalls/access = max(0, busy*gcd(M,s)/M - 1)`. Exact finite form checked on 8,200 cases [B2].

- **Twin-trap theorem.** For any GF(2)-linear map f, strides 2^e*(2^w+1) and 2^e*(2^w-1) hit exactly `2^rank(f(2^(e+i)) xor f(2^(e+w+i)), i < w)` banks per 2^w accesses: 2,144 of 2,144 [B3]. For the XOR fold at w = 5 the rank is 0. That is why 31 and 33 (and 62, 66) fail together.

- A **primitive** polynomial has full rank for every such stride unless M-1 divides w [B5].

| 32 banks, busy 32 | Strides 31, 33, 62, 66 | Worst over 1..256 | Mean over 1..256 |
|---|---:|---:|---:|
| low-order bits | up to 1 | 30.97 | **2.49** |
| XOR fold | 15.36 | 15.36 | 3.54 |
| x^5+x^4+x^3+x^2+1 (poly:61) | 1.77 | 9.24 | 3.81 |
| **odd pitch + low-order bits** | n/a | **0 on rows and columns** | n/a |

**Recommendation.** Pad the pitch to odd: at most one extra element per row, no hash hardware. Use a primitive polynomial only when the layout is fixed.

**Obstruction: "eliminate all traps" is impossible.** Among any M+1 consecutive addresses two share a bank, so every map, linear or not, has a conflicting stride of at most M [B8].

Also p-1, p, p+1 are never all odd, so on 2^g saturated banks rows, columns and both diagonals cannot all be stall free. The best pitch still costs one stall per access. Using 37 banks or a bank busy time of at most eight cycles removes that stall [B10].

**Ceiling.** `busy` times faster, on a fully trapped walk only. A program with 5% trapped accesses gains far less.

**Kill gate.** Bank-conflict counters on real strides. Kill if the padded layout is slower on any declared walk, or padding costs more than 1% memory.

**Prior art.** Prime bank counts (Budnik and Kuck, 1971, as cited in [US 6,748,480](https://image-ppubs.uspto.gov/dirsearch-public/print/downloadPdf/6748480)) and [polynomial interleaving (Rau, 1991)](https://www.bohrium.com/paper-details/pseudo-randomly-interleaved-memory/812342100669497347-15481).

## 5. Loop-closed certified plans

**Idea.** The optimal separate-port schedule repeats every h cycles, so store one period and repeat it.

**Formulas.** Let U = min(B, P*h):

- `r[i] = h*floor(i/U) + floor((i mod U)/P)`, `w[i] = r[i] + a`, `T = r[N-1] + h`.

- Descriptors: at most 6*P*h on every tested machine, against 2N [X5.2]. For N = 2^20, a=4, b=1, P=1: **22** against 2,097,152 [C14].

- `gain = max(T, 2N*f) / max(T, D*f)` for D descriptors at f fetch cycles each.

**Proof.** Lean 4 proves this schedule legal and its makespan minimal for **every** N, B, P, a, b (`closed_legal`, `closed_makespan`; reads in tile order). A checker then needs only the machine parameters, not N rows.

**Ceiling.** 2f at P = 1, and only while descriptor fetch limits the engine. If descriptors are prefetched in parallel with the data, expect about 1x speed and only the memory saving.

**Failure modes.** The engine must repeat a descriptor group with an address increment. Shared-port plans are periodic too, but `loop_plan` does not cover them.

**Kill gate.** Kill if loop mode is not at least 5% faster than a prefetched linear list and descriptor memory is not a constraint.

---
## How they combine
1 and 2 share one ceiling, `min(port rate, S/h)`, where the port rate is R tiles per cycle on separate ports and P/2 on a shared pool. **Do not multiply their speedups.** 3 raises the usable S. 4 restores the port rate that bank conflicts take away. 5 removes a separate front-end limit. The honest compound is

`X = min(front-end rate, port rate / (1 + stalls per access), S/h)`

so find the smallest term first and work on that one only.
