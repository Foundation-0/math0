# Dial compiler suite: findings
The suite covers steps 0 through 7. Cycle counts describe the scheduling model.

## New results

- **The blueprint's shared-port plans were often not optimal.** Of its 167 "not proven" cases, 126 can be beaten, the worst going from 24 to 18 cycles. All 2,016 shared-port machines are now settled: 1,929 by bound, 87 by exhaustive search alone.

- **Shared ports need half the buffers:** ceil(P(a+b)/2), plus one in a 2-adic exception, against P(a+b) for separate ports. Exact on 72/72 machines.

- **The optimal separate-port schedule has an O(1) formula.** Lean proves it legal and optimal for every N, B, P, a, b (reads in tile order).

- **The 2.83x (65 -> 23) needs per-transfer completion counters.** With full fences only, the best of the three orders tried gives 41 cycles (1.59x).

## Steps

| Step | Status | Key counts |
|---|---|---|
| 0 Calibration gate | 11/11 | 222 probes; passes 4 good and kills 3 bad synthetic engines. **No real engine measured** |
| 1 Compiler | 19/19 | Linearization 6,048/6,048; separate ports 4,032/4,032; shared 2,016/2,016 with all planner tiers; doubling rule 652/652 |
| 2 C++20 verifier | 9/9, parity 3/3 | 115,200 machines and 5,000 streams equal Python; 542/542 margin-only stalls caught |
| 3 Telemetry | 6/6 | Pair clashes 0, signed 9; `early_waits` 4,000/4,000 runs; first box collision at 13 transfers |
| 4 Lean 4.37.1 | Accepted | `Init` only, no `sorry` |
| 5 Bank lint | 12/12 | Strides 31/33/62/66 cost 15.33-15.36 stalls/access; twin-trap theorem 2,144/2,144 |
| 6 Wire codec | 10/10 | Optional archive replay yields 1,031 B framed mask, 918 B bare compressed and 930 B framed compressed. The default run uses synthetic rows. |
| 7 Arbiter | 7/7 | Service error 12/13 at 8:5, below 1 for 780 ratios. Python evaluates the arbiter expressions. SystemVerilog simulation is pending. |

## Multipliers (`PURE_SYSTEMS_COMPUTE_MULTIPLIERS.md`)

1. **Half-duplex turnaround:** up to 1.37x speed (ceiling 1.5x) or 1.78x fewer buffers. Build this first.

2. **Overlap x residency:** 6.4x against oversized buffers, but **1.0x** against one-buffer contexts with no fixed state. Nothing beats min(ports, slots/(a+b)).

3. **Latest-plan pooling:** 5.7x fewer slots on 64 synthetic bursty streams; 1.0x if bursts align. 537 of the 542 stalls need only a one-time lead-in.

4. **Bank padding:** 32x on a trapped walk. Removing every trap with a swizzle is impossible (pigeonhole).

5. **Loop-closed plans:** 22 descriptors for 2,097,152 transfers.
