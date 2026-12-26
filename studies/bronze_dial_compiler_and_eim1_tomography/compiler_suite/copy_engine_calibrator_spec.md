# Copy-engine calibration kit (Step-0 kill gate)
**Question.** Does the (a, b, ports) model predict your engine well enough to trust the compiler? If not, stop: nothing else in this suite is worth deploying on that engine.
**Status.** The gate logic is tested on seven synthetic engines. **No real engine has been measured.**

## Protocol

1. **Pick one tile size** and keep it fixed. Repeat the whole kit for each tile size you ship.

2. **Get the probes.** `copy_engine_probes.csv` has 222 programs: 36 to fit, 186 held out (other sizes and buffer counts). `copy_engine_calibrator.py program ID` prints one as a list of reads and writes with buffer numbers.

3. **Program the engine.** One in-order queue. Each write waits for its own read. Each read waits for the write that frees its buffer. Use per-transfer completion counters or semaphores. If the engine only offers full fences, use them; the gate will then report that the model does not apply.

4. **Load all descriptors before starting**, so that descriptor fetch is not what you measure.

5. **Quiet the system.** Fix the clocks, stop other users of the engine and the memory, and warm up with 100 discarded runs.

6. **Time each probe 31 times** in shuffled order, from the start doorbell to the last write completing. Record the median. Use a timer at least 100x finer than the shortest probe.

7. **Judge.** Write `id,time` for all 222 probes, then run `copy_engine_calibrator.py judge measured.csv`.

## Gate (fix before measuring)

- **PASS** needs both: median held-out error <= 5%, and no reversal. A reversal is a pair of orders at equal N and B where the model says one is faster and the engine says it is over 3% slower.

- **KILL** otherwise (exit 1). Do not refit on the held-out probes.

The fit searches a in {1..12, 16, 20, 21, 24, 32}, b in 1..6, and 1, 2 or 4 ports, separate or shared, plus a time scale and a fixed overhead. Different parameters can fit equally well, so treat them as a predictor, not as a description of the hardware.

## Synthetic trace suite (`selftest`)

| Engine | Verdict | Median error | Reversals |
|---|---|---:|---:|
| 1R+1W, scaled clock, 40 ns overhead | PASS | 0.00% | 0 |
| One shared port | PASS | 0.00% | 0 |
| 2% timer noise | PASS | 0.95% | 0 |
| Read latency 20 + {0,1} | PASS | 0.42% | 0 |
| Read latency 6 + {0,1,2} | **KILL** | 2.14% | 7 |
| Full fences | **KILL** | 11.10% | 4 |
| Latency grows with load | **KILL** | 6.65% | 0 |

The fifth row is why the reversal test exists: the median error alone would pass that engine. A batch waits for its slowest read, so jitter hurts batches more than interleaved orders and flips near-ties.

## If it says KILL

| Symptom | Likely cause | Next step |
|---|---|---|
| Errors grow with B | Bandwidth-limited, latency rises with load | Add a load term, then re-gate with **new** held-out probes |
| Interleaved orders all slow | Fences, or a cost per direction change | Compare with `run_fenced`; prefer batches |
| Error constant per descriptor | Descriptor fetch | Recheck step 4 |
| Small error, a few reversals | Latency jitter | Plan with maximum latency; ignore predicted gains under 5% |

## Interface notes

- Linux [`dmatest`](https://docs.kernel.org/6.8/driver-api/dmaengine/dmatest.html) checks channels and reports throughput for its own copy tests. I found no option for a custom program order, so expect to write a small dmaengine client.

- A scatter-gather descriptor can describe a whole copy. Check that your engine can order the read and write halves separately before using the interleaved probes.
