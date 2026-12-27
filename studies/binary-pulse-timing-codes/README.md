# Binary pulse register

This package gives a link designer three ways to encode a binary signal. One limits equal voltage runs, one separates noisy pulse times, and one corrects bursts with a parity cube. The code and proofs use integer slots and count every transmitted high.

[Findings](FINDINGS.md) compares payloads, timing requirements and energy. [Report](REPORT.md) derives the counts, specifies the receivers and proves where each guarantee stops.

## Replay

Run the commands from this directory with the pinned Lean 4.37.1 toolchain and its matching checker installed. The Python programs use only the standard library.

```bash
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2
sha256sum -c SHA256SUMS
python3 -I -B replay.py
lake build --wfail && lake env "$HOME/.local/bin/leanchecker" --fresh Pulse
```

The checker returns quietly on success. The build creates a local `.lake` directory which is excluded from the distributed files. The recorded axiom output is in `data/lean.txt`. The Python transcript is in `data/replay.txt`.

## Evidence

| File | Calculation |
|:--|:--|
| `register.py` | Branch counts, source labels, direct matrix traces, algebraic residues, parity columns and a receiver for jitter with flips or a burst |
| `dual.py` | Ballot counts, bounded compositions, resultants, a carry automaton and projection of tensor generators |
| `replay.py` | Isolated runs, optimisation and warnings checks, syntax inspection and corruption trials |
| `data/facts.json` | Exact common output with codewords, counts, checks and two end-to-end examples |
| `Pulse.lean` | Kernel proofs and finite arithmetic certificates using only `Init` |

The oracles have separate implementations. Neither imports the other or the replay harness. Each recomputes the evidence before comparing its canonical bytes. For a single replay use `python3 -I -B register.py` or `python3 -I -B dual.py`. Each accepts an alternate certificate path. The forward program can also emit fresh bytes to standard output with `--emit`.

The harness runs each program with `-I -B`, `-I -O -B` and `-I -B -W error`, then checks rejection of seven damaged files by each optimised program. The mutations cover queue counts, layer sizes, the transmission order, a characteristic polynomial, the burst profile, the jitter budget and a transmitted pulse.

## Reading the data

All positions start at zero. The first protected example uses 27 bits, the second 26. Both send rank 159. Each record gives the 24 arrivals, the ordered 64 parity bits as a string and all 129 pulse positions. A binary frame has a high exactly at these indices and a low in each remaining slot through 1,304.

| Key | Meaning |
|:--|:--|
| `polynomials` | Scaled characteristic coefficients in descending order, for arrival caps two through six |
| `histories` | Row $k$ counts drained runs of lengths $k$ through $2k$ at cap two |
| `labels` | Prefix lengths through eight bursts, then counts of logs, largest fiber and total label bits across all drained histories for each observation |
| `golden` | Linear count, cyclic count, residue count and collision distances at lengths one through 16 |
| `rll` | Counts from length zero through 16 at gap intervals 1 to 2, 2 to 6 and 3 to 15 |
| `wheel` | Sorted weights of the distinct phase words at each length through 16 |
| `layers` and `words` | Counts by weight through 29, then the 80-slot words at ranks zero, one, 159 and $2^{65}-1$ |
| `gaps` and `signals` | Size of the 144-slot dictionary, then schedule counts, first failing spans by jitter and the triples of slots, bits and highs |
| `split` and `disparity` | Stationary transition totals and high count for the state split, then equal and changed final signs for one through eight bytes |
| `order` and `examples` | Serial position to cube site and the transmitted examples |
| `profile` | Minimum box counts and failed cyclic window tests in the order of the report table |
| `natural` | Failed ordinary linear interval tests at single lengths 21 and 22, then paired lengths five and six |

## Proof boundary

The Lean module checks the general rank inverse, the split decoder, the golden carry recurrence and even-length distance with attainment. It checks layer and queue sizes, energy inequalities, the packed window tests, explicit supports, cell distances, timing inequalities, the slice bound and the matching count. All theorem declarations print their axiom dependencies.

For `layerOptimum` the integer radix is $2^{128}$. Each extracted coefficient comes from at most 29 factors and is at most $5^{29}$, so digits cannot overlap. For `cyclicWindows` the report explains the packed elimination, why the representative windows suffice and how their ranks imply a burst guarantee.

The asymptotic capacity proofs, the reduction from polynomial residues to integral carries, the interpretation of the rank algorithm and the complete channel argument are written proofs. The oracles exhaust the stated small cases and window placements. Larger encoder tests use selected ranks and basis words. They do not iterate through every 65-bit input. No physical link was measured.
