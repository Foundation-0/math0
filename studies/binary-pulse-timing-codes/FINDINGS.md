# What a dot can carry on one wire

A clocked binary wire has room for one bit per slot. For a link that pays for every high slot, an 80-slot block can carry 65 bits in 29 highs while limiting each run of either level to five. A different frame protects sparse pulses against timing error and long bursts. Its full cost is 1,305 slots for 27 bits.

The queue rate $\log_2(3+2\sqrt2)$ prices a missing description. Several arrival histories produce the same dots. Identifying the history costs extra bits per positive arrival, even when the receiver already has both binary logs. Treating that number as throughput would give more than two bits per binary slot.

## Where the energy advantage holds

Let $s$ pay for a slot and $p$ for a high slot in addition. Both costs are nonnegative. The table uses uniform information bits and counts each high slot, including consecutive highs. The cost of switching, clock recovery and logic is outside this model.

| Scheme | Bits per slot | High slots per bit | Timing condition |
|:--|--:|--:|:--|
| Unbiased binary | $1$ | $1/2$ | External timing |
| Manchester | $1/2$ | $1$ | One transition within each bit |
| 8b/10b data in the long run | $4/5$ | $5/8$ | Bounded disparity and runs at most five |
| Fibonacci stream with three states | $2/3$ | $2/5$ | No adjacent pulses, unlimited silence |
| Bounded runs, weight 29 | $65/80$ | $29/65$ | Known block start, runs at most five |
| Bounded gaps, 16 pulses | $33/144$ | $16/33$ | One slot of independent jitter |
| Protected frame | $27/1305$ | $129/27$ | Two slots of jitter after lock |
| Extra parity | $26/1305$ | $129/26$ | Longer burst correction after lock |

The 80-slot code beats Manchester and long-run 8b/10b for every positive total cost. It lacks Manchester's mandatory central edge and the running balance of 8b/10b. At fixed weight, starting low and ending high, 29 is the least possible weight for 65 bits under the run cap. One altered slot is always detectable.

Among unbiased binary, this block and the three-state stream, binary wins for $7p<30s$. The block wins for $7p>30s$ and $6p<35s$. The stream wins for $6p>35s$. Equality at either boundary ties the adjacent choices. The stream needs a separate clock or a limit on idle time.

Optimally shaped binary can use any of these words. A run-length code with the same constraints can use the same encoder. The comparison gives no general efficiency advantage over either class. The 16-pulse block attains the best possible whole-bit payload for its specified gap range, duration, pulse count and noise bound.

## Where protection pays

Number the 64 parity symbols in transmission order. A burst has span equal to the length of the shortest interval containing all its changed positions. Detection assumes a valid starting frame. Correction allows one unknown interval with arbitrary changes. The following bounds include both endpoints and are sharp.

| Payload | Detectable span in symbols | Correctable span in symbols | Detectable span in slots | Correctable span in slots |
|:--|--:|--:|--:|--:|
| 27 bits | 37 | 16 | $755-2J$ | $335-2J$ |
| 26 bits | 37 | 17 | $755-2J$ | $355-2J$ |

Here $J=0,1,2$ is the integer jitter radius of each pulse before any substitutions. The same detection spans allow correction of known erasures. The protected frame has Hamming distance 32, so it corrects 15 arbitrary flips. The interval and flip guarantees are separate. Each holds together with jitter.

Every 37 consecutive parity columns are independent in the 27-bit design. No ordering can detect every 38-symbol burst at this payload. For the chosen ordering, increasing unknown burst correction from 16 to 17 symbols costs at least one bit, even for nonlinear subsets. A single check on positions 6, 15 and 30 attains the bound.

Against increasing site order the permutation adds 320 slots to detection and 220 to unknown burst correction in the 27-bit mode. Only the wiring changes.

A receiver with known slot duration and unknown integer phase can acquire the frame at $J=1$ from a long gap followed by a pilot. At $J=2$ there is an ambiguous pair even without flips. Once locked the receiver handles $J=2$. At $J=3$ two codewords can give the same timed pulses. These statements assume no frequency drift.

[The report](REPORT.md) gives the coding rules, proofs, collision witnesses and scope of the computational checks. [The replay guide](README.md) lists the files and commands.
