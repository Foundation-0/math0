# A two-tape block graph with one control bit per time block

The machine in `williams_blocks.py` specializes the method of [Williams, §3.2, claims 3.4-3.5](https://arxiv.org/abs/2502.17779v1). One bit describes both heads at a boundary. A single vertex carries both updated blocks, and one of its data dependencies also transmits the preceding consistency check. This gives indegree at most two, including that check.

## Machine and observation

Fix positive integers \(k,B\). Each of two doubly infinite binary tapes starts with its head at cell zero, moving right. Tape zero contains the bits of a nonnegative integer \(x\) in increasing order from cell zero, low bit first. Every other cell is zero. The initial state bit is \(q=0\). At each of \(Bk\) transitions the machine reads \(a,b\), writes and changes state simultaneously by

\[
(a,b,q)\longmapsto (a\oplus q\oplus 1,\ a\oplus b,\ a\oplus b\oplus q).
\]

Normally both heads move one cell in their current directions. At every \(k\)-th transition the head numbered by the **new** \(q\) stays and reverses direction. The other head moves as usual. A fixed \(k\) defines a finite control with a phase modulo \(k\), two directions and one state bit. Changing \(k\) changes this machine family. No general block-respecting compiler is assumed here.

Tape block \(z\) comprises cells \(kz,\ldots,kz+k-1\). A head always begins a time block on the appropriate endpoint. Both moving across a boundary and reversing in place maintain this property. Thus exactly one block per tape is read and updated per time block.

The observation returned by `direct` and `solve` is the entire boundary-state word, low bit earliest, and both blocks just written at the last transition group, low cell first and tape zero low. The observable includes all boundary moves and the final state. It does not materialize the final tapes.

## Reconstruction and uniqueness

For candidate bits \(c_0,\ldots,c_{B-1}\), head \(a\) starts at \((z,s)=(0,1)\). At boundary \(i\) update

\[
(z,s)\gets
\begin{cases}
(z,-s)&a=c_i,\\
(z+s,s)&a\ne c_i .
\end{cases}
\]

A forward scan to time \(j\) gives the position and orientation. Running those same steps backwards until the coordinate first matches gives the last writer of this block. On a miss, read the initial block. This costs at most \(2j\) boundary inspections per head. Each position lies in \([-B,B]\).

Two signed positions, two signs, a two-bit phase (forward, reverse, found, absent) and one scan index suffice for the scan itself, using \(2\lceil\log_2(2B+1)\rceil+4+\lceil\log_2(B+1)\rceil\) bits in a serial implementation with fixed head, target index and read-only guess. The bound for that scan excludes callers and the transition.

A vertex reads at most one earlier writer per tape. For \(j>0\) the head that stayed supplies parent \(j-1\), so every error will reach the root. A valid result is the \(2k\)-bit pair of blocks. An extra high bit signals failure, with canonical failure word \(2^{2k}\). Any parent with that bit set forces failure, defining the local function even on unused interpolation inputs.

Otherwise replay the block from \(c_{j-1}\) or initial zero and reject if the new state disagrees with \(c_j\).

Induct on \(j\). Agreement through \(j-1\) supplies the true incoming blocks by the last-writer rule, the true orientation and the true initial state. The step agrees precisely when the next guess bit is correct. Earlier disagreement propagates by the immediate edge. There is consequently exactly one accepted word among \(2^B\) candidates.

Viewing the accepted word as an integer \(c\), ascending search takes exactly \(c+1\) trials. The tree expansion has height \(B-1\) in edges, even for wrong guesses.

For an additional configuration check, `final_block` validates a candidate then answers a query for a single block of either final tape. Scan backward to its last visit and evaluate the root of that prefix using the truncated word. Without a visit the initial data persists.

The head position after the run follows from the same forward scan through all boundaries, taking the left endpoint if moving right and the right endpoint otherwise. The diagnostic checks both heads and 6,144 final blocks over all 384 short traces, including untouched cells.

These independent readback queries go beyond the output contract below and require an additional index when iterated.

## Storage contract

The graph description is exactly \(B\) bits. For fixed \(k,B\), use a registered circuit in which the child lookup, local transition and input access are combinational. Unroll the scans above with masks for the requested index and wire each head's orientation into the within-block read order. Decode the current vertex by traversing the child choices already held in the evaluation path.

No vertex table, separately registered edge address or remembered closure is needed. A failed root's completion advances the same \(B\)-bit register and restarts the evaluator. Success exposes that register and the root data on the output wires. This costs **exactly \(B\) additional state bits** over the chosen tree evaluator with \(b=2k+1,d=2,h=B-1\).

Gates, combinational depth, read-only input and external recording of the result are excluded. The scan count above describes an alternative way to compute addresses, and is separate from this registered-circuit count. In a serial simulation one must also budget the caller, transition, and addressing state.

With packed tree evaluation this gives \(O(k+B\log(k+1))\) registered bits. For \(t=Bk\) and \(k\) of order \(\sqrt{t\log t}\) the bound is \(O(\sqrt{t\log t})\). This is a family-specific space calculation. A direct implementation of this particular transition rule may exploit further structure.

## Reproduction

The default `trial` runs a diagnostic dynamic program and retains intermediate values. Passing the evaluator module as `core` to `trial` or `solve` uses implicit tree expansion with no memoized vertex table. The optional `chunk` keyword sets the interpolation packing width and defaults to one. Instrumentation, Python objects and diagnostic comparisons are outside the registered model.

Both variants use the same local block transition. The distinct `direct` oracle uses sparse cell dictionaries and updates the physical heads on every step.

The demonstration enumerates all words for \(1\le k\le4,1\le B\le6,0\le x<16\). It also tests the true word and one corrupted word on six longer traces through \(B=128\), for 390 traces and 8,076 candidate checks in the dynamic program. The catalytic demonstration checks two searches with nonzero borrowed registers.

| Input | Width | Blocks | Accepted word | Last payload | Feature |
|---:|---:|---:|---:|---:|---|
| 0 | 1 | 4 | 2 | 1 | The last vertex reads vertices 2 and 0 |
| 1 | 2 | 2 | 1 | 4 | Tape one reverses over two distinct cells |

For the first trace the payloads are \(1,2,2,1\). The two rejected words and the accepted word all run through the catalytic evaluator. Every trial uses the same caller tape. The local field operations restore all borrowed registers before the next word.
