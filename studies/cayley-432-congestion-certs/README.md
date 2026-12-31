# Cayley-432 congestion certificates

This study certifies the exact congestion properties of the 432-node degree-3 Cayley interconnect (AGL(2,3)) against the generalized Kautz comparator at the same node count and degree.

It is a standalone pure-math bundle: graph constructors, exact rational certificates, an independent zero-shared-code verifier, an in-memory mutation suite, and a sealing harness, all standard-library Python with no external dependencies. The headline result is an exact peak arc load of 1551/2 on Cayley-432 vs 2303/2 on Kautz-432, a reduction of exactly -16/49 (-32.65%) under equal-split shortest-path routing.

## What is certified

- Exact arc loads under unit traffic per ordered pair split equally over all shortest paths: Cayley-432 peak 1551/2, mean 2134/3, mean hops 2134/431, diameter 6, BFS layers [1, 3, 9, 26, 75, 173, 145], 0 reciprocal pairs; Kautz-432 peak 2303/2, mean 115015/162, mean hops 115015/23274, diameter 6, 8 reciprocal pairs.

- Vertex transitivity of Cayley-432, proven from the witness automorphism generators: the generated group has order 432 and acts transitively on nodes (one orbit).

- Edge connectivity lambda = 3 on Cayley-432, exact: node transitivity reduces the all-pairs minimum to source 0, and an independent Edmonds-Karp gives max-flow exactly 3 to all 431 sinks, matching the degree upper bound.

- Kautz-432 is not vertex-transitive (layer signatures differ across sources), so there we report source-0 all-sinks evidence (every max-flow equals 3) plus the degree upper bound lambda <= 3, not an all-pairs exact proof.

- Fault survival, orbit-rigorous: the group has exactly three arc orbits with representatives (0,1), (0,2), (0,3) and one node orbit, so certifying the node-0 fault and those three arc faults covers every single-node and single-arc fault by isomorphism. All four cases keep full reachability with worst diameter 7.

- Bisection width bounds [63, 272]: the upper bound 272 is recomputed here from explicit balanced cuts (first half by id, and the BFS-layer half); the lower bound 63 is pinned witness metadata from the degree-diameter study that produced the graph, cross-checked for consistency against the witness expansion lower bound 24/83.

## Scope and limits

The companion hardware evaluation at https://github.com/siliconcordat/loom/pull/16 reports NO_PROMOTION on both chiplet and rack arms at a matched 3 TX + 3 RX lane budget. Kautz has strictly lower mean hops, and once wire length, placement locality and p99 tail latency are enforced, the Cayley fabric wins only 1 of 5 chiplet gate workloads and 0 of 5 rack workloads.

The peak-congestion win does not convert to a matched-budget end-to-end or energy win. This bundle certifies the graph certificates only; collective schedule and workload numbers live in that evaluation.

## Reproduce

Python 3.14.8, standard library only, no network. Run from this directory:

```sh
sha256sum -c SHA256SUMS.txt
python3 -I -B run_r4.py --check
python3 -I -B verify_cayley_432_certs.py
python3 -I -B mutate_cayley_432_certs.py
```

Expected results: 8/8 sealed hashes OK, 62 verifier checks with 0 failures, 21/21 mutants killed with 0 survivors and 0 misattributed, 3-mode byte-identical battery parity under -I -B, -I -O -B and -I -B -W error, 0 __pycache__. The CI workflow repeats the checks on Python 3.11, 3.12 and 3.13.

## Files

- `topologies.py`, `math_certs.py`: graph constructors and the exact certificate library.

- `data/d_3_6.json`: the pinned AGL(2,3) witness, SHA-256 565a4317a028102b2d608aba5ada544b2a2f57ea461c0119b6036c8d2a0088de.

- `verify_cayley_432_certs.py`: the independent verifier (own witness loader, Kautz constructor, BFS, equal-split DP, Edmonds-Karp, fault survival, bisection cuts, automorphism orbits).

- `mutate_cayley_432_certs.py`: the in-memory mutation suite (21 mutants).

- `run_r4.py`: the sealing harness (3-mode parity, hygiene lint, exit-2 probes).

- `math_cert_results.json`, `R4_RECEIPT.json`, `SHA256SUMS.txt`: sealed verifier output, receipt and hash manifest.
