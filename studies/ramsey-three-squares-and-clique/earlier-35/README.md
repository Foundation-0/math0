# Earlier 35-vertex witness: fixed-edge extension obstruction

The current lower bound is at least 37 from the [36-vertex certificate](../README.md), merged as [#396](https://github.com/Foundation-0/math0/pull/396). This supplement retains only the earlier 35-vertex matrix and the associated extension analysis from #404, not a competing lower-bound announcement.

The earlier witness proves 36 as a lower bound, superseded by 37. That weaker theorem does not imply the stronger result. The supplied matrix has 595 edges, split 86/86/86/337. Independent reviewers of #404 checked the original witness and its Lean proof.

Run from this directory:

```sh
python3 -I -B structure.py
```

The fixed-edge extension test counts 228 maximal compatible neighbour sets for each square colour (99 of size three, 119 size four, 10 size five). The old black graph has 876 triangles. In all 11,852,352 triples of maximal sets, even allowing overlap, at least 48 black triangles miss their union. Hence assigning the 35 edges from a new vertex cannot extend this particular 35-vertex colouring while its existing edges remain fixed. It does not exclude a different 36-vertex colouring; #396 provides exactly such a colouring.

The original standalone proof and deterministic search remain available in #404's earlier commit `ad2ac2200f27b808a6b5957a743020d88032950b`; this supplement does not duplicate those files on main.
