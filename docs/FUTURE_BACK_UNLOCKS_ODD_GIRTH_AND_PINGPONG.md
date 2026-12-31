# Future-back unlocks: odd girth, Brouwer hubs and positive-part differences

Three studies peel a hard bound by the same move: replace one global estimate by a finite exact certificate, then lift it by a written argument. Labels: **Lean kernel-checked**, **exact rational Python-verified** (a script shipped in the named study), **paper proof** (written, not machine-checked), **open**.

## Odd girth bipartization

Study: [`erdos23-odd-girth-9-and-stability`](../studies/erdos23-odd-girth-9-and-stability/README.md). Write `D_2(G)` for the least number of edges whose deletion makes `G` bipartite.

| Statement | Status |
|---|---|
| `k = 3`: odd girth at least 7 gives `D_2 <= N^2/49` | Lean kernel-checked in [#309](https://github.com/Foundation-0/math0/pull/309); second certificate exact rational Python-verified |
| `k = 4`: odd girth at least 9 gives `D_2 <= N^2/81` | exact rational Python-verified plus paper proof |
| Stability, `O(eps^{1/3} N^2)` edit distance form | paper proof from the certificates; the sharp edit-distance form is open |
| Equality only on balanced `C_7` and `C_9` blow-ups | exact rational Python-verified plus paper proof |
| `k >= 5`, and triangle-free `N^2/25` (Erdos Problem 23) | open |

Unlock: the certificate for `k = 4` is a finite object, so the same pattern is the first thing to try for `k = 5`.

## Non-split Brouwer, `k = 3`

Study: [`nonsplit-brouwer-k3-r3-multihub`](../studies/nonsplit-brouwer-k3-r3-multihub/README.md).

| Statement | Status |
|---|---|
| `gap_3 >= 1/200` for non-split graphs | conditional on unshipped earlier note; exact rational finite cases only |
| `gap_3 >= 1/6` for maximum degree `D >= 39` | conditional on unshipped earlier note; exact rational finite cases only |
| Sharp infimum `2 - sqrt(2)` | open |

Unlock: peeling all high-degree hubs at once keeps the loss of order `1/D`, where peeling one hub at a time loses order 1.

## Positive-part differences

Study: [`posdiff-small-n-exact-r2`](../studies/posdiff-small-n-exact-r2/README.md), extending the small-n study in [#307](https://github.com/Foundation-0/math0/pull/307).

| Statement | Status |
|---|---|
| `h(1..10) = 1, 2, 3, 4, 5, 6, 6, 7, 8, 8` | exact rational Python-verified (integer classification) |
| Band Theorem (upper bound by a three-layer band) | paper proof |
| `h(11) = 9` | upper bound verified; lower bound from a compiled run not reproduced here |
| Conceptual lower bound for general `n` | open |

## What ties them together

The Brouwer and odd-girth arguments both lose information when restricted to a hub, and the report of the former records why the odd-girth cut rows do not transport. The positive-part study shares the decision-tree shape: order types cover coordinate comparisons. None of this is a theorem linking the three; it is a method comparison, not a result.

## Correction: colour barrier

The earlier claim that `k-2` positive colours cannot exclude `C_(2k-1)` is false at `k = 5, 6` (`(3,3,3)` on `C_9`, `(3,4,4)` on `C_11`). The sharp three-point barrier is `c_min(k) = ceil((2k-1)/3)`: `k = 4` still needs colour 3, but at `k = 5` four colours `{0,1,2,3}` already forbid `C_9`. Unlock: whether four colours suffice for `D_2 <= N^2/121` at `k = 5` is open.
