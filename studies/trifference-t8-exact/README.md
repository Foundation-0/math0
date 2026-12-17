# Twenty words in eight coordinates

A ternary code is trifferent if every three different words take all three symbols together in some coordinate. Write $T(n)$ for its largest possible size at length $n$.

**$T(8)=20$.** The [certificate](TRIFFERENCE_T8_CERT.json) contains the twenty words. The harder direction is an exhaustive exclusion of a twenty-first word in *any* code.

[Sascha Kurz, *Trifferent codes with small lengths*](https://arxiv.org/abs/2310.13563) already determined $T(7),T(8),T(9)$. The contribution here is an independent replay of the length-eight result and a refinement of the fourth-moment estimate in [the preceding study](https://github.com/Foundation-0/math0/pull/145).

## Why delete two classes?

Deleting seven words in a balanced column leaves fourteen. If we do this in two columns we get two fourteen-word codes, and the two have to agree on their intersection. Choose the deleted classes to intersect as much as possible, say in $r$ words. Their common surviving part has $7+r$ words in six coordinates.

This reverses the search. We start with the common part, build its two extensions, and ask which words could occupy the last cell. The two extensions already constrain one another before we place a single one of these last words. The [proof](THEOREMS_AND_PEEL.md) gives the exhaustive choices and the exact meaning of the counts.

| Length | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Attained here | 3 | 4 | 6 | 9 | 10 | 13 | 16 | 20 | 27 |
| Upper bound replayed here | 3 | 4 | 6 | 9 | 10 | 13 | 16 | 20 | 30 |

At nine, 30 follows by puncturing and [Kurz's enumeration](https://arxiv.org/pdf/2310.13563) gives the matching upper bound 27. No external classification enters the replay through eight.

There is also a separate analytic consequence of looking at which third words a pair permits. Resolving the repeated supports and triangles in the second distance shell gives $F\le377/162+3(5/6)^n$ without partitioning. The partition estimate still has leading constant two. The [remaining questions](FUTURE_BACK_UNLOCKS.md) distinguish these two statements.

## Reproduce

Use Python 3.10 or newer and a C++20 compiler available as `c++` on Linux or macOS. The single verifier embeds the entire integer search, compiles it in a temporary directory and runs six worker threads. Both parts use only their respective standard libraries. No solver, downloaded tables, installed packages or network access are needed.

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify_trifference_t8.py
```

The verifier reconstructs the branching counts and witnesses from scratch, compares the canonical bytes and writes them to standard output. With `--emit` it regenerates those bytes without reading the stored certificate. The program stops on any surviving extension. Its arithmetic checks for the moment bound support the general argument in the proof.

The twenty-word example and the starting projection argument come from [the earlier calculation](https://github.com/Foundation-0/math0/blob/d136c9a8c1d8bedb1695bf29c00e7558a5bbedac/studies/six-exact-thresholds/SECOND_PROOFS.md).
