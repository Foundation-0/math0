# Frankl's union-closed sets conjecture

This study formalizes weighted sufficient conditions for an element to occur in at least half the sets of a union-closed family. It also checks finite examples and small-universe frequency minima by exact enumeration. The conjecture remains open as of December 2026.

## Lean results

`FranklUnionClosed.lean` has 0 imports, 0 sorry statements and 0 axiom declarations. All 60 theorems have a guarded axiom dependency check with empty dependency list (`[]`).

- `weighted_averaging` proves that if every slice satisfies a common weight inequality with positive total natural weight, some index has frequency at least half the family size. The number of outside points is arbitrary.

- `poonen_sufficiency` extends a local weight certificate over [m] to union-closed extensions on [m]+[k] for every k. The theorem uses local masks and arbitrary-length Boolean vectors for the outside points. The mask union uses 16 bits, so the set interpretation on [m] is valid for m at most 16.

- `cert_sound` proves the soundness of a certificate checker using weights, integer flows and a branching tree. `size1_FC` and `size2_FC` certify a singleton or pair. Four further certificates cover the triple families (123,124,134), (123,124,125), (123,134,125) and (134,234,125).

- `layer_uc`, `layer_card`, `layer_freq` and `triple_layer_all_n` prove closure and counts for upper layers. For n at least 3, the family of all subsets of size at least 3 gives the frequency ratio (2^(n-1)-n)/(2^n-1-n-C(n,2)). `triple_layer_values` checks 11/16, 13/21, 19/33 and 40/73 at n=5,6,7,8.

- `tight8_1` through `tight8_7` verify seven families on eight points containing the empty set, with every element occurring in exactly half the members and every nonempty member of size at least two.

## Exact Python checks

`probe_frankl_open.py` uses integers and fractions from the standard library. Every failed check raises an exception. It checks layer sizes and frequencies for n=3 through 9, closure through n=7, and the triple-layer ratio for n=3 through 199.

For families containing the full ground set and excluding the empty set, let f_min(n,k) be the minimum over union-closed families with every member of size at least k of their largest element frequency fraction. Exhaustive enumeration checks the upper layer attains these minima.

| n | k | Minimum | Families |
| ---: | ---: | ---: | ---: |
| 3 | 1 | 4/7 | 45 |
| 3 | 2 | 3/4 | 8 |
| 4 | 1 | 8/15 | 2271 |
| 4 | 2 | 7/11 | 378 |
| 4 | 3 | 4/5 | 16 |
| 5 | 3 | 11/16 | 4945 |
| 5 | 4 | 5/6 | 32 |

With the empty set allowed, it enumerates all families for (n,k)=(3,1),(4,1),(5,3), checks the half-frequency bound and classifies equality by partitions into disjoint blocks. It verifies the seven eight-point witnesses and checks that their block sizes match all partitions of eight into parts of size at least two. It also checks partition families up to eight points.

## Prior work and scope

An FC family forces an element of its support to occur in at least half the sets of any union-closed extension. Poonen gave a weight characterization in [1992](https://doi.org/10.1016/0097-3165(92)90068-6). The file proves the sufficient direction and certifies the six particular FC families above.

Known thresholds FC(k,m), the least number of distinct k-sets on m points that always force this property, are listed for context.

| m | FC(3,m) | FC(4,m) |
| ---: | ---: | ---: |
| 5 | 3 | 5 |
| 6 | 4 | 7 |
| 7 | 4 | 10 |
| 8 | 5 | 12 |

See [Morris](https://arxiv.org/abs/math/0702348), [Maric, Zivkovic and Vuckovic](https://arxiv.org/abs/1207.3604), [Pulaj](https://arxiv.org/abs/1903.02317), [the six-point classification](https://arxiv.org/abs/1902.08765) and [Pulaj and Wood](https://arxiv.org/abs/2301.01331). [Brinkmann and Deklerck](https://arxiv.org/abs/1701.03751) enumerated union-closed families up to isomorphism through seven points.

The Lean certificates establish upper-layer frequencies and the listed FC instances. Universal FC thresholds, optimality of the upper layer beyond the enumerated cases and completeness of the eight-point equality list are outside the verified scope. The study establishes no new universal frequency bound.

Related independent studies in [Math0 #311](https://github.com/Foundation-0/math0/pull/311) give the pair-frequency bounds 27/55 and 23/47, and [Math0 #314](https://github.com/Foundation-0/math0/pull/314) concerns the classification of three 3-sets. They overlap with the certificate method but are not prerequisites for the six FC certificates or the enumerations in this study.

## Reproduction

From the repository root:

```bash
cd studies/frankl-union-closed-zero-axiom
elan run v4.36.0 lean FranklUnionClosed.lean
lean FranklUnionClosed.lean
python3 -I -B probe_frankl_open.py
python3 -I -O -B probe_frankl_open.py
python3 -I -B -W error probe_frankl_open.py
```

Lean 4.36.0 and 4.37.1 both exit 0 with empty output. All three Python modes exit 0 with empty stderr and identical stdout. CI pins Lean 4.36.0 by release SHA-256 and checks Python 3.11, 3.12 and 3.13.

Stdout SHA-256: `020dbe00160c9cc6b766638e85ed70bdce1d67b7da2950618650ce386deb49a6`.
