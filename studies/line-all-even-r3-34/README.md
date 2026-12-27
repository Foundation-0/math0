# A 34-point line-all-even set in three dimensions

**The smallest size is at most 34.** The set spans real three-space, and every direction has an even number of occupied parallel lines. The exact minimum in [Problem 5.1](https://arxiv.org/abs/2612.11566) remains open.

Start with the [coordinates and proof](PROOF_AND_THEOREM.md). The new set consists of two identical eight-point layers and one middle layer of 18 points. A separate argument extends the construction to higher dimensions by sharing the middle layer.

Both outer layers use the same footprint. In each panel the columns run from x = −1 through 7, and a filled circle marks one point.

```text
       z = −1         z = 0          z = 1
y=4    ·●·····●·      ●●●···●●●      ·●·····●·
y=3    ·········      ●·●···●·●      ·········
y=2    ···●·●···      ·········      ···●·●···
y=1    ·········      ●·······●      ·········
y=0    ·●·●·●·●·      ●●·●·●·●●      ·●·●·●·●·
```

## Reproduce the finite checks

From this directory use Python 3.10 or newer with only the standard library.

```sh
CUDA_VISIBLE_DEVICES="" python3 -I -B run_all.py
```

The offline run checks the manifest, the upstream excerpt, the Lean coordinates, the exact grid search, two independent verifiers, the direction certificate and the structural calculations. It leaves no bytecode cache. A successful run ends with `All finite checks passed`. A fresh Lean kernel replay is a separate, longer operation.

| File | Purpose |
|---|---|
| [FINDINGS.md](FINDINGS.md) | Results and limitations |
| [triage_log.md](triage_log.md) | Prior work and search scope |
| [seeds.json](seeds.json) | Integer pairs for each outer layer A and middle layer B, with the new and previously published seeds distinguished |
| [directions.tsv](directions.tsv) | One row for each of the 145 unoriented secant directions |
| [layers.py](layers.py) | Exhaustive binary elimination and planar search for the specified grid |
| [check_minors.py](check_minors.py) | Integer determinants, affine rank and line labels |
| [verify_conjecture_result.py](verify_conjecture_result.py) | Rational slopes, graph components, a second grid enumeration and a negative control |
| [direction_table.py](direction_table.py) | Independent insertion counts for the direction table |
| [check_structure.py](check_structure.py) | Parity identities and exact arithmetic for the written bounds |
| [DIMENSION_LOWER_BOUND.md](DIMENSION_LOWER_BOUND.md) | General lower bound from a parallel-pair argument |
| [LineEven34.lean](LineEven34.lean) | Checked proof of the unrestricted upper bound in three dimensions |
| [LEAN4_BLUEPRINT.md](LEAN4_BLUEPRINT.md) | Upstream text, proof map, integration and build instructions |
| [LEAN_AUDIT.txt](LEAN_AUDIT.txt) | Compiler output, axiom lists and fresh replay result |

## Discovery search

The short verification already rediscovers both minimizers in the specified box. To reproduce the wider exploration that found the 34-point set, use a recent GCC on a Linux host with the GNU C++ standard library.

```sh
g++ -O3 -march=native -std=c++20 exploration/explore.cpp -o explore
CUDA_VISIBLE_DEVICES="" python3 -I -B exploration/cap_search.py 8 3 5 | ./explore
```

The arguments specify cap size, margin and maximum sum of cap grid spans before doubling. Each job supplies a total size cutoff, the two outer point arrays and the permitted middle sites. The C++ probe limits bitset size and component dimension, and uses representative shapes to save time. Its output supplies candidates. All exhaustive claims rely on the two Python searches in the proof.

The other files in `exploration` retain optional probes for different outer layers, symmetry and SAT. The SAT experiment requires `python-sat` with CaDiCaL support. No SAT result or third-party library is needed to substantiate any theorem.

The archived upstream statement and its Apache license are in `upstream`. The [38-point seed](https://doi.org/10.5281/zenodo.25633670) is credited to its original source. The [36-point bound](https://github.com/octopus-sios/math-killer/tree/main/results/line-all-even-nonplanar-min) is the strongest earlier public upper bound located.
