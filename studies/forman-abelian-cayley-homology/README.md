# Augmented Forman curvature and first cohomology of abelian Cayley graphs

Which cycles survive when we fill every triangle in a graph? For connected Cayley graphs of finite abelian groups, this Lean study classifies the graphs with nonzero first integral cohomology when every edge has augmented Forman curvature at least -1.

For an edge in a regular graph of degree `d`, let `t` count the triangles containing that edge. Its curvature is `4 - 2*d + 3*t`. An integral cocycle assigns integers to oriented edges so that `c(x,z) = c(x,y) + c(y,z)` on each triangle. It is exact if some integer function on vertices gives `c(x,y) = p(y) - p(x)` on every edge.

## Classification

Given a cocycle that is not exact, `FCH.classification` gives one of the following descriptions. The last two columns come from the converse proofs in `Sharpness`.

| Graph | Adjacency | Minimum curvature | First integral cohomology rank |
| --- | --- | ---: | ---: |
| Cycle blow-up, length at least 4 | Replace each vertex by a clique of the same positive size and join all pairs in consecutive cliques. | 0 | 1 |
| Square of a cycle, length at least 7 | Join distinct vertices at cycle distance one or two. | -1 | 1 |
| 3 by 3 rook graph | Join distinct squares in the same row or column. | -1 | 4 |

A four-cycle also admits a 2 by 2 grid description. The proof keeps this case because the quotient group need not be cyclic.

The forward theorem takes an auxiliary field of characteristic zero satisfying `FCH.HasRoots`. For every integer `n > 1`, each field element must have an nth root distinct from 1. The file proves that this hypothesis gives enough characters to distinguish group elements. It leaves the choice of field to the caller.

`FCH.Fourier.reduce` uses these characters to turn the cocycle into a local addition law or a twisted version of that law. The first case gives a cycle description. The second gives a grid of cosets. For the converse, `Sharpness.BettiOne` describes all integral cocycles modulo exact ones by independent integer coordinates.

The cube shows what changes at curvature -2. It has rank 5 by `Sharpness.cube_sharpness`. The Python check also constructs a nonabelian example on the alternating group A4. Its cuboctahedron has curvature -1 and first Betti number 5.

## Reproduce the checks

Run these commands in this directory with Lean 4.37.1 and Python 3.10 or later. The Lean file uses only the implicit `Init` import. A separate build directory keeps the checker from scanning unrelated modules.

```sh
set -eu
sha256sum -c SHA256SUMS.txt
export ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1
build=$(mktemp -d)
module=FormanAbelianCayleyHomology
lean -DwarningAsError=true -o "$build/$module.olean" "$module.lean"
LEAN_PATH="$build" leanchecker --fresh "$module"
python3 -I -B verify_forman_homology.py > "$build/plain"
python3 -I -O -B verify_forman_homology.py > "$build/optimised"
python3 -I -B -W error verify_forman_homology.py > "$build/warnings"
cmp "$build/plain" "$build/optimised"
cmp "$build/plain" "$build/warnings"
cat "$build/plain"
```

## Finite checks

The verifier counts each inverse-closed set of nonidentity elements once per group, before identifying isomorphic graphs. It tests connectivity and computes the first Betti number over the rationals and the field of two elements by eliminating triangle boundaries. It uses integer arithmetic throughout.

| Groups | Sets tested | Connected | Minimum at least -1 | Rank 0 | Blow-ups | Squares | Rook graphs |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 30 abelian groups of orders 2 to 20 | 41,750 | 39,522 | 3,354 | 3,008 | 282 | 58 | 6 |
| 8 dihedral groups of even orders 6 to 20 | 46,792 | 46,213 | 3,619 | 3,258 | 257 | 104 | 0 |

The last four columns partition the cases meeting the curvature bound. Both coefficient fields give the same rank in those cases. Below the bound the ranks differ in 51 abelian and 545 dihedral cases. The dihedral counts cover only the groups tested.
