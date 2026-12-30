# Verification report for [[192,12,14]]

## Certificate and proof strategy

The data in `CssData` represent a row as a natural number whose low 192 bits
give the support. A separate comparison against the Python reconstruction
matched all 96 rows of each matrix in order. The two weight-14 masks also
matched the supports in `sg96_17_k12.qdist.json`.

`CssOrthWeight` proves orthogonality and regularity. `CssEchX` and `CssEchZ`
prove pivot validity, independence and membership of the echelon rows in
the respective check spaces. `CssBackX` and `CssBackZ` prove the reverse
inclusions. `CssDistance` uses a dual vector for each weight-14 logical to
exclude it from the stabilizer row space.

The key reduction in `CssLogical` is the identity pairing matrix. Each of
`(logX12, dualZ12)` and `(logZ12, dualX12)` needs 144 pairings. The
`biorthogonal` test checks a diagonal entry and its two off-diagonal
strips, then recurses on the remaining square. In `CssBiorthogonal`,
bilinearity gives the following identity for either pair of lists.

```text
dot 192 (xorMask logs m) (xorMask duals n) = dot 12 m n
```

For `0 < m < 4096`, taking `n = lowBit m` makes the right side one.
The proof inducts on the width. An odd mask selects bit zero, and an even
mask reduces to the same claim after a shift. `witX_spec` and `witZ_spec`
retain their original `List.range 4096` statements. The proofs use the range
bound symbolically, with no enumeration of the combinations.

Fresh checking replays imported declarations too. The package uses
`prelude` with explicit `Init` imports in `LibPart`. In `CssParity`, the lemma
`CssCerts.dot192_eq` shows how six XORs with shifted copies reduce the
parity of a 192-bit intersection to the parity of the low three result bits.
The definition of `dot` is unchanged. `CssCerts` collects the domain imports.

## Build and kernel replay

Lean 4.37.1 used `autoImplicit = false` and `warningAsError = true`. The
package has no external Lean dependencies. The run started with an empty
Lake cache and built one target at a time in dependency order.

The table
times `lake build <Mod>` and `lake env "$HOME/.local/bin/leanchecker" --fresh <Mod>`.
Each command ran under the shared `lean.lock` with `LEAN_NUM_THREADS=1`.
Wall time includes Lake startup and excludes lock wait. Peak RSS comes
from Linux `getrusage(RUSAGE_CHILDREN).ru_maxrss`, measured in a separate
parent process per invocation.

| Module | Build (s) | Fresh (s) | Fresh peak RSS (KiB) | Fresh rc |
| --- | ---: | ---: | ---: | ---: |
| `LibPart` | 0.25 | 5.66 | 222,460 | 0 |
| `CssData` | 0.35 | 5.52 | 223,288 | 0 |
| `CssParity` | 0.15 | 5.58 | 222,584 | 0 |
| `CssOrthWeight` | 7.86 | 15.89 | 719,072 | 0 |
| `CssEchX` | 0.54 | 5.96 | 322,400 | 0 |
| `CssEchZ` | 0.54 | 5.99 | 301,076 | 0 |
| `CssBackX` | 0.45 | 5.69 | 301,248 | 0 |
| `CssBackZ` | 0.45 | 5.69 | 301,172 | 0 |
| `CssBiorthogonal` | 0.25 | 5.40 | 223,204 | 0 |
| `CssLogical` | 1.25 | 6.72 | 309,584 | 0 |
| `CssDistance` | 0.25 | 5.45 | 225,680 | 0 |
| `CssCerts` | 0.15 | 19.88 | 717,196 | 0 |
| `Main` | 0.15 | 19.24 | 717,164 | 0 |

All 13 builds and 13 fresh replays returned zero. A separate clean
`lake build` took 15.46 s and reproduced all 13 compiled `.olean` files byte
for byte. Peak replay memory was 719,072 KiB (702.2 MiB) for
`CssOrthWeight`. See [the reproduction commands](README.md#reproduce-the-checks).

## Theorem and axiom audit

All 43 original `CssCerts` signatures matched the source before the split and
type-checked against the new declarations after importing `Main`. The 21
`LibPart` theorems were unchanged. `Main.lean` prints axiom dependencies for
all 50 public certificate theorems, including seven new lemmas. A separate
`#print axioms` audit covered all 71 public theorems.

| Dependencies | Theorems |
| --- | ---: |
| None | 6 |
| `propext` | 4 |
| `propext`, `Classical.choice` | 12 |
| `propext`, `Classical.choice`, `Quot.sound` | 49 |

## Independent exact verification

The Python verifier found ranks 90 and 90. Its distance search branches on
the first unsatisfied check. For a minimum-weight logical, the support
cannot split into disjoint nonempty kernel vectors, since one part would
be a smaller logical.

Starting at its least qubit, each unsatisfied check
must contain another qubit of that logical. The search branches over all
such candidates. It prunes when the remaining weight budget cannot cover
the unsatisfied checks, even at maximum column weight.

For the weight-13 cutoff the X search visited 57,063,286 nodes and the Z
search visited 49,062,489. Neither found a logical. The weight-14 witnesses
give `dX = dZ = 14`.

The three Python 3.14.8 runs used `-I -B`, `-I -O -B` and `-I -B -W error`.
Each returned zero with empty stderr, `ALL CHECKS PASSED` and
`floats_used` set to `false`. All three outputs were byte-identical
(5,026 bytes), with SHA-256
`bf2f8ee0cbb8506964dd59f001c600d9f5015116c2dcac9c1b0654b2f5273e9b`.
The verifier reads the code data independently of Lean. The study manifest
covers source integrity separately.
