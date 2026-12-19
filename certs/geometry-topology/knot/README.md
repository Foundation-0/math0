# knot-certs

Integer certificates for oriented knots and links, with a standard-library
Python producer and an independent C11 verifier. The release contains
[60 complete records](data/certificates.txt) and [66 additional unknot
paths](tests/hard11.txt). Each polynomial is stored as nonzero integer
coefficients indexed by signed exponents. All topology and algebra use
integer operations.

[Results](RESULTS.md) · [Mathematical derivation](WHY_ANALYSIS.md) ·
[Small diagrams](SMALL.md) · [Hard unknots](HARD.md) ·
[Seifert forms](SEIFERT.md) · [Collision proofs](COLLISION.md) ·
[Format and checks](VERIFICATION.md)

## Run locally

Use Python 3.10 or later, a C11 compiler with signed 128-bit integers and
checked arithmetic builtins, and a shell with Make and SHA-256 utilities.
The full test target also uses the address and undefined-behavior
sanitizers. No package installation, downloads or accelerator are needed.

```sh
make
build/knot_cert data/certificates.txt
build/knot_cert --eleven tests/hard11.txt
python3 -I -B run.py verify
python3 -I -B run.py show 8_17
python3 -I -B run.py braid 3 1 -2 1 -2 | build/knot_cert --one -
python3 -I -B run.py pd '[[1,4,2,5],[3,6,4,1],[5,2,6,3]]' | build/knot_cert --one -
make check
make census
```

The first custom example closes a three-strand braid to the figure-eight.
The second reads the positive trefoil. Each custom command writes one
certificate to standard output. Use `show` for indented JSON, `emit` for
the complete certificate stream and `table` for the Markdown results.
The C binary can also be built directly.

```sh
cc -std=c11 -O3 -Wall -Wextra -Werror csrc/knot_cert.c -o knot_cert
./knot_cert data/certificates.txt
```

## What the checks establish

* The first 36 records are the unknot and all 35 numbered prime knot
  representatives through eight crossings, up to mirror and orientation.
  A finite search covers 4,236 crossing assignments on 44 indecomposable
  projections. Bridge moves and flypes establish coverage. A separate
  polynomial search certifies minimality. The usual table names and
  primality designations identify the inputs. The programs do not prove a
  general prime decomposition theorem.
* All 32 nontrivial alternating representatives have Jones span equal
  to their crossing number. The three nonalternating inputs have spans
  5, 6 and 6. For $8_{19}=T(3,4)$, $V=t^3+t^5-t^8$. The finite search
  rules out a diagram with fewer than eight crossings.
* Jones asymmetry proves chirality for 28 of the 35 knots, including
  $3_1$ and $5_1$. **$8_{17}$ is amphichiral as an unoriented knot.**
  The reversed, shifted Gauss word of the mirror matches the original,
  as it also does for $4_1$ and $6_3$. Its polynomial is
  $7-6(t+t^{-1})+5(t^2+t^{-2})-3(t^3+t^{-3})+t^4+t^{-4}$.
  Polynomial symmetry alone would be insufficient to prove amphichirality.
* The Hopf link has linking number one. The Whitehead link has linking
  number zero. Every pair of Borromean components forms an unlink,
  established by strand deletion. The Jones span of the rings is six
  while that of the three-component unlink is two.
* Sixteen locked nine- and ten-crossing unknots have explicit paths
  to a circle. Another 66 at eleven crossings have supplementary paths.
  Both programs verify all 82 paths. The census identifies diagram
  classes independently of historical labels. No local reference
  drawing established an individual Goeritz, Culprit or Ochiai attribution.
* The normalized Alexander special value, the Jones special value
  and the Smith torsion product give the same absolute determinant for
  every knot. Twelve of the 35 nontrivial small representatives admit
  a nonconstant tricoloring.

### What survives a polynomial collision?

| Pair | Agrees | Separating witness |
|---|---|---|
| $8_9$ and $4_1\#4_1$ | Jones | Alexander spans 6 and 4 |
| $5_1$ and $10_{132}$ | Jones, Alexander | Signatures $-4$ and $0$ |
| $8_8$ and $10_{129}$ | Jones, Alexander, signature, genus | Fixed six-cycle counts 7 and 13 |
| Conway 11n34 and Kinoshita–Terasaka 11n42 | Jones, Alexander, signature | Fixed six-cycle counts 7 and 1 |

For the last pair the checker also constructs a disk with four boundary
ports and verifies its half-turn. Both Alexander polynomials are one.
The counts use the Wirtinger group and a specified meridian image in
$S_6$. See [the proof](COLLISION.md) for how the 14,400 assignments
per diagram exhaust the search.

## Limits

The primary check is a bounded verification of individual witnesses.
The small-diagram and locked-diagram enumerations are Python searches.
They do not supply an algorithm for recognizing every knot from its
polynomials. This release makes no literature priority claim. See
[the reasoning and scope](WHY_ANALYSIS.md) and the [MIT license](LICENSE).
