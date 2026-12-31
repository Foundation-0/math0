# Bilayer qLDPC Circuit Co-Design: Archived Witnesses and Generic Formal Lemmas

## Summary

This study archives candidate circuit-level distance and memory witnesses for 13 bilayer qLDPC codes, together with a Lean 4.37.1 formalization of generic algebraic and geometric principles using no additional axioms beyond standard Lean foundations. An independent integer-arithmetic checker checks the structure of the records without replaying the search. It does not verify the propagation of listed faults, their detector syndromes or the exhaustive lower bounds.

## Code Family

Thirteen CSS codes from the bilayer (two-block) construction, with parameters `[[n, k, d]]`:

| Code | n | k | d | Max row weight | Schedule depth |
|------|----|----|----|----------------|----------------|
| 126-12-10 | 126 | 12 | 10 | 6 | 7 |
| 132-2-14 | 132 | 2 | 14 | 5 | 6 |
| 140-20-9 | 140 | 20 | 9 | 6 | 7 |
| 144-12-12 | 144 | 12 | 12 | 6 | 7 |
| 144-12-12-r | 144 | 12 | 12 | 6 | 7 |
| 144-18-10 | 144 | 18 | 10 | 6 | 7 |
| 150-30-11 | 150 | 30 | 11 | 8 | 9 |
| 154-6-11 | 154 | 6 | 11 | 5 | 6 |
| 160-32-10 | 160 | 32 | 10 | 7 | 8 |
| 168-4-14 | 168 | 4 | 14 | 5 | 6 |
| 180-4-14 | 180 | 4 | 14 | 5 | 5 |
| 180-12-12 | 180 | 12 | 12 | 6 | 7 |
| 180-12-12-b | 180 | 12 | 12 | 6 | 7 |

The flagship archived search claim is circuit distance 14 for `[[180, 4, 14]]` with a weight-5 depth-5 circuit. The shipped checker does not establish this equality. For the X sector, the archived projected minimum is 12, not 14, and the matching exhaustive lower-bound search is not independently replayed.

## Archived Circuit-Level Distance Witnesses

For each code and each CSS sector (X and Z), the saved witnesses in `results/distances/` record:

- **logical**: an explicit weight-`d` data support with zero opposite syndrome and nontrivial stabilizer coset
- **projected_min**: the archived candidate minimum number of projected detector columns in a silent logical dependency
- **interval**: the interval `[w, w]` claimed by the archived search, not a verified equality
- **faults**: a list of `w` candidate physical faults; its structure is checked but its propagation to a silent logical error is not replayed

The archived search reports circuit-level distance 12 in the X sector of `[[132, 2, 14]]` under its depth-6 schedule. In general, each valid silent logical fault list would establish an upper bound equal to its weight, but the shipped verifier establishes only the structural prerequisites; neither propagation nor minimality is independently verified. Likewise a weight-`d` data logical support does not establish code-distance minimality.

## Memory (Repeated-Round) Witnesses

The saved records in `results/memory/` contain candidate repeated-round distance witnesses and reported search bounds. For each sector:

- **distance**: the archived claimed memory distance over arbitrary numbers of rounds
- **rounds**: one or two candidate fault rounds with the reported cost

The generic Lean lemmas concern projected lower bounds and padding under their stated assumptions. The shipped checker checks round structure and cost accounting but does not replay concrete fault propagation or exclude shorter histories for these codes.

## Planar Routing Certificates

The saved rotation systems in `results/planar/` certify optimal planar embeddings. Each layer is verified for:

- Reverse darts and no duplicates
- Exact edge coverage with disjoint layers
- Euler characteristic `V - E + F = 2c` per connected component
- Genus zero (orientable rotation criterion)

Two-layer certificates are optimal: the complete bipartite Tanner graphs violate the planar edge bound `E <= 2V - 4`, so no single-layer embedding exists.

## Lean 4.37.1 Formalization

`BilayerCircuitCoDesign.lean` (40.8 KB, 67 theorems, 83 definitions) imports only `Init` and contains zero `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`. It compiles cleanly under `lake build` and passes `leanchecker --fresh`.

The formalization proves:

- **Binary CSS orthogonality**: `twoBlockCSS` equates `H_X H_Z^T = 0` for `H_X = [A|B]`, `H_Z = [B^T|A^T]` with `AB = BA`

- **Commuting actions**: `commutingActionsCSS` and `leftRightCSS` for group-action constructions

- **Twisted shifts**: `Twist.twistedCSS` for metacyclic monomial actions with `x^l = y^t`, `y^m = 1`

- **Prismatic routing**: `Prism.euler` proves `V + F = E + 2c` for prism graphs; `Routing.planarBudget` excludes single-layer embeddings

- **Detector algebra**: `Memory.detectorInverse`, `Memory.silence` prove invertibility of binary temporal differencing

- **Repeated-round bounds**: `Memory.repeatedLower`, `Memory.repeatedExact` prove the all-round projected lower bound and padding

Archived axiom audit: theorems depend at most on standard Lean foundations (`propext`, `Quot.sound`, `Classical.choice`). No additional axioms. These generic lemmas do not establish distance equalities for any of the 13 concrete codes.

## Verification

### Fast Verifier

`fast_verify.py` runs in under 1 second and checks:

| # | Check | What it verifies |
|---|-------|-----------------|
| 1 | Lean receipt | Source SHA256, version, import scope, forbidden constructs |
| 2 | Search leaves | 26 files (13 codes x 2 sectors), well-formed JSON |
| 3 | Bare asserts | 0 across all staged Python files |
| 4 | Code structure | CSS orthogonality, rank/k, support validity, degree profiles |
| 5 | Schedule validity | Depth, collision-freedom, incidence, cross-transfer, tableau |
| 6 | DEM consistency | Tick count, event counts, SHA256 digest format |
| 7 | Distance witnesses | Recorded interval matching list length, logical weight and coset, fault uniqueness; no fault propagation or lower-bound replay |
| 8 | Memory witnesses | Internal distance-bound consistency, round structure, cost accounting; no concrete propagation or minimality replay |
| 9 | Planar certificates | Euler characteristic, genus, edge coverage, layer totals |
| 10 | Profile digests | SHA256 of codes/schedules/planar inputs |
| 11 | Metacyclic group | 45-element action closure and commutation for 180-12-12-b |
| 12 | Published schedule | Control gate positions for 144-12-12 |

### Three-Mode R4 Parity

The verifier was run under three isolated Python configurations:

- `python3 -I -B`
- `python3 -I -O -B`
- `python3 -I -B -W error`

All three produce byte-identical stdout (SHA256: `30ddfb48a03c02a3269045bdf4dca818fb75731f16617ef132648987ac48a708`). See `R4.txt`.

### Pre-computed Search Leaves

The `leaves/` directory contains 26 files of symmetry-reduced search leaves from the exhaustive lower-bound enumeration. These were computed once and verified byte-identical across three independent mode runs during the original search. They are archived search artifacts. The shipped checker counts and parses the files and checks hashes, but does not establish a correspondence with a code or recompute the enumeration result. The matching lower bounds remain unverified search claims.

## File Manifest

| Path | Description |
|------|-------------|
| `BilayerCircuitCoDesign.lean` | Lean 4.37.1 formalization (67 theorems) |
| `lakefile.lean`, `lean-toolchain` | Lean build configuration |
| `fast_verify.py` | Independent fast verifier (< 1 second) |
| `R4.txt` | Three-mode byte-identical verification receipt |
| `SHA256SUMS` | Cryptographic digests of all staged files |
| `results/codes/` | 13 code definitions (CSS matrices) |
| `results/schedules/` | 13 gate schedules |
| `results/dem/` | 13 detector error model summaries |
| `results/distances/` | 13 candidate distance witness records (X and Z sectors) |
| `results/memory/` | 13 candidate memory witness records |
| `results/planar/` | 13 planar rotation systems (+ 2 SVG drawings) |
| `results/profiles.json` | Degree profiles and input digests |
| `results/lean.txt` | Lean build and axiom receipt |
| `results/sweep/180-12-12-b.permutations.json` | 45-element metacyclic group |
| `leaves/` | 26 pre-computed search leaf files |
