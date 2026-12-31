# Comparator Challenges: Static Audit and Exact Shadow Atlas

This is a static audit of 504 Lean challenge pairs from `openai/math` (commit `a2bbc6fd`, Dec 31 snapshot). It counts every file, checks axiom hygiene, clusters the challenges by mathematical mechanism, and ships six exact finite-shadow verifiers that run standalone with zero external dependencies.

The audit found zero custom `axiom` declarations and zero `admit` tactics across all 504 `.lean` files. Every `.json` sidecar declares exactly the same three permitted axioms: `propext`, `Quot.sound`, `Classical.choice`.

## Files

- `COMPARATOR_CHALLENGES_OPERATOR_ATLAS.md` is the full static audit. It covers exact counts, JSON schema, domain distribution, seven structural mechanism clusters, statement-hygiene subtleties (quantifier order risks, vacuity risks, non-standard definitions), and the top 8 prover targets ranked by expected value.

- `verify_comparator_challenges_shadows.py` runs six exact finite-shadow suites using only Python stdlib `int` and `Fraction` arithmetic. No floats in exact claims. No bare asserts. No third-party packages.

- `SHA256SUMS.txt` carries SHA-256 digests for every file in this directory.

## Run instructions

Run all six shadow suites standalone (no external files needed):

```bash
python3 -I -B verify_comparator_challenges_shadows.py
```

Also run the 504-pair static Lean hygiene parse by supplying the challenges directory:

```bash
python3 -I -B verify_comparator_challenges_shadows.py --challenges-dir /path/to/ComparatorChallenges
```

Verify file integrity:

```bash
sha256sum -c SHA256SUMS.txt
```

## The six shadow suites

| Suite | What it verifies |
|---|---|
| `shadow_balanced_ryser` | Hypergraph cover numbers for Ryser-type counterexamples. Exact brute-force over small partite hypergraphs. |
| `shadow_strong_thin_tree` | Spanning tree cut bounds on small k-edge-connected graphs. Exact `Fraction` ratios. |
| `shadow_amplitude_damping` | CPTP condition (sum of K^dag K = I) for generalized amplitude damping channels. Exact squared magnitudes. |
| `shadow_ball_packing` | Packing inequalities for symplectic ball packing. Exact `Fraction` arithmetic on rational radii. |
| `shadow_asymptotically_minimal_littlewood` | Littlewood polynomial sup-norms at roots of unity. Brute-force over all 2^N signings for small N. |
| `shadow_covering_density` | Covering radius squared values for Z^n lattices. Exact `Fraction` arithmetic. |

## Key numbers

| Metric | Value |
|---|---|
| Challenge pairs (`.lean` + `.json`) | 504 |
| Total `.lean` bytes | 5,362,435 |
| Custom `axiom` declarations | 0 |
| `admit` tactics | 0 |
| Files containing `sorry` | 504 (expected, these are unproven challenges) |
| Unique permitted axiom sets | 1 (uniform across all 504) |
| Total `theorem_names` entries | 686 |
| `enable_nanoda: true` | 27 |
| `enable_nanoda: false` | 467 |
| `enable_nanoda` missing | 10 |
| Largest file | `BlackHoleFormation.lean` (38,736 bytes, 1246 lines) |
| Smallest file | `AsymptoticallyMinimalLittlewood.lean` (625 bytes, 23 lines) |
