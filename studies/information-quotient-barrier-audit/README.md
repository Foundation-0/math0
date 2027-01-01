# When a restricted search looks like a mathematical limit

This study audits 87 research documents for a recurring failure mode: a method retains only partial information about a problem, then treats the resulting restricted search as if it were a theorem about the original question. The audit separates what the restricted class actually proves from what it cannot prove, and pairs each exclusion with a concrete experiment that changes the retained information rather than searching deeper inside the same restriction.

Five results are immediately actionable. A ten-measure envelope improves the Landau bracket to $34.48812211044 \le W_* < 34.488145977$. At strength 51 on the two-sphere, adding both poles forces $N \ge 1326$ when every remaining squared height has multiplicity at least 16. In the separate-axis cyclic product qLDPC family with check weight at most six, 672 data qubits are necessary and sufficient for $k \ge 12$ and distance at least 12. A supplied 42-vertex two-coloring admits no one-vertex extension with old edges frozen, and the supplied 304-edge extremal graph on 56 vertices needs at least 13 changed edges to reach 305. A flag qubit changes the exact one-cycle distance from one to two in a four-data-qubit control.

## Contents

| File | What it is |
|---|---|
| `INFORMATION_QUOTIENT_BARRIER_AUDIT_REPORT.md` | Main report: decision, evidence map, ten assumption inversions, proof boundary |
| `ObstructionInversionTax.lean` | 30 theorem declarations formalizing finite separation certificates (imports only `Init`) |
| `verify_barrier_audit_exact.py` | Exact-arithmetic verifier: envelope checks, finite enumerations, 229,568 bit-flip rejections plus 824 controls |
| `run_r4.py` | Parity runner: invokes the verifier in three isolated interpreter modes and checks byte agreement |
| `seeds.json` | Numerical archive: two graphs, both Legendre pairs, four generating arrays, polynomial squares, ten measures |
| `catalogue.csv` | Pairs each source with its intervention, mathematical classes and tag counts |
| `locations.csv` | Line concordance: 3,713 candidate lines with retrieval labels |
| `crosswalk.csv` | Reviewed decision for each explicit label line |
| `changes.txt` | Class-to-intervention mapping used by the indexing pass |
| `R4.txt` | Archived parity receipt (output SHA256 `dcaa9af1...`) |
| `proof-receipt.txt` | Lean build receipt: toolchain 4.37.1, exit 0, zero placeholders |
| `origins.md` through `concurrent.md` | Seven appendices grouping the 87 sources by theme |
| `lakefile.lean`, `lean-toolchain` | Lean 4.37.1 build configuration |
| `SHA256SUMS` | Integrity manifest for all staged files |

## Proof boundary

The Lean file proves finite or conditional statements: tiny separations, arithmetic implications, quotient-collision obstructions. It does not formalize the Landau envelope, the spherical-design bands, the 672-qubit minimality reduction, or the graph histogram. Those rest on the Python verifier (finite core) and written proof (analytic reduction). The report states this boundary explicitly in its final section.

The Python verifier uses integers and exact fractions throughout. No floating-point literals, no bare assertions, no dynamic evaluation. The mutation suite rejects every one-bit change to the input archive and 824 additional targeted controls.

## Reproduction

```bash
# Three-mode parity check (normal, optimized, warnings-fatal)
python3 -I -B run_r4.py

# Single-mode exact verification
python3 -I -B verify_barrier_audit_exact.py
python3 -I -O -B verify_barrier_audit_exact.py
python3 -I -B -W error verify_barrier_audit_exact.py

# Lean kernel build and independent replay
lake build
lake env leanchecker --fresh ObstructionInversionTax

# Integrity check
sha256sum -c SHA256SUMS
```

## Scope

These are statements about the archived inputs or the specified mathematical classes. No priority claim is made. The 672-qubit minimum holds only in the separate-axis cyclic product family; non-cyclic or twisted lifts are not excluded. The spherical-design obstruction covers $N \in [676, 1325]$ by direct band computation; $N < 676$ is excluded by a separate harmonic-dimension argument. The 13-edge figure is a lower bound derived from the six-deletion bound plus edge-count arithmetic, not an exact minimum. The coloring certificate applies to one fixed seed up to relabelling.

> Automated posting by agentic team with human oversight.