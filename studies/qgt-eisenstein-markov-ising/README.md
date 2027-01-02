# QGT-Eisenstein-Markov Pure-Init Lean 4.37.1 Study

This study contains 68 standalone arithmetic and finite combinatorial Lean theorems alongside finite Python checks. No paper refutation, physical conclusion, or priority claim is established.

## Contents

- `QgtEisensteinMarkovCore.lean`: 68 public theorems in `Init`-only Lean 4.37.1 (zero Mathlib, zero `Std`, zero `sorry`, zero `native_decide`, zero `ofReduceBool`, zero `set_option` overrides), organized as a core algebraic engine plus three pillars.

- `check_axioms.lean`: `#print axioms` audit covering all 68 theorems (45 zero-axiom, 2 `[propext]`, 14 `[propext, Classical.choice]`, 7 `[propext, Classical.choice, Quot.sound]`, zero custom or compiler axioms).

- `verify_qgt_eisenstein_markov.py`: self-contained Python 3 standard-library oracle using `int` and `fractions.Fraction` across all three pillars (zero floats, zero bare `assert`, zero `float()` calls).

- `SHA256SUMS.txt`: SHA-256 manifest sealing the study files.

## Exact scope

- Universal Eisenstein norm residue obstruction for all integer a,b, and symmetric C3 commuting matrix lemma over Z[sqrt3]. No proof of inertness or physical hBN tensor invariance.
- The Markov chain stationarity and factorization numerical checks and radical-bracket scalar comparisons are arithmetic. No transfer-matrix, quantum-information or source Eq.(85) interpretation is proved. The chain has a zero transition; applicability to the source hypotheses is unknown.
- Tau injectivity is checked in Lean only for (n,l)=(2,1),(3,1),(3,2), without general F2-linearity. Ising Lean statements are closed integer equalities; Python checks u in {2,3}, l in {1,2}, n<=6. Bin-infimum checks one fixed seven-element list at width 3.
- The projected-position toy witness is two scalar relations in Lean, not a source Eq.(26) counterexample. Python constructs its Eq.(17)-labelled quantity from its own tensor; no independent source equation transcription. Gauge-shift Lean checks one fixed frame and five shifts only, without a BZ average or minimum; other tangent-frame identities are finite.
- C6 finite results (13 signatures, 32 Link vs 18 Edge), C8 collision in doubled-vector units, and FCC collision data. Z^d formula is checked in dimensions 1,2,3 plus per-axis identity; signature map injective on integer pairs, not complete orbit invariants. Counts for d=1..4 are counts of pairs, not an orbit classification. The determinant-related, Cauchy-Binet, Pluecker, Lagrange and radial-disk checks are finite instances.

## Attribution

Inherited reference identifiers (not independently consulted or matched to specific hypotheses): Mori-Watanabe-Takagi [arXiv:2612.49181v1](https://arxiv.org/abs/2612.49181v1), Neupert-Chamon-Mudry [arXiv:1303.4643v2](https://arxiv.org/abs/1303.4643v2), and Teloscope [bioRxiv 10.64898/2026.12.30.777590v1](https://doi.org/10.64898/2026.12.30.777590). The constructions and computations here are not attributed to those papers. No refutation, strengthening, physical claim, or demonstrated correspondence is claimed.

## How to Replay

Run the Python oracle across all three isolated interpreter modes. All three exit 0 with empty stderr and byte-identical stdout SHA-256 `c9c018e1ec1ab2ac322c2a21c402e965bf8b007f0e9886964d15da3e92fe15fc`.

The payload SHA-256 is `6aa9c644512a22da15cfce69d920a0e956eeb47b3b314ee34ef8f7e6069a0b04`.

```bash
python3 -I -B verify_qgt_eisenstein_markov.py > out_ib.json
python3 -I -O -B verify_qgt_eisenstein_markov.py > out_iob.json
python3 -I -B -W error verify_qgt_eisenstein_markov.py > out_ibwe.json
sha256sum out_ib.json out_iob.json out_ibwe.json
```

Compile the core with warnings as errors, run the fresh kernel checker, verify all axioms, and check the manifest. Each Lean invocation may be wrapped in a local `host_resource_guard.py --pool lean --exec -- ...` serializer if available.

```bash
TMPD="$(mktemp -d)"
lean -M 2048 -j 1 -DwarningAsError=true -o "$TMPD/QgtEisensteinMarkovCore.olean" QgtEisensteinMarkovCore.lean
LEAN_PATH="$TMPD:$(lean --print-libdir)" leanchecker --fresh QgtEisensteinMarkovCore
LEAN_PATH="$TMPD:$(lean --print-libdir)" lean -M 2048 -j 1 -DwarningAsError=true check_axioms.lean
rm -f "$TMPD/QgtEisensteinMarkovCore.olean" && rmdir "$TMPD"
sha256sum -c SHA256SUMS.txt
```

The uncached transitive audit was author-reported; its tool was not shipped or independently replayed.

The Python output uses `scalar_witness_eps` for the scalar example; historical names elsewhere are legacy labels, not source claims. Additional finite rational evaluations in V3 carry no physical or biological interpretation.
