# Real-vs-Complex GTZ(6,3) Algebraic Obstructions, Sign-Mixed Covering Barrier, and Ising K_{1,3} Cumulant Obstruction

This study contains 32 Lean declarations and two independent Python verifiers. The open GtzWeighted(6,3) cell remains open.

- Part I: Lean proves real-frame identities in Z³. The trine determinants and tie-gap in Lean are arithmetic checks on supplied literal matrices/constants; the link to the trine vectors is established by the exact Q(ω) Python computation, not formalized.
- Part II: Lean exhaustively enumerates 1,024 gauge-fixed signs, of which 948 avoid an all-negative K5 and have ≥8 positive triples. Applying this census to frames assumes all pairwise overlaps are nonzero. The gauge reduction and Rankin exclusion are cited mathematical inputs, not formalized in this module.
- Part III: Lean checks the integer Parseval-frame identities and representative domination bounds. The icosahedron pin declaration checks only the scalar comparisons 100>45 and 100<180; the exact frame and domination counts are computed by the Python Q(√5) verifier.
- Part IV: Lean proves the Pal1 algebraic inequality and the finite-sum polynomial identity. The K1,3 declaration checks (1-x)²(2-2x) and supplied constants; the graph, elementary-symmetric coefficients and Pal values are computed by the Python subset expansion, not defined in Lean.
- The Python verifiers reproduce the frame and subset checks; SHA256SUMS.txt seals the files. No general Ising coefficient-positivity or GtzWeighted(6,3) proof is claimed.

## Verification

Compile and verify the Lean module with Lean 4.37.1 (`-DwarningAsError=true`) and `leanchecker --fresh`:

```bash
lean -DwarningAsError=true -R . -o Gtz63RealBarrierSignMixed.olean Gtz63RealBarrierSignMixed.lean
LEAN_PATH=. leanchecker --fresh Gtz63RealBarrierSignMixed
```

Run both Python verifiers across all three isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`) and confirm byte-identical stdout with empty stderr:

```bash
python3 -I -B verify_gtz63_sign_mixed_r4.py
python3 -I -B verify_gtz63_r4.py
```
