# Analysis receipt

- Upstream is openai/math at a2bbc6fd79ca59f967fa6599169d1e688ca75185.
- Inspected 13 files and 1182 lines. Both locks are disjoint from the 52 exclusions.
- MatchingEntropy.lean lines 58-63 are proved in OAI/MatchingEntropy.lean.
- The exact entropy_main has coefficient 8. The stronger entropy_four has coefficient 4.
- Coefficient 3 is a separate mathematical argument only.
- ForcedNavierStokesComputation.lean lines 206-230 are proved in the same named local module.
- The rotation has a zero repeated field, as permitted by the statement.
- All three uniform families, comparison uniqueness and both viscosity clauses are proved.
- Both original propositions passed direct application after joint import.
- Both axiom reports contain only propext, Classical.choice and Quot.sound.
- Delivery is uncompiled_source with 39 checked modules and no compiled objects.
- Both exact verifiers pass all three modes with and without optional references.
- Each configuration has identical stdout across modes, 0 B stderr and PYCACHE=0.
- SHA256SUMS.txt covers all 50 delivered sources, documents, license and configuration files.
