# Relation-Algebra NOR Rigidity and Exact Block-Schur Coercivity

This study contains a pure `Init` Lean 4.37.1 proof module and three standalone Python standard library engines covering binary relation-algebra rigidity under NOR-preserving bijections and exact integer Sylvester-Schur coercivity criteria for `2 x 2` and `3 x 3` symmetric blocks from magnetohydrodynamics (MHD) and Boussinesq stability matrices.

## Contents

- `RelAlgRigidityAndSchur.lean`: 78 theorems in pure `Init` Lean 4.37.1, with zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.

- Proves that NOR-preserving bijections preserve all Boolean connectives, shows why a single off-diagonal converse inclusion fails to fix the converse relation, and exhibits the twin-span obstruction.

- Proves exact integer congruence factorizations and Sylvester principal-minor coercivity equivalences for `2 x 2` and `3 x 3` symmetric forms (`quad3_mhd_boussinesq_coercive_iff`).

- `verify_relalg_schur.py`: standalone Python verifier checking NOR Boolean closure identities, twin-span obstruction sizes, and exact `2 x 2` and `3 x 3` Schur-Sylvester witnesses with zero bare `assert` statements.

- `mine_relalg_nor_rigidity.py`: standalone enumerator probing relation-algebra NOR rigidity and twin-span obstructions on finite carriers.

- `exact_mhd_boussinesq_schur.py`: standalone exact integer and rational engine verifying congruence invariance of determinant, Smith normal form, and Sylvester inertia, plus Sylvester-Schur resultant and Hermite fourth-power identities.

- `SHA256SUMS.txt`: SHA-256 checksums for the verified files in this directory.

## Verification

Compile and check the Lean module with Lean 4.37.1 (`-DwarningAsError=true`) and `leanchecker --fresh`:

```bash
lean -DwarningAsError=true -R . -o RelAlgRigidityAndSchur.olean RelAlgRigidityAndSchur.lean
LEAN_PATH=. leanchecker --fresh RelAlgRigidityAndSchur
```

Run the Python verifier and engines across all three isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`) and confirm identical stdout with empty stderr:

```bash
python3 -I -B verify_relalg_schur.py
python3 -I -B mine_relalg_nor_rigidity.py
python3 -I -B exact_mhd_boussinesq_schur.py
```
