# Exact tenslot, Lamé 3-torsion and finite graph certificates

66 public pure-Init Lean 4.37.1 theorems and a separate exact integer/fraction Python verifier. The package contains algebraic identities and finite calculations, not an all-m rank theorem.

## Scope

- Lean universal statements include delta/indicial/3-torsion polynomial identities, even-subset count identities, the DP-defined values dyckHeightLE m 1 and m 2, and collision-entry vanishing off the subset condition at the fixed pairA specialization. The level-2 count difference is an arithmetic equality, not a dimension theorem; a general link between the DP and Dyck paths is not formalized. The curve point, j-invariant and moment results are specific instances.
- Python computes modular row ranks for m=3..6 at two primes. For m=7 the putative Catalan/path formula gives 428 at height 5 and 429 at height 6, with jump 63. Lean and Python check the formula's arithmetic, and the Python path counts are cross-checked by exhaustive enumeration. No matrix rank or independence is computed at m=7. m=8..10 are also combinatorial only. Legacy verifier keys/check messages mentioning rank or codimension at m=7 denote these predicted formula values.
- The Lagrange inclusion equality is checked at particular points modulo two primes, m=4..10; columns exhaustive through m=7, sampled (256) for m=8..10. The triangular collision matrix checks are at the single chosen specialization. No general rank or inclusion identity is formalized from them.
- Shared-failure material is finite Python only: two graph examples comparing the direct failure union and pair-scan union for C below/above f+2; 724 small graph cases at C=f+2, with zero mismatches; and 1,884 deterministic graph cases checking the Kruskal partition-prefix identity (6,996 prefixes). No Lean theorem or universal classification of these cases, no complexity result, and no source proposition is identified. Legacy output labels referring to a theorem or tightness describe these finite comparisons, not a proof of the theorem.
- Classical antecedents include Catalan/Dyck path enumeration, Lagrange interpolation, elliptic-curve group-law and torsion arithmetic, indicial equations, and Kruskal's spanning-tree algorithm. The report, source filtration, pair-scan proposition, NP-hardness/profile labels and specific Lamé/elliptic source referenced historically are not identified by the supplied artifacts. We withdraw source-specific claims rather than assign unverified citations; no priority claim.

## Files

- TenslotAllMLame3TorsionCore.lean: definitions and 66 public theorems.
- check_axioms.lean: prints the axioms for each public theorem.
- verify_tenslot_allm_lame3torsion.py: finite checks.
- lean-toolchain: pins Lean.
- SHA256SUMS.txt: payload hashes.

## Run

```sh
lean -DwarningAsError=true -M 2048 -j 1 -o /tmp/TenslotAllMLame3TorsionCore.olean TenslotAllMLame3TorsionCore.lean
LEAN_PATH=/tmp lean -M 2048 -j 1 check_axioms.lean
python3 -I -B verify_tenslot_allm_lame3torsion.py
sha256sum -c SHA256SUMS.txt
rm -f /tmp/TenslotAllMLame3TorsionCore.olean
```

Independent original-head review reproduced compile, fresh checker, 66 axiom outputs, manifest and three Python modes (SHA256 c077fdf9c86d794a0ffad6b73ff075a036248d0648046d79aa195ba533d4c81e). Uncached audit and prose gate not independently replayed; this documentation-only revision does not claim a fresh replay.
