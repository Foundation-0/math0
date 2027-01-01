# Bridge obstructions between two shtuka definitions

This bundle proves exact obstructions between two definitions of a shtuka. ShtukaCondition prescribes defects of a dilation equation along finitely many moving legs. ShtukaOf prescribes local lattices with Frobenius transport and trace duality.

The bundle gives an exact path criterion for leg feasibility, proves that the scalar conservation laws are strictly weaker than that criterion through balanced impossible counterexamples, builds a finite seven-test arithmetic prototype with noncommuting Frobenius witnesses, and derives a conditional tensor-rank leg bound.

Every finite claim is recomputed by two independent exact engines that share no code.

## Results

- Leg feasibility (N1): prescribed leg types are realizable exactly when their entries admit orderings whose partial sums stay nonnegative and end at zero.

- Conservation gap (N1): total balance zero with all partial weight sums nonnegative does not suffice. Two sequences with identical scalar profiles differ in realizability, so the obstruction lives in the vector poset of partial sums.

- Finite model (N1): a seven-test prototype over F_13 with W = M_2(F_13) satisfies all tests including transport for all powers; uniqueness holds exactly when dim W = min(h, d).

- Complexity (N0/N1): d = 2h and 2h <= R <= 4h^2 - 2h + 1; under a declared gate rule, R <= N floor(m/2) with minimal leg count m = 2 ceil(R/N).

- Open (N2): no equivalence of the two original definitions is established.

Tags: N0 is standard material, N1 is proved here for the stated data, N2 is open. The original axiom texts are not included; the finite tests are declared conventions of this study.

## Reproduce the checks

Run from this directory with a standard-library-only Python 3 on a POSIX system:

```sh
python3 -I -B verify_bundle.py --root . --check
```

A successful run prints the sealed receipt and writes nothing to stderr. The command works identically under -I -O -B and -I -B -W error, and on a read-only copy of the directory. Exit codes: 10 MATH-REJECT, 11 CERT-REJECT, 12 GUARD-REJECT, 13 TIMEOUT, 14 CONTROL-REJECT, 15 CHILD-CRASH, 16 HARNESS-ERROR.

The primary verifier recomputes every claim with forward set dynamics, cofactor determinants and square-set Legendre symbols. The independent oracle recomputes them with backward search, Leibniz permutation determinants, a Sylvester resultant, Euler's criterion, polynomial reduction and nullspace ranks. Both emit byte-identical certificates in all three interpreter modes.

The mutation suite kills fourteen paired semantic faults in both engines with expected reasons, rejects fourteen damaged certificates, and classifies twenty-eight injected exceptions as crashes with crash_as_kill = 0.

| File | Contents |
|---|---|
| [MANUSCRIPT.md](MANUSCRIPT.md) | Proofs, constructions and boundary examples |
| [verify_shtuka_bridge.py](verify_shtuka_bridge.py) | Primary verifier |
| [independent_oracle.py](independent_oracle.py) | Independent oracle |
| [mutate_shtuka_bridge.py](mutate_shtuka_bridge.py) | Paired faults, certificate damage and crash controls |
| [verify_bundle.py](verify_bundle.py) | Inventory, manifest, hygiene and parity checks |
| [CERTIFICATES.json](CERTIFICATES.json) | Deterministic evidence from both engines |
| [BUNDLE_RECEIPT.json](BUNDLE_RECEIPT.json) | Live check counts and output digests |
| [SHA256SUMS.txt](SHA256SUMS.txt) | Byte digests for the other eight files |

Each engine also runs its mathematical checks without the certificate comparison via --math-only, and prints stage markers via --trace-stage.

The bundle verifier checks the file inventory, the sha256 manifest, ASCII hygiene and an AST scan that rejects floats, division, bare asserts and unapproved names in all four Python sources, then runs both engines in three modes and the mutation suite in two modes before comparing the assembled receipt with BUNDLE_RECEIPT.json.
