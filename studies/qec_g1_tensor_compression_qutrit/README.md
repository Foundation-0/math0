# Direct G1 verification for qubits and qutrits

This bundle proves a necessary positive semidefinite condition for quantum codes over two and three levels. It computes the G1 blocks directly from tensor products and checks three earlier binary dual certificates in exact arithmetic. The qutrit result gives a relaxation with no new exclusion.

[The manuscript](MANUSCRIPT.md) derives the moment identities, the orbit symmetries and the block coefficients. A single qutrit in state $|0\rangle$ has an odd-overlap entry of $1$. The mean over its orbit is $1/28$, so the binary odd-overlap zero constraint cannot be used for qutrits.

## Verify

Run from this directory with Python 3.9 or newer on a POSIX system. The verifier uses only the standard library.

```sh
export PYTHONDONTWRITEBYTECODE=1
python3 -I -B verify_bundle.py --check
sha256sum -c SHA256SUMS.txt
```

The bundle check reads the sealed files and requires identical verifier output under ordinary execution, optimisation and warnings as errors. The mutation and refusal tests use the system temporary directory, which must be outside the bundle. The `--root` option accepts an absolute or relative path made up of real directories.

```sh
python3 -I -B verify_qec_g1.py --check
python3 -I -B independent_oracle.py --check
python3 -I -B mutate_qec_g1.py --check
```

| File | Role |
| --- | --- |
| `verify_qec_g1.py` | Sparse polynomial expansion, explicit orbit matrices and rational Schur elimination |
| `independent_oracle.py` | Exact Weyl matrices, multinomial counts and integer elimination |
| `mutate_qec_g1.py` | Paired source mutations, crash controls and certificate refusal tests |
| `BINARY_DUALS.json` | Three exact binary duals and linear programming witnesses from the study cited in manuscript Section 5 |
| `CERTIFICATE.json` | Sample blocks, local and two-site phase evidence and hashes of the full coefficient lists |
| `verify_bundle.py`, `RECEIPT.json`, `SHA256SUMS.txt` | Verification entry point, recorded run with sealing platform and Python version, and file inventory |

On an unsealed copy, `verify_bundle.py --write` creates the seal and can generate a missing `CERTIFICATE.json`. An existing seal is verified before any write. The bundle uses a flat inventory, so place ancillary files outside its directory.

The manuscript cites the earlier proofs of all three binary bounds. The new result is a direct proof of the G1 block inequalities and their extension to qutrits. The linear programming witnesses establish feasibility for the stated linear rows. The semidefinite duals establish the corresponding G1 contradictions.
