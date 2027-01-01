# Binary and ternary Witt carry thresholds

This study determines bounds on how many rank-one tensors can sum to zero over a prime field while their factor lifts cannot be made to cancel modulo the square of the prime. The obstruction is called the Witt carry class.

| Setting | Result |
|---|---|
| Binary, unrestricted | $16\le L_2^*\le28$ |
| Binary, two factor spans of dimension at most four | Zero carry at every length and in every third dimension |
| Binary five-cube, simultaneous order-five action | Exact minimum 36 for invariant lists and for the family of invariant detectors |
| Ternary, unrestricted | $12\le L_3^*\le32$ |
| Ternary, plane-diagonal detectors | Exact minimum 32 |

Binary lengths 16 through 27 and ternary lengths 12 through 31 remain open in unrestricted dimensions. [Manuscript](MANUSCRIPT.md)

## Replay

Run the following commands from the bundle directory on Linux. The scripts use the standard library and exact integer arithmetic. Static checks reject floats, exponentiation, assertions, and any import of the fractions module.

```sh
python3 -I -B verify_bundle.py --root . --check
python3 -I -O -B verify_bundle.py --root . --check
python3 -I -B -W error verify_bundle.py --root . --check
```

A full check verifies all eight hashes, replays the exhaustive search, runs the independent oracle in both interpreter modes, and exercises the mutation and timeout controls. The check can read a sealed directory without write access. The primary search uses multiple cores.

```sh
python3 -I -B verify_bundle.py --root . --seal
```

Sealing regenerates the certificates from six source files and compares full standard and optimised replays before installing the seal. The receipt records observed wall times in integer nanoseconds. The manifest covers the other eight files. [Seal receipt](BUNDLE_RECEIPT.json)

## Verification scope


- [Primary verifier](verify_witt_carry.py) runs the complete binary and ternary covers, the four-cube search, the invariant-form search and all witness checks.

- [Independent oracle](independent_oracle.py) checks the witnesses, constructs simultaneous lifts on eight sample pair spaces, enumerates small orbits without the primary pruning, and replays the seven-point ternary plane test.

- [Mutation suite](mutate_witt_carry.py) pairs each mathematical edit with its unmodified probe under standard and optimised execution. Alongside the witness probes it recounts the production covers: plane selections, cube pencils and singular tables, invariant forms and their relations, one binary and one ternary pair space, and the shape windows.

- The suite also checks certificate and manifest tampering, crash scoring, path guards, and the death of live descendants after a timeout. Teardown blocks SIGTERM in the parent, sends SIGTERM to the process group, waits one grace second, then sends SIGKILL, and verifies that even a grandchild ignoring SIGTERM dies.

- [Certificates](CERTIFICATES.json) record counts, explicit witnesses, the short-shape rank windows and the inputs used in the sampled lift checks.
