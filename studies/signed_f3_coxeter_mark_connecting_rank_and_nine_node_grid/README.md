# Coxeter marks and nine-node grids

This study proves two results for readers working with finite group actions. It computes the Coxeter mark and the sign reversal of dual connecting ranks over $\mathbf F_3$, and gives an equivariant signed lift of integer margins on the grid of a nine-node cubic.

[Manuscript](MANUSCRIPT.md) contains the proofs, the orbit and stabilizer argument, and the scope of the arithmetic applications.

## Replay

Run from the study directory with Python 3.10 or newer on Linux, which supplies the process controls. Only the standard library is used.

~~~sh
python3 -I -B verify_bundle.py --root . --check
python3 -I -O -B verify_bundle.py --root . --check
python3 -I -B -W error verify_bundle.py --root . --check
sha256sum -c SHA256SUMS.txt
~~~

Each check verifies all eight digests and replays the two independent derivations and the mutation suite in three interpreter modes. All three commands that invoke the verifier print the same summary. Temporary files live outside the study directory. The check also works on a read-only copy.

A full check takes about 40 seconds wall-clock because the three modes run concurrently, and the receipt timings are wall-clock measurements of that concurrent replay. Every child process runs under a 30 second inner limit inside the mutation runner and a 60 second outer limit in the bundle runner; a timeout kills the whole process tree with SIGTERM followed by an unconditional SIGKILL.

| File | Contents |
|---|---|
| `verify_f3_coxeter_mark.py` | Direct finite calculation |
| `independent_oracle.py` | Separate derivation using raw module arithmetic, cycle transfer and definition-based connecting maps |
| `mutate_f3_coxeter_mark.py` | Paired mathematical changes, tamper probes and process controls |
| `verify_bundle.py` | File inventory, manifest, replay and sealing |
| `CERTIFICATES.json` | Canonical exact certificate data |
| `BUNDLE_RECEIPT.json` | Recorded measurements in integer nanoseconds and observed counts |
| `SHA256SUMS.txt` | Eight file digests in binary LF form |

Use `--seal` in place of `--check` to derive and write a new certificate, measured receipt and manifest. The manifest is replaced last. The elapsed measurements in the receipt describe the seal run and can vary when resealing. Verification compares the mathematical data and observed counts on every run.
