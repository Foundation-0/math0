# Witt carry in three-factor tensors

This bundle proves bounds on the first nonzero Witt carry and gives exact checks for the finite parts of the proofs. A carry is the divided sum of integer lifts of a cancelling list of pure tensors. The [manuscript](MANUSCRIPT.md) defines the class and gives the proofs.

The preceding [#538 manuscript](https://github.com/Foundation-0/math0/blob/e9d68fe8855f989f49c9b3bfa38a4bd2e040a4b6/studies/allprime_witt_carry_obstruction/MANUSCRIPT.md) already gives the Fano 28-term witness, odd-prime family, dimension-two vanishing and the length-seven floor. This work raises the binary floor from 8 to 13 and adds the dimension-three minimum, fixed-length separation, prime-field equivalence and seven-label test.

| Question | Result |
|---|---|
| First binary length with nonzero carry | $13 \le L_2^* \le 28$. The lower bound uses 38,813 simultaneous lift checks. Lengths 13 through 27 remain open. |
| One binary factor of dimension three | The minimum is 28. Nonzero carry requires both other factor spans to have dimension at least seven. The Fano witness has shape $3\times7\times7$. |
| Global unions at fixed length | The binary unions are incomparable in the cube of side 28. The Witt-only tensor has weight 541 and the degree-one-only tensor has weight 396. |
| Prime fields | Nonzero carry in any shape at length $L$ forces a Witt-only tensor in the cube of side $L$. |
| Seven-label relaxation | The ordinary and marked laws pass every four-anchor projector block and the five-anchor conditional cubic. The six-label moments would force the trace of a genuine 75-label extension to equal 20,475 almost surely, which its residue modulo four forbids. |

The binary length proof uses the two-factor case of Lovitz and Petrov's splitting theorem. The [manuscript](MANUSCRIPT.md#the-binary-length-floor) gives a proof of this case. “Outcome II” is the local name for the persistence of the trace obstruction in the seven-label test.

## Reproduce

Run with Python 3.10 or later. The programs use the standard library.

```sh
export PYTHONDONTWRITEBYTECODE=1
python3 -I -B run_r4.py --check
sha256sum -c SHA256SUMS.txt
```

The runner accepts an absolute `--root` or one relative to the working directory. Its default root is the directory containing the runner. The selected root directory and its entries must be real directories and regular files, respectively. Symlinks in ancestors of the selected root are allowed.

The default command and `--check` read the selected bundle in place. They validate its inventory, receipt, and hygiene, compare outputs across three Python modes, and verify that contents and modification metadata agree before and after the check. Run `python3 -I -B run_r4.py --probe` to exercise the refusal cases in a writable temporary copy.

Each verifier computes the full certificate from the same mathematical inputs. The independent checker constructs dual bases by cofactors, sums characters by permutation orbit, and tests projector signs by characteristic coefficients. The primary verifier uses a dual-vector search, a Walsh-Hadamard transform, and Schur complement elimination.

The certificate records each binary witness as occupied coordinates with the third index varying fastest. All 36 registered mutations must be rejected by both verifiers. Twelve injected exceptions test that a crash cannot count as a rejection.

## Reseal

`run_r4.py --write` initialises a bundle when both seal files are absent. With seal files present, it requires a complete, consistent seal and a matching recomputation. A missing seal file, a stale manifest or receipt, or a recomputed receipt mismatch causes refusal.

`run_r4.py --write --force` explicitly replaces an inconsistent seal. Extra files, symlinks, subdirectories and hygiene violations in the retained material still cause refusal. The runner validates the replacement and tests the refusal cases in temporary directories. It checks the selected bundle for concurrent changes and installs the manifest last.

An ordinary run refuses a partial installation. Use the orchestrator for seal validation. The primary verifier's `--write` command regenerates only the certificate.
