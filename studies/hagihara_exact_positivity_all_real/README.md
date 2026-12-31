# Hagihara's exact positivity range

The sequence in Hagihara's Example 3.7 is strictly positive at every index exactly when $t\geq\alpha$, where $\alpha$ is the unique negative root of $(1+t)^3-27t^2$. The manuscript combines the previously established sign-change side and radius formula from [merged #511, Theorems A and B](https://github.com/Foundation-0/math0/blob/cac8b85132a758511013aaea010268db429b8367/studies/hagihara-example-3-7-sign-changes/PROOF_REPORT.md) with a positive-moment representation on $[\alpha,0)$ and the exact root-modulus crossover. The positivity at the threshold was already shown in Hagihara’s Example 6.2; the contour gives an independent proof. The ramification observation restates the scope of the merged report. [Proof and scope](MANUSCRIPT.md)

## Reproduce

Run with Python 3.10 or later. The verification scripts use the standard library and exact integer and rational arithmetic.

```sh
export PYTHONDONTWRITEBYTECODE=1
python3 -I -B run_r4.py --check
python3 -I -O -B run_r4.py --check
python3 -I -B -W error run_r4.py --check
sha256sum -c SHA256SUMS.txt
```

R4 names the verification protocol that checks the mathematics, mutation results, interpreter parity and file manifest. It runs each verifier and the mutation suite in three interpreter modes and compares their output byte for byte. The bundle is read only during a check. Temporary copies outside it hold the refusal probes and mutations.

The optional `--root` accepts a relative or absolute directory path with no symbolic links in its components. The refusal probes cover symbolic links at the root and its ancestors, changed line endings, and other changes to the sealed files or inventory.

Use `python3 -I -B run_r4.py --write` to create a seal from the six source files and, optionally, an already valid certificate. An existing seal is checked in place. A partial seal, an inventory mismatch or any disagreement with existing seal data causes refusal. A revised bundle can be sealed from a fresh directory with the revised source files.

## Files

| File | Role |
|:---|:---|
| `MANUSCRIPT.md` | Proof over all real parameters, the ramified branch and the exact modulus crossover |
| `positivity_certificate.json` | Root brackets, polynomials through index 24, Hankel determinants and strict sign witnesses |
| `verify_hagihara_positivity.py` | Sparse polynomial products, rational elimination and exact adjacent term sums |
| `independent_oracle.py` | Polynomial evaluation grids, multinomial counts, Bareiss elimination and power series coefficient extraction |
| `mutate_hagihara_positivity.py` | Paired source mutations and certificate mutations, with exception controls for both verifiers |
| `run_r4.py` | Read only checks, seal creation, file inventory and refusal probes |
| `R4_RECEIPT.json` | Canonical record of the nine program runs and mutation counts |
| `SHA256SUMS.txt` | SHA256 digest of every other file in the bundle |

The primary verifier sums adjacent binomial terms for the sign witnesses. The oracle extracts the coefficient of a power of the cubic by differentiating that power and solving for each coefficient in turn. Both compare the witness values at indices 7, 8 and 19 to their coefficient rows. The manuscript supplies the proofs over intervals.

Each verifier rejects 28 paired source changes (`semantic_mutants`) and 12 certificate field edits (`certificate_mutants`) with the expected labels. The `crash_as_kill` count is zero across the mutations and controls. The 12 crash controls exercise six exception types in each verifier, including `OSError`. Crashes during mutation trials are also counted separately.
