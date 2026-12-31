# Sharp logarithmic rate for a third-order recurrence

This bundle proves existence of positive tails and computes their sharp logarithmic decay at the triple root (1/3). It includes a manuscript and two exact arithmetic verifiers for the algebra and examples.

## Run the checks

Use Python 3.10 or newer with the standard library on a POSIX system. The separate hash check uses GNU `sha256sum`.

```sh
python3 -I -B verify_bundle.py --check
sha256sum -c SHA256SUMS.txt
```

The default command checks the file inventory, hashes, arithmetic, mutation results and agreement across Python modes. The bundle can be read-only. The checks need a writable temporary directory outside the bundle and use `TMPDIR` or `/tmp`.

Use an absolute or relative `--root` to select a bundle copy. Both bundle and mutation commands reject symlinks in any component of that path, including links in system directories.

The [manuscript](MANUSCRIPT.md) proves the result for all solutions covered by the hypotheses. In the two families tested by the finite certificate, an ultimately positive solution eventually lies in the closed octant. Applying the inverse at every earlier step down to index 1 puts its state at the certificate horizon in that octant, even if positivity begins later.

The three rays pulled back from the horizon therefore bound the rate and weighted ratio for every such solution at each sampled index after normalization to `x_1=1`.

## Files

- `verify_sharp_log_rate.py` checks polynomial identities, propagates the three cone rays backwards, and encloses the weighted step and rate in rational intervals. Its `--check-math` mode runs these checks without the probe table or stored certificate.

- `independent_oracle.py` works in consecutive recurrence values, uses its own polynomial and logarithm arithmetic, and checks the certificate independently.

- `mutate_sharp_log_rate.py` changes the math in each verifier and requires a specific refusal for each change. It also tests altered certificates and checks how the verifiers report unexpected exceptions.
- `verify_bundle.py` checks and seals the bundle.

- `CERTIFICATES.json` records the finite arithmetic evidence.
- `BUNDLE_RECEIPT.json` records the results and mode parity of the component checks.
- `SHA256SUMS.txt` binds the files by their raw bytes.

To refresh the certificate alone, run `python3 -I -B verify_sharp_log_rate.py --write`. To regenerate the certificate, receipt, and hashes together, run `python3 -I -B verify_bundle.py --write`.
