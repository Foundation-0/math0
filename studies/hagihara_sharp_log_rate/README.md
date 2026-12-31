# Sharp logarithmic rate for a third-order recurrence

This bundle studies [Hagihara, arXiv:2611.10920v2, Conjecture 3.3](https://arxiv.org/abs/2611.10920v2) at the triple root (1/3). It includes written existence and sharp logarithmic-rate arguments and two exact arithmetic verifiers for the algebra and finite examples.

## Relation to earlier work

The hypotheses, notation, telescoping identity, sign and tail bounds, and nonexistence when Q is eventually negative restate [merged #512, Theorem 1 and Section 2](https://github.com/Foundation-0/math0/blob/e5aa115811e09d27d8585e586d18ea8a10f5d8b7/studies/hagihara-conjecture-3-3-case-ii2/CONJECTURE_3_3_CASE_II2_REPORT.md). Existence for the positive-Q range is beyond that merged result but overlaps [open #547](https://github.com/Foundation-0/math0/blob/131294d417f79f4607e4d1b2aeca3cdb1e96a4db/studies/hagihara_conj33_positive_ray_dichotomy/MANUSCRIPT.md) (open, unmerged). The explicit logarithmic decay rate also follows from the cube-root reduction in [open #515, Section 6](https://github.com/Foundation-0/math0/blob/709e2d541ed5607249ca1f0fb585a1067e695e09/studies/hagihara-conjecture-3-3-complete/HAGIHARA_CONJ33_COMPLETE_REPORT.md) (open, unmerged), as used by #547; the L_n argument here gives a shorter independent route. We claim neither global priority nor a new existence result over #547.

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
