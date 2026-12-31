# Neighbourhood complexity in the slow factorial range, and powers of small classes

This study answers Problem 8 of Sylvester, Zamaraev and Zhukovskii (arXiv:2611.15299): powers of small hereditary classes are small.

It closes the gap on neighbourhood complexity for classes of speed (n!)^{1+eps}. The maximum has order exactly (n log n)^{1+eps}.

For each fixed r >= 2, the sharp speed threshold for a universal r-th power is delta = 1/(r-1).

## Results

- Theorem 1: matching bounds of order (n log n)^{1+eps} for classes of speed o((n!)^{1+eps}).

- Theorem 5: small classes stay small under graph powers (Problem 8: YES). The idea appeared earlier in a public issue; the write-up here is complete.

- Proposition 9: ell-subdivision closures have speed O((N!)^{1+1/ell}) and universal (ell+1)-st power.

- Proposition 10: fixed-r universality forces delta >= 1/(r-1), matching Proposition 9.

## Replay

From this directory:

```sh
python3 -I -B run_r4.py --check
python3 -I -B verify_szz_powers.py
python3 -I -B mutate_szz_powers.py
sha256sum -c SHA256SUMS.txt
```

`run_r4.py --check` runs both scripts in three interpreter modes and compares output byte for byte against the stored receipt.

`verify_szz_powers.py` checks 20 finite instances in exact arithmetic (513,841 cases).

`mutate_szz_powers.py` runs 74 mutants; all 74 are killed.

## Scope and limits

The programs check finite instances of single proof steps. The theorems rest on the written proofs in MANUSCRIPT.md, which have had no independent review.

Theorem 1(a) is probabilistic. Theorem 5 uses the main theorem of the source paper as a black box; that proof was not re-verified.

Third-party source files are not redistributed; citations and hashes are in sources/PROVENANCE.md.
