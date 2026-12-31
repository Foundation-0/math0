# Weighing matrices from paired circulants, group development and zero padding

A weighing matrix of order n and weight w is an n by n matrix with entries 0, 1 or -1, orthogonal rows, and exactly w nonzero entries in each row. This study archives 158 verified weighing matrices. Each ships as a compact generator in `results/`, pinned by SHA-256 in `results/summary.csv`.

The standalone verifier `verify_wave2_weighing_exact.py` re-expands every generator from scratch and checks every ordered row product in integer arithmetic.

66 of the 158 fill gaps in [Perreault's Table 3](https://library.arithmoi.org/library/explorations/weighing-matrices-160/read/9/). Eleven carry the label N1 in the index, meaning no located public comparison covers them: four at order 180 and seven at order 184.

Combined with the cited published results, the certificates cover every weight at orders 180, 184, 216, 232 and 248. Worldwide priority remains unverified, and no new unrestricted Butson or binary Legendre existence result is claimed.

## The correction to the eight-block array

The eight-block Kharaghani array (Lemma 2 of [SS-2024-0379](https://www3.stat.sinica.edu.tw/ss_newpaper/SS-2024-0379_na.pdf#page=18)) needs one condition beyond commuting blocks and complementary periodic autocorrelation: aggregate amicability.

With the displayed ordering, the off-diagonal blocks at positions (1,2), (3,4), (5,6) and (7,8) equal -D, where D sums the terms A(2r-1) A(2r)^T - A(2r) A(2r-1)^T over r = 1..4. So D = 0 is necessary and sufficient once the correlation test passes.

The archive includes a concrete counterexample (order-three identity, cyclic permutation, six zero blocks) that commutes and passes the correlation test yet fails, checked both in Lean and in the Python replay. The same corrected condition yields the four dense weights 171, 173, 175 and 179 at order 184 through paired words with opposite holes.

## Verification

```sh
sha256sum -c SHA256SUMS
python3 -I -B run_r4_all.py
cd lean && lake build && lake env leanchecker --fresh KharaghaniWeighing
```

The runner executes the verifier and seven companion checkers under three isolated interpreter modes and requires byte-identical receipts; the recorded receipt is in `R4.txt`. All 22,753,076 single-entry mutations and negative controls are rejected, including 99 rotations that preserve every autocorrelation but break amicability.

`lean/KharaghaniWeighing.lean` compiles under Lean 4.37.1 with warnings as errors, imports only Init, and uses no placeholders, axioms or native evaluation. Inspection of the principal declarations reports only the standard dependencies propext, Classical.choice and Quot.sound. Certificate instantiation is checked in Python integer arithmetic, not inside Lean.

See [REPORT.md](REPORT.md) for the full comparison tables, the Butson and Legendre screens, and the per-directory search notes.
