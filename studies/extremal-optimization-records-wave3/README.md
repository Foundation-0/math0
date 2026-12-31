# A lower bound for signed autoconvolution

For real integrable $f$ supported on $[-1/4,1/4]$ I obtain

$$
\|f*f\|_\infty \ \ge\
\frac{10^{12}}{749999999769}\left(\int f\right)^2.
$$

This is a proposed improvement to the [signed third autocorrelation constant, entry 1d](https://github.com/teorth/optimizationproblems/blob/4d32733ba08a705586ffdb36f1e308fc08c9a052/constants/1d.md). It uses both sides of the bound on $f*f$ and remains unrefereed.

| Lower bound | Exact value | Excess over $4/3$ |
|---|---:|---:|
| Tiruviluamala, 19 December 2026 | $100000000009/75000000000$ | $3/25000000000$ |
| This study | $1000000000000/749999999769$ | $308/749999999769$ |

The increase is $5450000000693/18749999994225000000000$, about $2.18\times10^{-8}$ percent of the earlier bound. The margin above $4/3$ grows by a factor of $7700000000000/2249999999307$, just over $3.42$.

The first Fourier crossing tells us where the measure has to put mass. Near one end of the contour a single interval suffices. Near the other we can use two intervals reflected about zero. Removing mass there costs less at the earlier test frequencies. In each cell, cumulative mass also gives a sharp lower bound for the integral of a squared monic quadratic. These two observations and centring the exponential determinants let us remove $231/10^{12}$ while preserving two Fourier values exactly.

## Evidence and scope

The [proof](proof.md) uses [Tomar's nested certificate](https://hexagonmath.org/pdf/2611.00395v1#page=13) through [Kirschenman's transfer](https://github.com/willk30/optimization-certificates/blob/c1ead4cfdde623a57d3a60f8b8abe56337095927/c1d-lower/PROOF.md). The common header was checked against archived part 000. Acceptance and coverage of all 2,048 parts are inputs from Tomar. This study does not replay the full archive.

- [SignedWindow.lean](SignedWindow.lean) uses only `Init`. Its 16 theorems cover the rational comparison, all 208 parameter checks given the window masses and earlier-frequency bounds, the quartic and fifth-power inequalities, the mass and error budgets, and the logic of finite descent.
- [verify.py](verify.py) reads the literal witness rows and [geometry](header.json). It independently checks the window masses, tile coverage, earlier-frequency bounds and all parameter inequalities with integers and rational numbers. It rejects 16 mutations.
- The continuous argument, including interpolation, quadrature and the application of the nested certificate, is given in the proof. The Lean results certify parts of that argument. They do not constitute an end-to-end formalisation of the analytic inequality.

## Replay

Run `./replay.sh` here with Lean 4.36.0, `leanchecker` in `$HOME/.local/bin` and Python 3.10 or later. The script builds in a disposable subdirectory, audits every theorem, runs both kernel checks and compares the three isolated verifier runs byte for byte. For the arithmetic alone run `python3 -I -B verify.py`.

The three runs gave SHA-256 `aad40c94ab155152803fdebe86a9902103672e19bac21065813f3db89eaddf71`. Both kernel replays passed. The only dependencies reported by `#print axioms` were subsets of `propext`, `Classical.choice` and `Quot.sound`.
