# Arithmetic Tensor Curve: Finite Rank Bounds, Spectral Flow and Quartic Fibers

This study proves exact finite theorems about three parts of a larger manuscript
and checks them with a self-contained Python verifier. Each theorem isolates what
finite computation can and cannot establish. The upstream source is `openai/math`
at `a2bbc6fd79ca59f967fa6599169d1e688ca75185`, cited for provenance only.

## Part I: shared-map rank bounds and approximation rates

When several matrix equations must factor through the same pair of maps, the
exact cost of the smallest intermediate space is `d - floor(d/t)`, where `d` is
the target dimension and `t` counts the distinct scalar labels. Testing every
matrix substitution separately sees only `ceil(d/2)`. The gap is real: at
`d = m = 2` with labels `1, -1` the true cost is two while every substitution
test allows one.

For a single rational matrix, the attainable exponential saving rates at each
place form an explicit open box. The endpoints involve the gcd of maximal minors,
the sum of their squares, and the eigenvalues of the Gram matrix. Their sum over
active places is exactly `h - (1/2) log r + (1/r) log(Delta/V)`. One-power
savings and savings tending to zero per copy both fail.

## Part XVIII: spectral-energy conservation and single-share recovery

For a positive definite form and a skew endomorphism, the squared norms of the
velocity eigenspace projections of any mark sum to twice the height of that mark.
The signed crossing count is zero because opposite crossings cancel, yet their
energy contributions add. Knowing `m` distinct squared speeds, the first `m`
energy moments determine all branch weights, and `m - 1` moments do not.

Recovering a rational line from one labelled share requires the characteristic
polynomial to be irreducible over the rationals. In dimension three an explicit
cubic construction achieves this. No skew matrix over a real field of degree at
most two can do it, so degree three is minimal.

## Part XX: quartic fibers and local-count indistinguishability

The verifier enumerates all 2,393 marked quartic fibers `(X^2 - a)^2 = b` across
nine primes (3, 5, 7, 11, 13, 17, 19, 23, 29). It computes root counts over each
field and its extensions up to degree four, verifies the cycle structure of
Frobenius on each fiber, and checks 127 auxiliary double covers including 18
singular controls.

Two smooth quartic graphs can agree modulo any finite list of primes, have
identical point counts over every finite field, and coincide on all positive
integral points through any prescribed height, yet their shifted height zeta
functions differ by a simple pole at `3/4`. Finite local data cannot certify the
global pole structure.

## What is not claimed

`NO_FORCED_LINK` applies throughout. No finite loop certifies analytic
continuation, a limiting rate, or a global correspondence. The finite theorems
stand on their stated hypotheses alone. The manuscript's global arithmetic and
analytic claims remain separate and are neither proved nor refuted here.

## Files

| File | Role |
|---|---|
| `CURVE389_FRONTIER_THEOREMS.md` | Full theorem statements, proofs, and 19 verbatim TeX excerpts with line citations |
| `verify_curve389_frontier_theorems.py` | Self-contained verifier: 61,472 positive checks, 145 matched nulls |
| `RECURSIVE_WHY_PEEL_CURVE389_FRONTIER.md` | Why each finite conclusion stops where it does, with a four-level sieve per part |
| `CURVE389_FRONTIER_RECEIPT.md` | Verification receipt with interpreter modes, output hash, and check counts |
| `SHA256SUMS.txt` | Checksums over all payload files |

## Verification

Run `python3 -B verify_curve389_frontier_theorems.py` with Python 3.10 or newer.
The verifier uses only integer and rational arithmetic. It passes under
`python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` with exit code
zero, empty stderr, and byte-identical stdout (1,711 bytes, SHA-256
`d969799285c8e3889c488c6cf925c4f47c64d11796dd4172116b9b7c0a49906a`).
