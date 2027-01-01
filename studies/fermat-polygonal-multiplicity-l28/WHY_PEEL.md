# Why the L(28) claims hold, and where the check stops

## Why does A(2^m) = tau(m) - 1?

Write `s - 2 = 2(N - r) / (r(r-1))`. For `N = 2^m` the denominator splits into the coprime factors `r` and `r - 1`. Divisibility then forces `r` to be a power of two and `r - 1` to divide `2^m - r`, which reduces to a divisor condition on `m`. Counting the surviving ranks gives `tau(m) - 1`.

## Why does A(2^m + 1) depend only on the odd part of m?

`2^d + 1` divides `2^m + 1` exactly when `d` divides `m` and `m / d` is odd. Adding 1 to `N` changes the condition from `x^m - 1` divisibility to `x^m + 1` divisibility, and that is where the powers of 2 in `m` drop out.

## Why could the sweep finish in 64 seconds?

Each representation with rank `r` forces `N = r mod r(r-1)/2`. Only ranks up to about `sqrt(2N)` matter, so the sieve visits each residue class once instead of testing every `N`.

## What everything rests on

Elementary divisibility of `x^m - 1` and `x^m + 1`, and the Chinese remainder theorem for the moduli `r(r-1)/2`. The density class `N = 148 mod 168` comes from combining three such moduli with `D = 168`.

## What was ruled out

- A programming slip in the source paper's formulas: none found. The 269 exact checks pass in three interpreter modes with identical output.
- A smaller integer with 28 or more representations: none found by the sieve.
- A hidden edge case in `A(2^m + 1)`: the Lean proof covers every `m >= 1`.

## Open boundary

Minimality of `L(28)` up to 14,189,300,403,201 and the density bound `1/(8D^2)` are not proved in Lean. The witness itself is Husnain Raza's 2024 OEIS upper bound; this study confirms it is also the minimum.
