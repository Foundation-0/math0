# Certificate tables for the BH(19,15) nonexistence and order-65 maxdet study

## Live table audit (Section 1)

| family | order/params | live_prior_status | new_certified_result | N1/N2 |
|---|---|---|---|---|
| Butson | 19,15 | U | Nonexistence | N1 candidate |
| Maxdet | 65 | 148*16^31 achieved, Barba ceiling 16^32*sqrt(129) | Upper bound 3827929643007201715298525311575818292460, lower matched | N1 candidate upper, N2 lower |
| Legendre | 115 | Open | Common multipliers confined to 1,24 | N2 |
| Skew Hadamard | 404,428,596,612,668 | Open | No unrestricted resolution | - |
| Symmetric conference | 146 | Open | No hit in two-circulant searches with a common multiplier | N2 |
| Hadamard | 668,716,892 | Solved | No claim | - |
| Weighing | 4|n, 4<=n<=108, 1<=w<=n | All reported constructed | No claim | - |

## Butson BH(19,15) terminal obstruction table (Section 2)

| Top size m | Top diagonal histogram | Bottom diagonal histogram | Sorted core counts |
|---|---|---|---|
| 11 | (0,5,6) | (3,2,3) | 2 x 8 |
| 10 | (1,3,6) | (2,2,5) | 1 x 5 |

## Independent finite-field verification receipt (supplementary)

| Top block | Full-system rank over F_5 | Multiplicity | Nullity |
|---:|---:|---:|---:|
| 11 | 337 | 8 | 24 |
| 11 | 345 | 2 | 16 |
| 11 | 357 | 6 | 4 |
| 10 | 323 | 1 | 38 |
| 10 | 349 | 4 | 12 |

All 21 cases forced the required top-left zero block. All five cases with m=10 forced the indicated three-column sum relation. A further independent reduction using only the top-block nonzero-color equations obtained full ranks 110,110,90 for the three possible sorted top cores.

## Final certification status (supplementary)

| Verification item | Result |
|---|---|
| Python exact integer arithmetic | Passed |
| Bareiss determinant | Passed |
| Bare Python assertions | 0 |
| Fifth-root mutations | 400/400 rejected |
| Sign mutations | 100/100 rejected |
| Independent Butson enumeration | Reproduced |
| Independent LP modular transform | Reproduced |
| Lean 4.37.1 compilation | Exit 0 |
| Lean dependency checks | Four theorems, zero axioms |
| Complete end-to-end Lean formalization | Incomplete |
| Global priority | Unconfirmed |
| New unrestricted Hadamard or conference construction | None obtained |

## Headline bounds

- g_65 lower (achieved): 148 * 16^31 = 3147611894018680787036215118743855955968
- g_65 upper (new): 3827929643007201715298525311575818292460
- D(65) <= 2^64 * 3827929643007201715298525311575818292460
- |det A| = 2^64 * 148 * 16^31 (achieved)

## BH(10,5) positive control exponent rows

```text
0144102332
4101420233
1441032023
1014433202
4410123320
0000000000
1234024130
4130232104
4203134012
1043220314
```

## Lean verification receipt (recorded)

```text
Lean (version 4.37.1, x86_64-unknown-linux-gnu, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)

'rounding' does not depend on any axioms
'noTen' does not depend on any axioms
'noEleven' does not depend on any axioms
'witness' does not depend on any axioms
exit 0
```

## C++20 NTT recorded output

```text
mod 47 words 3850 profiles 3850 complementary 0
```
