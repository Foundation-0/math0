# Vicarious Equant Obstruction, Affine SRAM Swizzle, Smooth Orthogonal Groups, and Sona Curve Separation

A pure-Init Lean module (105 declarations) and an independent Python verifier of four algebraic/combinatorial themes.

- Equant: the Python Fourier-logarithm script derives the series through order e⁵. Lean checks supplied coefficient expressions and cleared polynomial identities; coefficients of order four and five are definitions, not a formalized series derivation. The rational cubic obstruction and modular descents are proved for integer numerator/denominator pairs, not for real parameters. The delta2 declaration only cancels a pair of opposite terms.
- Affine swizzle: Lean proves row injectivity and sufficient coprimality conditions for column, diagonal and anti-diagonal injectivity; it also proves a coprime-stride existence equivalence with gcd(N,6)=1. The equivalence with existence of all four conflict-free maps has not been joined in Lean. The Python verifier enumerates N=2..64; N=32 fails and N=31,a=2 succeeds. No universal necessity theorem connecting the four maps to the coprime-stride condition is claimed as formalized.
- Orthogonal groups: Lean proves the SO(2,Z[1/6]) arithmetic collapse, odd powers of 3 sum-of-two-squares obstruction, prime-5 rotation identities and Cayley orthogonality/determinant polynomials.
- Sona: the finite 2×3 and 3×3 counts are 16 vs 15 and 240 vs 192, respectively, reproduced by the Python full-state cycle count and exact Bareiss determinants.
- SHA256SUMS.txt seals the module and verifier.

## Verification

Compile and verify the Lean module with Lean 4.37.1 (`-DwarningAsError=true`) and `leanchecker --fresh`:

```bash
lean -DwarningAsError=true -R . -o TenTraditionEquantKishnawiSona.olean TenTraditionEquantKishnawiSona.lean
LEAN_PATH=. leanchecker --fresh TenTraditionEquantKishnawiSona
```

Run the independent Python verifier across all three isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`) and confirm byte-identical stdout with empty stderr:

```bash
python3 -I -B verify_ten_tradition_r4.py
python3 -I -O -B verify_ten_tradition_r4.py
python3 -I -B -W error verify_ten_tradition_r4.py
```
