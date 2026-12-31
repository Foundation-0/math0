# Why two cyclic patterns stop at distances 13 and 17

Changing the shifts in the 24-column weight-five pattern cannot give distance 14. The 10-column weight-seven pattern cannot give distance 18. Both bounds hold for every period. The [two examples](README.md) attain them at periods 32 and 81.

The conclusions depend on the fixed pairings from [984, 82, 13](https://qecchallenge.com/codes/984-82-13.json) and [210, 42, 11](https://qecchallenge.com/codes/210-42-11.json). Other pairings and other incidence patterns remain open.

## How can one operator cover every period?

Write a, b, c, d for the four free shifts in the order from the [solver](src/lifts.py). In this calculation d denotes the fourth shift. Write D for distance. An entry [j, r, s, u, v] in the [operator lists](data/operators.json) selects position ra + sb + uc + vd in column block j. Reduce positions modulo p and cancel equal terms in pairs.

The [identity checker](src/ceilings.py) first works with integer coefficient vectors. A selected position e contributes to the check at e−h if the check shift is h. When all contributions cancel in pairs before substitution, they cancel after any substitution. This proves zero syndrome, even when some positions coincide.

To prove a word is logical, it suffices to find an opposite word with zero syndrome and odd overlap. Every sum of checks has even overlap with such a word.

## Weight seven

The 17 terms of `seven_x` give zero Z syndrome. Take every copy of columns 2 and 3 as the opposite word. Each X check touches either both columns or neither. The 17 terms touch these columns an odd number of times in total. Cancellations preserve this parity, so D ≤ 17.

## Weight five

Set A = 2a + b and B = 2a + 2b − c. Both `five_z` with 13 terms and `five_x` with 20 terms have zero syndrome. For each relative shift count their intersections modulo two. Record a pair in the same column at positions i and j by the monomial t raised to i−j.

The checker multiplies out the lists and obtains the following correlation polynomial over the binary field.

```text
(t^(-A) + 1 + t^A) (1 + t^(-B))
```

Reduce exponents modulo p. If the result is nonzero, some translate gives an odd overlap. This proves D ≤ 13.

Otherwise translation by B preserves the support of the first factor. That support has size one or three because equal terms cancel in pairs. Every orbit of this translation has size equal to the additive order h of B modulo p. Hence h is one or three.

Now take an X word on columns 0, 2, 9 and 16 at positions 0, 0, 0 and b. Its only syndrome terms occur at 0 and B in Z row block 1. Add its h translates by 0, B, …, (h−1)B. The endpoints cancel, leaving a word of weight at most 4h.

Every copy of columns 1, 2, 5, 6 and 10 together gives zero X syndrome. Each four-term piece overlaps this word oddly. Since h is odd, their sum remains logical. This second case gives D ≤ 12.

## Can a rank drop compensate for the distance limit?

A rank drop means that some checks are redundant, which increases k. In the weight-five pattern every period gives kD²/n below 16. In the weight-seven pattern every admissible period gives a score below 65.

If p and all four shifts have a common factor g, group copies by residue modulo g. This gives g copies of the code with period and shifts divided by g. Rate and distance stay the same. Assume from here on that gcd(p,a,b,c,d) = 1.

Write U, V, W and Y for t raised to the four shifts. Calculations take place in the binary polynomial ring modulo tᵖ + 1. A monomial acts by cyclic translation and is invertible. The identity checker eliminates all but one row per side using monomial pivots. Each pivot accounts for p independent binary checks.

Let G be the greatest common divisor of tᵖ + 1 and all entries of the final row, clearing negative exponents by shifts. A coefficient multiplying this row to zero must be divisible by (tᵖ + 1)/G. This follows by cancelling the common divisor and applying the polynomial Bézout identity. The rank deficit therefore equals the degree of G. This includes repeated factors for even p.

### The 24-column pattern

Suppose G is nonconstant and work modulo G. The checker verifies the entries used below in the final rows.

* On X, columns 0 and 4 give V = 1 and UY = 1. Columns 1 and 18 give W = 1/U and W = U²V. Column 22 gives 1 + U + U²V = 0.
* On Z, columns 2 and 11 give V = 1 and W = U²V. Columns 13 and 19 give Y = U²V and UY = 1. Column 7 then gives 1 + U + U² = 0 after multiplication by a unit.

On either side V = 1, W = Y = 1/U and 1 + U + U² = 0. Hence U has order three. The gcd assumption expresses t as a product of powers of U, V, W and Y. Thus t is U or U². In particular G divides t² + t + 1, even for even p.

This bounds k by 2p + 4. At p ≥ 15, even the largest resulting score, (2p + 4)169/(24p), is below 16. Full rank already bounds the score by 169/12 at every p.

For a deficit at smaller p, the period must be divisible by three. Up to simultaneous negation, the shifts must be (1,0,2,2) modulo three. The [small-period calculation](results/ceilings.txt) covers every normalised tuple in these residue classes. It finds an X operator and checks zero syndrome and a nonzero remainder under X row reduction.

| Period | Tuples up to sign | Largest witness weight |
|--:|--:|--:|
| 3 | 1 | 4 |
| 6 | 15 | 5 |
| 9 | 81 | 5 |
| 12 | 240 | 7 |

All four bounds give scores below 16 even with four extra logical qubits.

### The 10-column pattern

If a deficit occurs, evaluate the last row at any root of G in a field extension. Put R = UY/V². On either side, column 0 gives 1 + R + R² = 0 after multiplication by a unit. Hence R³ = 1 and R differs from one.

On X, columns 8 and 4 give

```text
V = 1 + R/U
U/V² + 1 + UR² = 0.
```

Substituting U = R/(1 + V) yields V³ = R. On Z, columns 4 and 8 give

```text
U = R(1 + 1/V)
V² = U + R.
```

Again V³ = R. Therefore V has order nine. The six powers of two from 1 through 32 give distinct residues modulo nine, and 64 gives residue one. Repeated squaring therefore gives six conjugate roots. The polynomial v⁶ + v³ + 1 of degree six is their minimal polynomial.

In this field the checker evaluates both possible expressions V³/(1 + V) and V² + V³ for U. Each has 63rd power one, with ninth and 21st powers different from one. Thus U has order 63. As U is a power of a pth root of unity, 63 divides p.

With ten column blocks and at most 1,000 qubits, p ≤ 100. Only p = 63 remains. Here t itself has order 63 and a is coprime to 63. Each of the six possibilities for V fixes U on a given side, and U fixes t uniquely among the 63rd roots. Since t⁶³ + 1 has simple roots, the deficit per side is at most six. Even k = 138 gives at most 138 × 289 / 630, below 65.

For periods 65 through 96 the original period has no factor of 63. Both matrices have full row rank and the score is at most 289/5. The period-81 example reaches that limit.
