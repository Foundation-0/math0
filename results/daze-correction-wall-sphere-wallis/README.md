# DAZE correction bound, marked-domino totient bridge and sphere-Wallis ratios

This standalone Lean 4.36.0 package verifies three exact, elementary results
using only Lean's `Init` library. The arithmetic identities are classical.
The correction estimate is conditional on the stated finite norm hypotheses.

## Law-4 scope

| Result | Status and scope |
|---|---|
| Quantitative correction bound | Proved for arbitrary subtraction with a rationally scaled nonnegative norm readout and the reverse triangle inequality. At a hypothetical strict-right zero, a terminal tending to zero under a fixed strict contraction would leave a positive correction gap. |
| Pascal shallow diagonal | Proved for every natural index, including zero. |
| One marked domino and Euler's totient | Proved for every positive index, with an explicit coprime-start filter. The divisor convolution is proved independently by partitioning the starts into gcd classes. |
| Sphere-Wallis rational coefficients | Product, quotient, partial-product recurrence and closed form proved for every natural index. The geometric interpretation uses positive indices and the classical Gamma formulas. |
| Native DAZE arithmetic-to-physical transport | Open. The marked-domino construction supplies an additional arithmetic operation. Establishing that the native readout implements that operation and identifying a prime-spike measure require further theorems. |
| Nonzero physical mode closure and the Riemann hypothesis | Open. The correction estimate gives an obstruction to a vanishing correction in the specified finite passage. An inlet-preserving physical lift through possible zeros remains to be established. Existence of a strict-right zero is hypothetical. |
| Odd-zeta values or adjacent zeta ratios in $\mathbb Q\cdot\pi^{\mathbb Z}$ | Outside the proved identities. Such closure remains unestablished here. The rational coefficients concern the Archimedean sphere factors. |

## Quantitative correction

Let $D>0$ be a common denominator for the finite rational data, with the
norms of $a$, $V\Theta a$, $e_{\rm last}\Phi$, and the correction $r$ written
as $A/D$, $B/D$, $T/D$, and $R/D$. Write $k=K/D$. The hypotheses are
$D\le A$, $K<D$, $DB\le KA$, and $A\le R+T+B$.
The last inequality follows by applying the reverse triangle inequality
twice to $r=(a-V\Theta a)-e_{\rm last}\Phi$.

Multiplying the triangle inequality by $D$, using the return bound, and
multiplying $A\ge D$ by the positive gap $D-K$ gives
$D(D-K)\le D(R+T)$. Cancellation gives $R\ge D-K-T$.
With $T=|\Phi|D$, this is
$$
\|r\|\ge 1-k-|\Phi|.
$$

[`Correction.lean`](DazePiWall/Correction.lean) contains
`correctionScalarBound`, `correctionLowerBound`,
`correctionStrictlyPositive` and `correctionHalfGap`. The common denominator
can be chosen for any finite collection of rational values. The half-gap
theorem gives $\|r\|\ge (1-k)/2$ whenever $|\Phi|\le (1-k)/2$.
It works at each finite cut even when the underlying space and the common
denominator vary.

[`Witnesses.lean`](DazePiWall/Witnesses.lean) checks six iterations of a
two-prime example. The flight is $\operatorname{diag}(1/2,1/3)$, the
rotation has rows $(3,-4)/5$ and $(4,3)/5$, and the initial vector is $(1,2)$.
The orbit numerators have denominators $30^n$. The loss numerators have
denominators $900^n$. The kernel checks ordered loss, contraction, the
Plücker identity and the squared residual bound, together with the
noncommuting order and sharp scalar threshold controls.

## Marked-domino bridge

[`Pascal.lean`](DazePiWall/Pascal.lean) defines binomial coefficients by the
Pascal recurrence and Fibonacci numbers with $F_0=0$, $F_1=1$.
The proof of `shallowDiagonal_eq_fib` first extends the diagonal by zero
terms, proves the two-step recurrence and then cuts the sum at
$\lfloor m/2\rfloor$:
$$
\sum_{k=0}^{\lfloor m/2\rfloor}\binom{m-k}{k}=F_{m+1}.
$$

In [`Totient.lean`](DazePiWall/Totient.lean), total size means the sum of
the units in the word. A start $1\le j\le n$ specifies
$j-1$ singles, one domino, and $n-j$ singles, of total size $n+1$.
`oneDominoWord_valid` verifies the size, domino count and initial run.
`markedDominoWords_nodup` proves that distinct retained starts give distinct
words. Filtering by $\gcd(j,n)=1$ gives exactly $\varphi(n)$ words in
`markedDomino_eq_totient`.

For `sum_totient_divisors`, each divisor $d$ of $n$ supplies the starts
$(n/d)j$ for $1\le j\le d$ with $\gcd(j,d)=1$.
Their gcd with $n$ is $n/d$. Every start $x$ has a unique such class, with
$d=n/\gcd(x,n)$ and $j=x/\gcd(x,n)$.
The concatenation of these disjoint lists is a permutation of the starts
$1,\dots,n$, proving
$$
\sum_{d\mid n}\varphi(d)=n.
$$

The coprimality filter is an explicit extra operation on the tiling
construction. The Fibonacci specialization alone supplies the total
tiling count.

## Sphere ratios and Wallis partial products

[`SphereWallis.lean`](DazePiWall/SphereWallis.lean) uses `NatRatio`, a
nonnegative rational numerator with a positive denominator. Its
`equiv` relation is exact rational equality by cross multiplication,
so reduction to lowest terms is unnecessary. The correction file uses
signed integer numerators on a common positive scale. These formulations
avoid the classical-choice dependency of the normalized arithmetic
operations in Lean 4.36.0's `Rat`.

With $C_m=\binom{2m}{m}$, the two coefficient sequences are
$$
E_m=\frac{mC_m}{4^m},\qquad O_m=\frac{4^m}{C_m}.
$$

For $m\ge1$, the classical surface-area formula
$\omega_{d-1}=2\pi^{d/2}/\Gamma(d/2)$ gives
$\omega_{2m-1}/\omega_{2m}=E_m$ and
$\omega_{2m}/\omega_{2m+1}=O_m/\pi$.
The formalized identities on the rational coefficients are
$$
E_m O_m=m,\qquad
\frac{E_m}{O_m}=\frac{mC_m^2}{16^m},\qquad
\frac{E_m}{O_m} W(2m)=\frac{m}{2m+1},
$$
where
$$
W(2m)=\prod_{k=1}^m\frac{4k^2}{4k^2-1}
     =\frac{16^m}{(2m+1)C_m^2}.
$$

The recurrence for $C_m$ follows from Pascal's recurrence and the factorial
identity proved in this package. It yields the recurrence
$W(2m+2)=W(2m)\,4(m+1)^2/(4(m+1)^2-1)$.
The empty product is one. In particular the product of the adjacent
geometric ratios has the universal denominator $\pi$ and equals $m/\pi$
under the surface-area formula above. The Lean statements certify the exact
rational coefficients.

The Wallis formula is also recorded in [OEIS A092054](../oeis-a092054/README.md).
That result concerns the reduced numerator and denominator of the continued
fraction $[1;1/2,\dots,1/n]$. Its continued-fraction and valuation proofs
remain in the existing result. The [prime-mirror Cayley scattering
study](../../studies/prime-mirror-cayley-scattering/) uses the standard
Mathlib totient theorem. This package supplies a constructive `Init` proof
for the finite divisor sum. The related [conserved-current
study](https://github.com/Foundation-0/math0/pull/197) is a pending Mathlib
formalization of conditional confinement and Schur-inlet algebra.

## Verification

All 20 public theorems have explicit `#print axioms` commands in
[`AxiomAudit.lean`](AxiomAudit.lean). They report the following exact sets.

| Axiom set | Public theorems |
|---|---|
| `[]` | `choose_zero_right`, `twoPrimeWitnesses`, `flight_rotation_noncommuting`, `sharpCorrectionWitnesses` |
| `[propext]` | `markedDomino_eq_totient` |
| `[propext, Quot.sound]` | `correctionScalarBound`, `correctionLowerBound`, `correctionStrictlyPositive`, `correctionHalfGap`, `shallowDiagonal_eq_fib`, `centralChoose_pos`, `centralChoose_step`, `oneDominoWord_valid`, `markedDominoWords_nodup`, `sum_totient_divisors`, `sphereRatio_product`, `sphereRatio_quotient`, `sphereRatio_wallis`, `wallisClosed_step`, `wallisProduct_eq_closed` |

Run from this directory.

```sh
lake build
lake env "$HOME/.local/bin/leanchecker" --fresh
lake env lean AxiomAudit.lean
python3 -I -B verify_daze_pi_wall.py
python3 -I -O -B verify_daze_pi_wall.py
python3 -I -B -W error verify_daze_pi_wall.py
```

The companion Python verifier uses integers and standard-library
`Fraction` operations. It checks 180 scalar instances and the six ordered
two-prime iterations, Pascal diagonals through index 201, marked words and
divisor sums through index 200, and sphere-Wallis identities through index
30. Deliberately corrupted witnesses exercise the comparison failures.
The finite tests supplement the universally quantified kernel theorems.
