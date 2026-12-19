# Fixed characters on a finite abelian kernel

Every parity on $C_4^2$ vanishes on the order-two point $(2,2)$.
Move the same abstract $C_2$ into $C_4\times C_2$ as $\langle(2,1)\rangle$
and reading the second coordinate suffices. How the kernel sits in the
source already matters for one bit.

Suppose we already observe $\varphi:A\to B$ modulo $nB$. How many extra
characters, chosen once, will let us recover every character killed by
$m\mid n$? Put $r=n/m$ and $K=\varphi^{-1}(nB)$. The answer for observations
of order dividing $r$ is

* **Impossible** if some element of $K\cap rA$ lies outside $mA$.
* **Exactly the number of nonunit Smith factors** of $K/(K\cap mA)$ otherwise.

The embedding matters again when we charge for all possible values of a row.
The [proof and construction](THEOREMS.md) give the least possible order of
each invariant factor of the observation image. One bank attains them all.
The algorithm uses integer presentations, handles arbitrary target families
and requires no prime factorisation. The [worked examples](WHY_PEEL_ANALYSIS.md)
explain why counting kernel elements, reading off coordinates and counting
Walsh modes each miss something.

The question grew out of the quadratic correction in
[JENW1N/signed-ray-class-fields-lean, SignedRay.Transfer](https://github.com/JENW1N/signed-ray-class-fields-lean/blob/59e7c7ed8c97abba452c1425e6dbe2067176db65/SignedRay/Transfer.lean#L71-L91).
That proof uses the full square quotient under a descent hypothesis. Here
the finite map is given and the observation budget is the unknown. This
study supplies no arithmetic descent hypothesis, field construction or
formal replay of the source. The [binary jet comparison](THEOREMS.md#6-what-the-binary-jets-share)
concerns the integral cokernel in [the earlier study](https://github.com/Foundation-0/math0/pull/154).

## Replay

Use Python 3.10 or newer in this directory. The standard library suffices.

```sh
sha256sum -c SHA256SUMS
python3 -I -B verify_parity_snf.py
python3 -I -O -B verify_parity_snf.py
python3 -I -B -W error verify_parity_snf.py
```

The default run recomputes the results and checks both files byte for byte.
Use `--emit` only when deliberately regenerating [CERT.json](CERT.json)
and the two-entry manifest. Its trace digest covers the ordered inputs
and full presentation outputs. Representative cases include lifts of the
Smith generators, a working bank or a collision, and the layers used.

For a single example, `presentation((2,2,3), (2,), ((1,1,0),), 36, 6, 6)`
uses cyclic orders of $A,B$, matrix rows, $n$, target order bound $d$ in
the sense of divisibility, and observation cap $r$. A seventh argument can
supply a nonempty list of target numerator rows modulo $d$. Returned rows
are numerators modulo $r$. Here a single row of order six suffices while
every single coordinate fails.

## What was exhausted

| Check | Count |
|---|---:|
| Map and parameter cases | 8,667 |
| Distinct maps | 7,668 |
| Distinct maps with a non-coordinate kernel in at least one case | 5,673 |
| Cases with such a kernel | 6,178 |
| Impossible cases, including 351 non-coordinate | 654 |
| Target characters counted across cases | 340,020 |
| Distinct span states counted by case and depth | 29,344 |
| Ternary spectra on eight labels | 6,561 |
| Restricted translation checks | 104,976 |
| Rejected mutations | 15 |

[The verifier](verify_parity_snf.py) lists the full grid in `cases()`.
It includes every map for the listed rectangular blocks, 96 selected-family
cases and 1,600 maps on $C_5^3$ obtained from integral shears of the source
and invertible output changes. The sweep reaches source rank four, primes
2, 3 and 5 and moduli including 6, 12, 16 and 24. A kernel counts as
non-coordinate exactly when it is smaller than the product of its projections
in the displayed cyclic basis. The sweep counts a map once per distinct
triple of source, codomain and matrix in the distinct-map rows.

The integer path computes Smith forms. Independently the dual path enumerates
all characters by testing their possible generator values, generates every
upper pullback and searches spans of correction rows by increasing depth.
Two rows differing by an upper pullback yield the same extensions of any
current span. Keeping the cheaper one preserves both optima. At fixed depth
the same holds for equal spans. Redundant rows and extensions of an already
successful bank cannot improve either objective. This exhausts the search
for both minima without using the predicted width, subgroup test or Smith
code. A third calculation enumerates points and cosets, checks the lifted
generators and compares torsion counts for the individual layers. The
finite grid tests the implementation. The universal statements are proved
separately.

[Further questions and rejection tests](FUTURE_BACK_UNLOCKS.md) include
the cost of requiring a single bank to work for several upper maps.
