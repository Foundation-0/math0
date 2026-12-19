# Sharp dyadic valuation law for mixed differences of reversed Laguerre polynomials

For integers $a \ge 0$ and $b$, write $b^{\underline j}$ for the falling factorial and define the reversed Laguerre polynomial
$$
R_{a,b}(z)=\sum_{j=0}^{a}\binom{a}{j}b^{\underline j}z^j
=a!\,z^a L_a^{(b-a)}(-1/z).
$$
For an arbitrary integer step sequence $H=(h_1,\ldots,h_r)$, let $\Delta_h f(x)=f(x+h)-f(x)$,
$B=\Delta_{h_1}\cdots\Delta_{h_r}[x\mapsto R_{a,b}(2x)]$, and $S=\sum_i h_i$.
Set $U=(a-r-1)(b-r-1)$ and
$n=v_2\!\left(2^{r+1}a^{\underline{r+1}}b^{\underline{r+1}}\prod_i h_i\right)$,
assuming the product is nonzero.

## Main theorem

For every $x,t\in\mathbb Z$ and $k\ge 0$,
$$
B(x+2^k t)-B(x)\equiv 2^{n+k}t\bigl(1+U(2^k t+S)\bigr)\pmod{2^{n+k+1}}.
$$
Consequently, $v_2\bigl(B(x+d)-B(x)\bigr)=n+v_2(d)$ for every $x$ and every nonzero $d$ if and only if $U$ is even. When $U$ is odd, every $x$ fails at $d=1$ if $S$ is even and at $d=2$ otherwise.

For even $U$, each target $y\equiv B(0)\pmod{2^n}$ admits exactly one solution class modulo $2^k$ to $B(x)\equiv y\pmod{2^{n+k}}$, and `lift` computes its compatible digits. For odd $U$ with even $S$, both parity branches $B(c+2x)$ lift uniquely at scale $n+1$ onto the same target ball.

## Formalisation

`LaguerreDyadicLaw.lean` is a standalone Lean 4.36.0 development using only `Init`. It contains no Mathlib imports, no `sorry`, no custom axioms, no `native_decide` and no `partial` definitions. The public results are `rook`, `der`, `lin`, `tay`, `dtay`, `dd`, `half`, `den`, `move`, `jet`, `even`, `P.add`, `P.mod`, `term`, `mixed`, `peel`, `slope`, `sharp`, `branch` and `hensel`.

The proof uses Pascal's identity (`rook`), the derivative identity $R'_{a,b}=abR_{a-1,b-1}$ (`der`), Taylor expansion in falling-factorial form (`tay`, `dtay`), and a dyadic denominator-clearing lemma (`half`, `den`) for the coefficients of the step expansion. The definition `P m z r` clears an odd denominator in the congruence $z/m\equiv r\pmod 2$. Induction on the steps removes a new scale; Taylor order $j+1$ contributes $2^j/(j+1)!$, which is $2$-adic integral, and for $j\ge 2$ the remaining falling factorials contain consecutive integers. Only orders one and two survive, producing the step sum and the factor $U$. The theorems `slope` and `sharp` extract the exact valuation law and its parity dichotomy; `branch` and `hensel` formalise the unique lifting on target balls.

## Exact Python verification

`verify_laguerre_dyadic_law.py` uses exact integer arithmetic throughout, with no floating-point operations and no `assert` statements. It evaluates the finite-difference polynomial on an integer grid, checks the congruence and valuation condition across many parameter choices, tests the odd-$U$ failure cases, and replays the digit-by-digit `lift` against direct congruence tests. It prints `OK`. The output is byte-identical across standard, optimised and warnings-as-errors interpreter modes.

## Verification status

The Lean development compiles under Lean 4.36.0 with `-DwarningAsError=true` and exit status 0. Every public theorem depends only on a subset of `[propext, Classical.choice, Quot.sound]`, and both `leanchecker -v` and `leanchecker --fresh` exit 0. The Python script passes its three-run exact-arithmetic cross-check.

Targeted literature searches found no matching result. Publication priority remains unverified, and the work has not been peer reviewed.
