# Kernel-Verified Settlement of Four Open Erdős Problems via Uniform Superelliptic Bounds and Many-Term `abc`

This study formalises and verifies four open Erdős problems in Lean `v4.36.0` (34 public theorems across five modules, compiled under `-DwarningAsError=true`, replayed independently by `leanchecker -v`, with all axioms restricted to `[propext, Classical.choice, Quot.sound]`), accompanied by a zero-float, zero-assert exact-rational Python oracle (`oracle_erdos_open.py`) and headliner metadata (`HEADLINER_ENTRIES.json`).

## Results

### 1. Uniform Superelliptic Bounds and Disproof of Erdős Problem #782 (Parts I & II)

- **Modules:** `UniformHyperelliptic.lean`, `Erdos782.lean`
- **General theorem (`PostAbcErdos.uniform_superelliptic_encard_le`):** For every number field $K$, integer $N$, and squarefree polynomial $f \in K[X]$ satisfying the genus-$\ge 2$ condition $2N < (N - 1)\deg f$,
  $$\#\{(x, y) \in K^2 : y^N = f(x)\} \le \operatorname{ack}\!\left(9,\; \max(\max(N, \deg f),\, \max(2, [K:\mathbb{Q}])) + 1\right).$$
  Specialising to $K = \mathbb{Q}$, $N = 2$, and $\deg f = 5$ gives `PostAbcErdos.uniform_hyperelliptic_five_encard_le`: every squarefree quintic hyperelliptic curve $y^2 = f(x)$ has at most $\operatorname{ack}(9, 6)$ rational points.
- **Unconditional disproof of both open parts of Erdős #782:** Matching `FormalConjectures/ErdosProblems/782.lean` verbatim, pigeonholing differences in a diameter-$C$ quasi-progression or signed partial sums of nonzero Hilbert cube generators produces five strictly increasing integer shifts whose translates are simultaneously squares. This yields explicit uniform bounds on quasi-progression length ($k \le \operatorname{ack}(9, 6)(C + 1)^4 + 4$, `not_erdos_782_parts_i`) and Hilbert cube dimension ($d \le 2\operatorname{ack}(9, 6) + 7$, `not_erdos_782_parts_ii`).
- **Sharpness controls:** Verifies the 3-term arithmetic progression $\{1, 25, 49\}$ ($C = 0$), the 4-term diameter-4 quasi-progression $\{1, 4, 9, 16\}$, the 2-dimensional cube $0 + \{0, 9\} + \{0, 16\}$, and the 3-dimensional cube $4 + \{0, 4485\} + \{0, 7392\} + \{0, 20160\}$ whose eight vertices are $2^2, 67^2, 86^2, 109^2, 142^2, 157^2, 166^2, 179^2$.

### 2. Unconditional Settlement of Erdős Problem #373

- **Module:** `Erdos373.lean`
- **Main theorem (`Erdos373.erdos_373`):** Matches `FormalConjectures/ErdosProblems/373.lean` verbatim: the set of pairs $(n, (a_1, \dots, a_k))$ with $n! = a_1! a_2! \cdots a_k!$, $n - 1 > a_1 \ge a_2 \ge \dots \ge a_k \ge 2$, is finite.
- **Method:** Bertrand's postulate gives $a_1 > n/2$; a 2-adic Legendre valuation bootstrap paired with the elementary Stirling upper bound $m!\,7^m \le 3(3m)^m$ ($m \ge 5$) forces $a_2 \le 1.56 \log n$ for all large $n$. Gaps $n - a_1 \le 4$ are killed by `abc` on $(n - 1) + 1 = n$, whilst gaps $n - a_1 \ge 5$ bypass the Prime Number Theorem entirely via the Prouhet-Tarry-Escott cubic identity
  $$m(m + 3)^2 + 4 = (m + 1)^2(m + 4) \qquad (m = n - 4),$$
  whose prime support lies inside $\{p \le a_2\}$.
- **Sharpness controls:** Certifies all four classical solutions $(9, [7,3,3,2])$, $(10, [7,6])$, $(10, [7,5,3])$, $(16, [14,5,2])$ and proves that relaxing $a_1 < n - 1$ to $a_1 \le n - 1$ admits the infinite trivial family $(k!, [k! - 1, k])$.

### 3. Finiteness Frontiers for Erdős Problem #939

- **Module:** `Erdos939.lean`
- **Unconditional $r = 4$ settlement (`erdos_939_four_finite`):** `(Erdos939Sums 4).Finite` — only finitely many coprime pairs of positive 4-powerful numbers have a 4-powerful sum.
- **Generic finiteness for all $r \ge 4$, including open $r = 5$ (`erdos_939_generic_finite`, `erdos_939_five_generic_finite`):** Deploying the direct Jacobian many-term `abc` inequality with slope $2r / (2r - 1)$ yields radical exponent $(2r - 2)/(2r - 1) < 1$ (giving $8/9 < 1$ at $r = 5$, where classical many-term `abc` with exponent $\binom{3}{2} = 3$ stalls at $12/5 > 1$), proving finiteness outside the explicit bounded-size polynomial locus `HasRelationOfSize E` for all $E \ge \operatorname{inequalityConstant}(r - 2, 2r)$.
- **Sharp boundary controls:** Certifies Cambie's $r = 5$ solution $\{2^8 3^{10} 5^7, 2^{12} 23^6, 11^5 13^5\}$ (sum $3^7 61^5$), Nitaj's $r = 3$ coprime cube triple $2^3 3^5 73^3 + 271^3 = 919^3$, and an infinite prime-indexed family in `Erdos939Sums 6` ($q > 60$ prime) from $(q^6 + 30^6)^6 = (q^6 - 30^6)^6 + 12 q^{30} 30^6 + 40 q^{18} 30^{18} + 12 q^6 30^{30}$. Every member of this $r = 6$ family satisfies the explicit size-7 quadratic relation $100 X_0 X_2 - 9 X_1^2 = 0$ (`erdos_939_six_family_has_relation_size_7`), confirming that relation exclusion is strictly necessary at $r = 6$.

### 4. Canonical Closure of Erdős Problem #52 and Integer Expansion Upgrades

- **Module:** `Erdos52.lean`
- **Canonical closure (`erdos_52`, `erdos_52_iterated_int`):** Closes the verbatim statement from `FormalConjectures/ErdosProblems/52.lean` (including the empty-set boundary $A = \emptyset$ and $0 < \varepsilon < 1$) by bridging `Theorems.erdos_szemeredi` from `lsernau/abc-lean`.
- **Uniform integer upgrades:** Lifts the rational iterated shifted-product and bivariate polynomial expansion engines to `Finset ℤ`:
  - `erdos_52_iterated_shifted_int`: for every $h \ge 2$ and $0 < \varepsilon < h$, $\max(|A^h|, |(A + t)^h|) \ge C|A|^{h - \varepsilon}$ uniformly in nonzero integer shifts $t \ne 0$ and finite sets $A \subset \mathbb{Z}$.
  - `erdos_52_polynomial_image_int`: for integer polynomials $g, h \in \mathbb{Z}[X]$ with $g \ne 0$, $\deg g \le r$, and $1 \le \deg h \le f$, $\max(|A \cdot A|, |\{g(y)a + h(y) : a, y \in A\}|) \ge C|A|^{2 - \varepsilon}$ uniformly in the coefficients and $A$.
- **Sharpness controls:** Arithmetic progressions $\{1, \dots, N\}$ give $|A + A| \le 2N - 1$; geometric progressions $\{2^i : 0 \le i < M\}$ give $|A^h| \le h(M - 1) + 1$ and certify that the nonzero-shift hypothesis $t \ne 0$ cannot be dropped.

## Reproduction

- **Exact-ℚ Python oracle:**
  ```bash
  python3 -I -B oracle_erdos_open.py
  python3 -I -O -B oracle_erdos_open.py
  python3 -I -B -W error oracle_erdos_open.py
  ```
- **Lean `v4.36.0` verification:** Compile the five modules against `lsernau/abc-lean` (commit `6b1a33c1`) and the shifted-product / generic many-term `abc` modules using `lean -DwarningAsError=true` and replay all five `.olean` files with `leanchecker -v`.
