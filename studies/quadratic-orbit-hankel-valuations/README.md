# Exact $p$-adic Valuations and Non-Singularity of $3 \times 3$ Quadratic-Orbit Hankel Minors

Fix nonzero integers $q, v$ and iterate the quadratic map $u_0 = v$, $u_{n+1} = q u_n (1 + u_n)$. For arbitrary strictly increasing index triples $I = (i, j, k)$ and $J = (r, s, t)$ ($0 \le i < j < k$, $0 \le r < s < t$), define the $3 \times 3$ Hankel minor and weighted index sum

$$D = \det(u_{\alpha + \beta})_{\alpha \in I,\, \beta \in J}, \qquad E = 3i + 2j + k + 3r + 2s + t.$$

For every common divisor $d \mid \gcd(q, v)$, there exists an integer $m$ such that

$$D = q^E v^6 (d m - 2).$$

Three structural consequences follow immediately:

1. **Universal non-singularity:** whenever $\gcd(q, v) > 2$, $d m - 2 \ne 0$, so every $3 \times 3$ Hankel minor of the orbit is nonzero.
2. **Exact weighted-index $p$-adic valuation law:** for every odd prime $p \mid \gcd(q, v)$, and also for $p = 2$ whenever $4 \mid \gcd(q, v)$,
   $$\nu_p(D) = E\,\nu_p(q) + 6\,\nu_p(v) + \nu_p(2).$$
3. **Sharpness of the dyadic condition and Chebyshev specialisation:** the condition $4 \mid \gcd(q, v)$ cannot be weakened to $2 \mid \gcd(q, v)$, as witnessed at $(q, v) = (6, 2)$ and $I = J = (0, 1, 2)$ where $\nu_2(D) = 19$ rather than $15$. At $q = 4$, the orbit conjugates directly to the Chebyshev doubling orbit $1 + 2 u_n = T_{2^n}(1 + 2v)$.

## Proof architecture (`QuadraticOrbitHankel.lean`)

The formalisation is self-contained in Pure-`Init` Lean 4.36.0 (`import Init` only, zero Mathlib) and proves 19 public theorems:

- **Formal polynomial jet expansion and divided-difference extraction (`diff`, `block`, `rows`, `extractQ`, `factor`):** Iterating along arbitrary step-multiplier lists $l = q a :: s$ and $m = q b :: t$ expresses the $3 \times 3$ determinant as $l.\mathrm{prod}^3 \cdot m.\mathrm{prod} \cdot x y z (y - x)(z - x)(z - y) \cdot (2 + x + y + z + q w(z))$ identically over $\mathbb{Z}$, with the constant $2$ arising as the exact divided difference of $(t, t(1 + t)^2) = (t, t + 2t^2 + t^3)$.
- **Unit-congruence propagation and exact factorisation (`walk`, `prodQ`, `R.mul`, `term`, `gap`, `hankel`):** For $q = da$, $v = db$, every orbit term satisfies $u_n \equiv q^n v \pmod{d q^n v}$ and every orbit gap satisfies $u_j - u_i \equiv -q^i v \pmod{d q^i v}$; multiplying the six unit congruences with $2 + x + y + z + q w(z) \equiv 2 \pmod d$ yields $D = q^E v^6 (d m - 2)$.
- **Non-singularity, exact $p$-adic valuations, dyadic sharpness, and Chebyshev conjugation (`hankel_ne_zero`, `isPrimeInt_two`, `exactPow_mul`, `exactPow_pow`, `hankel_odd_prime_val`, `hankel_dyadic_val`, `dyadic_sharpness_witness`, `chebyshev_orbit`):** Derives universal non-singularity for $|d| > 2$, exact valuation laws for all odd common primes and for $p = 2$ under $4 \mid \gcd(q, v)$, the exact $\nu_2(D) = 19$ witness at $(6, 2)$, and $1 + 2 u_n = T_{2^n}(1 + 2v)$ at $q = 4$.

## Verification

- **Lean 4.36.0 kernel replay:**
  ```bash
  lean -DwarningAsError=true -o QuadraticOrbitHankel.olean QuadraticOrbitHankel.lean
  LEAN_PATH=. leanchecker -v QuadraticOrbitHankel
  LEAN_PATH=. leanchecker --fresh QuadraticOrbitHankel
  LEAN_PATH=. lean -DwarningAsError=true CheckAxioms.lean
  ```
  All 19 public theorems depend solely on a subset of `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`.
- **Exact integer Python oracle (`verify_hankel_padic.py`):** Uses exact Python integer arithmetic exclusively (zero floating-point operations, zero `assert` statements), checking 4,800 congruences across 12 parameter pairs $(q, v)$ and all $\binom{6}{3}^2 = 400$ index pairs $(I, J)$, 4,400 exact prime-power valuations across $p \in \{2, 3, 5, 7\}$, the $(6, 2)$ dyadic jump $\nu_2 = 19$, and 12 rejected weight mutations. Outputs are byte-identical across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.

## Scope and open questions

The theorem establishes the exact factorisation for order-$3$ minors of $u_{n+1} = q u_n (1 + u_n)$. Extending the divided-difference jet analysis to higher-order $n \times n$ Hankel minors ($n \ge 4$, where new small-prime obstructions appear in the leading constant) and to general polynomial recurrences $u_{n+1} = q u_n (1 + P(u_n))$ remains open. Publication priority has not been independently verified.
