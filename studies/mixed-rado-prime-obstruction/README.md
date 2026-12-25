# Prime-endpoint obstruction for mixed linear–reciprocal Rado numbers

Eventual equality $F(k, \ell) = k\ell + k - 1$ for mixed linear–reciprocal Rado numbers with repetitions permitted fails already for fixed $k = 4$. Write $F(k, \ell)$ for the least positive integer $n$ such that every 2-colouring of $\{1, \dots, n\}$ contains either a red solution to
$$x_1 + \dots + x_k = y$$
or a blue solution to
$$\frac{1}{x_1} + \dots + \frac{1}{x_\ell} = \frac{1}{y},$$
with repeated variables allowed. Whenever $\ell \ge 13$ is odd and $p = 4\ell + 3$ is prime, the exact threshold jumps to the upper endpoint:
$$F(4, \ell) = 4\ell + 4.$$

Because $\ell = 2t + 1$ puts $p = 4\ell + 3 = 8t + 7 \equiv 7 \pmod 8$, and infinitely many primes lie in the residue class $7 \pmod 8$, the jump $F(4, \ell) = 4\ell + 4$ occurs infinitely often.

## Why the prime endpoint blocks $4\ell + 3$ and closes at $4\ell + 4$

1. **Lower bound via the prime-denominator obstruction (`lower`, `clearP`, `sizeB`).** Put $p = 4\ell + 3$ (prime, $\ell \ge 13$) and partition $[1, p]$ into
   $$R = [1, 3] \cup [4\ell, 4\ell + 2], \qquad B = [4, 4\ell - 1] \cup \{p\}.$$
   No red 4-term sum lands in $R$: four elements from $[1, 3]$ sum into $[4, 12]$, which stays below $4\ell \ge 52$, while any 4-term sum containing an element at least $4\ell$ is at least $4\ell + 3 > 4\ell + 2$.

   For a hypothetical blue reciprocal solution $\sum_{i=1}^\ell 1/x_i = 1/y$ in $B$, every denominator satisfies $x_i \le p$, giving $y\ell \le p = 4\ell + 3$. Since $y \ge 4$ and $\ell \ge 13$, $y = 4$ is forced. Write $c_p$ for the number of indices with $x_i = p$ and $d = \prod_{x_i < p} x_i$. Because $p$ is prime, $\gcd(p, 4d) = 1$, so clearing denominators in $\sum_{i=1}^\ell 1/x_i = 1/4$ yields $p \mid 4 d c_p$ and hence $p \mid c_p$. As $0 \le c_p \le \ell < p$, this forces $c_p = 0$: the endpoint $p$ cannot participate at all. Every remaining denominator lies in $[4, 4\ell - 1]$, contradicting $\sum_{i=1}^\ell 1/x_i \ge \ell/(4\ell - 1) > 1/4$.

   When $p = 4\ell + 3$ is composite, that obstruction can vanish cleanly: whenever $7 \mid p$ (for instance $\ell = 14j + 1$), putting $a = 3(\ell - 1)/7$ yields the valid blue solution
   $$\frac{a}{4\ell - 4} + \frac{\ell - a}{4\ell + 3} = \frac{3}{28} + \frac{1}{7} = \frac{1}{4}.$$

2. **Matching upper bound at $4\ell + 4$ (`force`, `upper`).** For every odd $\ell \ge 13$ — whether $4\ell + 3$ is prime or not — the two-denominator identity
   $$\frac{(\ell - 1)/2}{4\ell - 4} + \frac{(\ell + 1)/2}{4\ell + 4} = \frac{1}{8} + \frac{1}{8} = \frac{1}{4}$$
   joins a finite 21-vertex forcing system of linear 4-sums and reciprocal $\ell$-sums whose combined hypergraph admits no 2-colouring on $[1, 4\ell + 4]$. Together with the prime-endpoint lower bound this establishes `exact4`: $F(4, \ell) = 4\ell + 4$.

3. **Infinitude of prime endpoints $p \equiv 7 \pmod 8$.** Given any finite set $S$ of primes congruent to $7 \pmod 8$, set $P = 2 \prod_{q \in S} q$ and $N = 2P^2 - 1 \equiv 7 \pmod 8$. Every odd prime divisor $q \mid N$ satisfies $2P^2 \equiv 1 \pmod q$, so $2$ is a quadratic residue modulo $q$ and therefore $q \equiv \pm 1 \pmod 8$. Since $N \equiv -1 \pmod 8$, at least one prime divisor $q \mid N$ satisfies $q \equiv 7 \pmod 8$; as $q \nmid P$, $q \notin S$. For $q \ge 55$, $\ell = (q - 3)/4 \ge 13$ is odd and satisfies $4\ell + 3 = q \in \mathbb{P}$.

## Scope and priority

The Lean 4.36.0 module formalises the exact threshold `exact4` (`upper` and `lower`) directly from `Init` alone; the elementary infinitude argument for primes $p \equiv 7 \pmod 8$ is given above. This obstruction was derived independently; worldwide publication priority remains unconfirmed.

## Verification

- **Lean 4.36.0 (`MixedRadoPrimeObstruction.lean`):** standalone `import Init` proof compiled with `-DwarningAsError=true` and replayed with both `leanchecker -v` and `leanchecker --fresh`. All 9 public theorems (`unit`, `bound`, `clearP`, `sizeB`, `lower`, `reps`, `force`, `upper`, `exact4`) depend strictly on `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, `admit`, custom axioms, `native_decide`, or `unsafe`.
- **Exact rational Python oracle (`verify_mixed_rado_prime_obstruction.py`):** zero `assert` nodes and zero floating-point literals or calls (all divisions use exact `fractions.Fraction` arithmetic); byte-identical output across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`:
  - all 47 odd prime-endpoint cases in $\ell \in [13, 312]$ (`18`, `14`, and `15` across the three blocks `[13, 112]`, `[113, 212]`, `[213, 312]`) verified for both the avoiding colouring on $[1, 4\ell + 3]$ and DPLL unsatisfiability of the forcing hypergraph on $[1, 4\ell + 4]$,
  - 30 composite negative controls ($\ell = 14j + 1$, $7 \mid 4\ell + 3$, 10 per block) verified to break the colouring explicitly via $\frac{3(\ell - 1)/7}{4\ell - 4} + \frac{(4\ell + 3)/7}{4\ell + 3} = \frac{1}{4}$.

## Reproducing

The study root pins `lean-toolchain` to `leanprover/lean4:v4.36.0` (elan selects it automatically); `axioms_audit.txt` is the output of `lean -DwarningAsError=true CheckAxioms.lean` under that toolchain.

```bash
lean -DwarningAsError=true -o MixedRadoPrimeObstruction.olean MixedRadoPrimeObstruction.lean
LEAN_PATH=. leanchecker -v MixedRadoPrimeObstruction
LEAN_PATH=. leanchecker --fresh MixedRadoPrimeObstruction
python3 -I -B verify_mixed_rado_prime_obstruction.py
python3 -I -O -B verify_mixed_rado_prime_obstruction.py
python3 -I -B -W error verify_mixed_rado_prime_obstruction.py
LEAN_PATH=. lean -DwarningAsError=true CheckAxioms.lean   # reproduces axioms_audit.txt
sha256sum -c SHA256SUMS
```
