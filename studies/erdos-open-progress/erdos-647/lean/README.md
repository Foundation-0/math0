# Kernel-checked necessary conditions for Erdős problem 647

[Obstruction647.lean](Obstruction647.lean) uses Lean 4.37.1 and its Init library. The general existence question remains open.

Run `timeout -k 5 420 bash verify.sh` here. [build.log](build.log) records the Lean version, theorem dependencies, build and replay. Each command has an individual timeout. The file uses ordinary kernel reduction for the finite arithmetic. The dependencies of the audited theorems are contained in `propext`, `Classical.choice`, and `Quot.sound`.

## Statements and proofs

All variables are natural numbers. The predicate `Erdos647.Barrier n` means every positive integer `m < n` satisfies `m + tau m ≤ n + 2`. The function `tau` counts the entries of the list obtained by filtering the distinct integers from zero through `m` for positive divisors of `m`. The predicate `Prime q` says that `q > 1` and every factorization `q = d e` has a unit factor.

* `wheel` proves the known reduction that every barrier above 24 is divisible by 360360. If `m = d q` with `q > d`, the divisors of `d` and the same divisors scaled by `q` are disjoint, so `tau m ≥ 2 tau d`. The proof lifts divisibility through 2, 4, 12, 24, 72, 360, 2520, 27720, 360360. Each excluded residue comes with a shift and divisor. Each small exception to a strict size comparison is handled separately.
* `triple_bound` proves that `tau (k q) ≥ 3 tau k` whenever `k > 0`, `q = d e` with both factors above one, and `k,q` are coprime. It uses the disjoint multiples of the divisors of `k` by 1, `d`, and `q`. In `forced_prime`, coprimality follows from `k | (q+1)^2`.
* `six_primes` proves primality of `n/k - 1` for every barrier above 24 and every `k` in `Shifts = [1,2,3,4,6,12]`. Here `6 | n/k` and `k | 36`. For `k > 1` the triple bound would exceed `k+2`. For `k = 1`, the number `n−1` is 2 modulo 3, hence nonsquare. A factorization into nonunits would supply four distinct divisors.
* Under the same hypotheses `no_scaled_power` excludes `n = k a^t` with `t ≥ 2`. The base must be at least three because `6 | n/k`. The theorem `no_scaled_difference` excludes `n = k (a^t − b^t + 1)` when `a ≥ b+2` and `t ≥ 2`, by the proper divisor `a−b`. The theorem `no_scaled_difference_ge_three` allows every `a > b` when `t ≥ 3`. For consecutive bases, odd powers preserve the bases modulo 3. Their difference would be 1 instead of 2 modulo 3. For even exponents at least four, squaring the bases supplies a gap of at least three if `b ≥ 1`. The pair `(1,0)` is immediate.
* `tower_bound` and `no_tower` allow **arbitrary positive shifts** `k`. Suppose `a−b > k` and put `D_i = a^(3^i) − b^(3^i)`. Then `tau(k D_r) ≥ 2^(r+1) tau(k)`. Consequently `n = k (D_r+1)` cannot be a barrier if the lower bound exceeds `k+2`. Indeed `k D_i | k D_(i+1)` and `(k D_i)^2 < k D_(i+1)`. For the inequality write `x = a^(3^i)` and `y = b^(3^i)`. Then `x³−y³ ≥ (x−y)x² > k(x−y)²` since `x−y > k`. The bound follows by doubling at each stage, beginning with `k² < k D_0`. The substitution `a = A^s, b = B^s` also gives exponents `s·3^r` whenever `A^s−B^s > k`.

Existence of an appropriate shift and chain for every large integer has not been proved.
