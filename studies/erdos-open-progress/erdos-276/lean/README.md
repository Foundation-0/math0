# Lean files for Erdős #276

Lean 4.33.1 (`lean-toolchain`) with Mathlib v4.33.1 (`lakefile.toml`, `lake-manifest.json`). From this directory:

```sh
lake exe cache get
lake build
lake env leanchecker --fresh Projection
lake env leanchecker --fresh Selection
lake env leanchecker --fresh Erdos276
```

Each file ends with `#print axioms` for its main declarations; [build.log](build.log) records them, and [checker.log](checker.log) records the fresh kernel replays. Every listed declaration depends only on `propext`, `Classical.choice` and `Quot.sound` (or a subset).

**Projection.lean**, namespace `Projection`:

* `rank_spec` gives the rank criterion for every positive modulus; `one_root` gives uniqueness of a root below the rank for a prime and a coprime seed pair.
* `projection`: for any positive modulus m and every j coprime to Q, some n coprime to Q satisfies, simultaneously for all primes p dividing m, p ∣ aₙ if and only if `Hits a Q p j`. A hit requires a root r below z(p), gcd(z(p),r) coprime to Q, e = z(p)/gcd(z(p),r) dividing some power of Q, and j ≡ r modulo e.
* `necessary_finset` projects a finite prime cover of any tail onto the units, assuming every prime in the initial term has rank sharing a factor with Q. `yes_of_avoidance` proves the target conditionally for a coprime all-composite sequence with this property that escapes every finite projected cover.
* `lift_count`: if the projected classes with e dividing qᵈ miss t unit residues modulo qᵈ (q prime, d ≥ 1), a tail cover contains at least tq primes of rank divisible by qᵈ⁺¹. `square_count` deduces the bound (q − 1 − |B|)q for ranks divisible by q² when B contains all first-level primes (truncated subtraction).

**Selection.lean** imports `Projection`. `hit_rigidity` shows that a projected hit at a surviving unit j forces all actual zeros for that prime into j modulo qᵈ. `selection` chooses one term for every member of a finite set of surviving units modulo qᵈ, in any positive tail; distinct members give pairwise coprime terms, each avoiding a prescribed finite set Z of primes.

**Erdos276.lean**, from the earlier investigation, namespace `Erdos276`: `fib_dvd_iff_rank`, `zero_class` (zeros of a Lucas sequence modulo p form one residue class), the square-seed identities `square_seed` and `ismailescu_son`, `two_sq_obstruction`, `anchor_yes`, and `yes_of_finite_fib_primes` (equivalently, a negative answer implies infinitely many Fibonacci primes).

The numerical instance, the first-level sieve estimate, the algebraic factorization theorems and the quantitative constants are outside these files. Nothing here proves the existence of a seed escaping all finite prime covers.
