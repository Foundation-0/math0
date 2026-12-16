# Proposed study: modular rank defects of lattices via Smith normal form

**Status: proposal only, nothing proved here.** This note records one
concrete theorem candidate that connects the rational abc proof with the
squarefree-module material already in this repository. The finite identity
below was checked numerically during the drafting, but no proof has been
written or checked.

## Question

In a lattice `Λ` of rank `d`, how does the rank modulo a prime `q` of a
matrix `M` drop? Equivalently, when does `M` become singular modulo `q`?

## The abc side

The rational abc proof (Alpöge–Anonymous–Claude, reading edition
`1337isnot1337/alpoge-lean-deobfuscated`) has a prime-selection step whose
arithmetic input requires the prime to avoid every factor value. The
mechanism is visible in `RationalAbc/Elimination/IdealPowerDescent.lean` and
`RationalAbc/Elimination/DeterminantPower.lean`: a determinant that is
nonzero over the integers may vanish modulo a prime `p`, and the proof pays
for this by avoiding the divisors. The same pattern appears in
`RationalAbc/UniformTransfer.lean` with `extendedModulus = M · ∏ eval u`.

## The math0 side

`lean/Math0/Frontier/OEIS/A083020.lean` refutes Hilliard's squarefree
conjecture for `3^(3^18) + 2` by exhibiting a repeated prime factor `31^2`,
and `lean/Math0/Frontier/OEIS/A209802.lean` controls the exponential
Möbius function on squarefree numbers. Both are exact finite computations
about prime exponents of a single integer. Neither treats a family of
integers or a matrix.

## The candidate theorem

Let `Λ = ℤ^d` and `M ∈ Λ^(d×d)` nonzero, with Smith normal form
`diag(s_1, …, s_d)`, `s_i ∣ s_{i+1}`. Then:

1. `∏ s_i = |det M|`;
2. for a prime `q`, `rank_{𝔽_q}(M) = #{i : q ∤ s_i}`;
3. in particular `rank_{𝔽_q}(M) < d` if and only if `q ∣ s_d`, and
   `rank_{𝔽_q}(M) = d − 1` if and only if `q ∣ s_d` and `q ∤ s_{d−1}`.

In the abc setting `det M` is the nonzero product the proof needs to keep
away from `q`, and clause 3 says exactly which primes make a cut collapse.
For `d = 1` and `M = (N)` the single invariant factor is `s_1 = |N|`, so
the rank mod `q` drops to 0 exactly when `q ∣ N`. For squarefree `N` this is
the behaviour used in A083020.

## Numerical probe (not a proof)

[`snf_probe.py`](snf_probe.py) (pure stdlib, exact integers) computes the
SNF invariant factors as quotients of gcds of `k × k` minors and the rank
mod `q` by Gaussian elimination over `𝔽_q`. It covers all 2400 nonzero 2×2
matrices with entries in `[−3, 3]` and 2000 seeded random 3×3 matrices with
entries in `[−6, 6]`. For `q = 2, 3, 5, 7` the rank mod `q` always equals
`#{i : q ∤ s_i}`, and `∏ s_i = |det|` holds whenever `det ≠ 0`. Run
`python3 snf_probe.py`; it prints `matrices=4400 primes=4 mismatches=0`.
PR #154 studies the Smith factors of binary certificates and is the closest
related work in this repository. This is evidence only. It is not part of the repository
audit and must not be cited as a checked result.

## Why it matters to abc (informal)

The determinant-power argument extracts an element of a power of a
derivative ideal from a nonzero determinant; a prime dividing that
determinant can make the reduction degenerate. The SNF description says the
degeneration is controlled by the largest invariant factor, so the set of
bad primes is exactly the set of prime divisors of `s_d`. This is a cleaner
statement than "avoid the determinant".

## What would have to be done to land it in math0

1. Write a frozen statement `Math0.Statements.Lattices.SmithRankDefect`
   (the three clauses above), review it for fidelity, and commit it before
   any proof.
2. Prove it in `lean/Math0/…` against Mathlib's Smith normal form API if
   present, or state the SNF by its defining divisibility properties and
   prove the rank formula directly over a PID.
3. Add a zero-float exact certificate under `results/` with a report, and
   run the audit (`#math0_settles`).
4. For the abc connection, add a pointer (not a dependency) in the reading
   edition, since it explains the prime-avoidance step without using it.

The proof obligation is small enough for a single agent pass. The
interesting part is the statement design: rank over `𝔽_q` versus exact
invariant factors is exactly the kind of "is the formal statement what the
mathematics says" question that this repository treats as a first-class
review step.
