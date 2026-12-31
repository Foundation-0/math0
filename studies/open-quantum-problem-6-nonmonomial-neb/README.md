# Open Quantum Problem 6: a non-monomial nice error basis in dimension 30

This study gives a machine-checked negative answer to Open Quantum Problem 6. It builds 900 unitary 30 x 30 matrices, indexed by a group of order 900, proves they form a nice error basis, and proves no unitary change of basis turns them into monomial matrices. Every shift-and-multiply basis is monomial, so the shift-and-multiply question is answered negatively too.

## Scope: three independent pieces

| Piece | Tool | Role |
| --- | --- | --- |
| `lean/` | Lean 4.37.1, pure `Init`, no Mathlib | Main result: nine theorems |
| `bridge_mathlib/` | Lean with Mathlib | Supplementary bridge for the two literal complex-number statements of the upstream problem file |
| `verify_nonmonomial_neb.py` | Python 3 standard library only | Independent exact recomputation of every claim |

The main development imports only `Init`. It contains no `sorry`, no `axiom`, no `native_decide`, no `unsafe` and no `partial`. Finite checks use `decide +kernel`, which is plain kernel reduction and adds no axiom.

The general theorems are stated over any commutative ring with involution in which a sum of norms vanishing forces each term to vanish. That is weaker than the usual positive-definite Hermitian setting, so the results are more general than requested. Both conclusions are also proved over the explicit ring `Q(i)(omega)(zeta_5)` with no hypotheses.

## The construction

The index group is `G = (F_2^2 ⋊ C_3) × (F_5^2 ⋊ C_3)`, of order 900 = 30^2. The matrices are

```
U_((u,i),(v,j)) = (W_u S^i) ⊗ (W_v M^j) ⊗ (X^i Z^j)   in U(2) ⊗ U(5) ⊗ U(3)
```

`W` are the Weyl operators in dimensions 2 and 5, and `X, Z` those in dimension 3. `S` has order 3 and acts on `F_2^2` without eigenvector (the first factor is `A_4`); `M` has order 3 and acts on `F_5^2` without eigenvector.

The factor `X^i Z^j` couples the two `C_3` rotations. This makes the traces vanish when only the rotations differ, something neither factor achieves alone. All entries lie in `(1/10) Z[zeta_60]`.

## Why it is not monomial

A general theorem proves that if a nice error basis is unitarily equivalent to a monomial one, then the index group has a subgroup of order `d` on which the cocycle is trivial.

The proof is a Bessel inequality at one matrix position: the `d^2` conjugated matrices are orthogonal of squared length `d`, so each column position supports at most `d` nonzero entries, and counting forces a subgroup of order `d` with a multiplicative cocycle.

Second, `G` has no subgroup of order 30 at all. An element of order 3 acts without eigenvector on `F_2^2` or on `F_5^2`, so any subgroup of order 30 would contain a subgroup of order 4 or 25, and neither divides 30.

Shift-and-multiply bases are monomial up to the allowed equivalences, so they are excluded as well.

## Honest scope of the result

The mathematics is not new. Klappenecker and Rötteler solved the problem negatively in 2003 (journal version 2005) with an example in dimension 165; this study formalizes a smaller example in dimension 30 built on the same obstruction. Nice error bases go back to Knill (1996) and shift-and-multiply bases to Werner (2000).

The new content is the machine-checked proof. The upstream formalization file still had `sorry` for both of its main theorems when fetched on 2026-12-29, and we know of no earlier machine-checked proof, though our search for one was light.

Minimality of dimension 30 is not claimed: dimensions 6 to 29 were not settled. Dimension 12 via `A_4 x A_4` is not a counterexample, because its diagonal subgroup has trivial restricted cocycle.

## Verification

- `lake build` in `lean/`: exit 0, no warnings.
- `#print axioms` on all nine main theorems (commands at the end of `lean/OQP6.lean`, rerun via `lean/check_axioms.sh`): each depends only on `propext`, `Classical.choice` and `Quot.sound`.
- `leanchecker --fresh OQP6`: exit 0.

The Python verifier runs under `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`. All three exit 0 with empty stderr and byte-identical stdout, SHA-256 `29add7f23fe20d1206ffee5ac720cc985b426e78102033b5a692068072668e15`. It uses integers and exact fractions only, with no floats and no `assert` statements, so the `-O` mode checks the same things.

The verifier rebuilds all 900 matrices from closed formulas. It checks unitarity, orthogonality of all 810000 pairs, the cocycle identity, and exhaustively confirms that no subgroup of order 30 exists. Five tampered inputs are rejected, and the Weyl bases in dimensions 2, 3, 5 plus the `A_4 x C_3` and `A_4 x A_4` bases are confirmed monomial as controls.

The Mathlib bridge in `bridge_mathlib/` is supplementary. It is not part of `lean/`, it was checked with Lean 4.36.0 and a recent Mathlib rather than 4.37.1, and it was not run through `leanchecker`.

`Upstream.lean` is the upstream problem file with only repo-specific lines changed (regenerate and compare with `make_upstream.py`). `Bridge.lean` shows the complex numbers satisfy the ring axioms used by the pure-`Init` development and proves both upstream theorems with statements textually identical to upstream.

## Reproduce

```bash
cd studies/open-quantum-problem-6-nonmonomial-neb
sha256sum -c SHA256SUMS
python3 -I -B verify_nonmonomial_neb.py
python3 -I -O -B verify_nonmonomial_neb.py
python3 -I -B -W error verify_nonmonomial_neb.py
cd lean && lake build && ./check_axioms.sh && cd ..
# optional, needs a built Mathlib checkout and its matching lean binary:
# bridge_mathlib/run_bridge.sh PACKAGES_DIR LEAN_BIN
```

## References

- A. Klappenecker, M. Rötteler, *On the Monomiality of Nice Error Bases*, IEEE Trans. Inform. Theory 51 (2005) 1084-1089, https://arxiv.org/abs/quant-ph/0301078
- E. Knill, *Group Representations, Error Bases and Quantum Codes*, https://arxiv.org/abs/quant-ph/9608049
- R. F. Werner, *All Teleportation and Dense Coding Schemes*, https://arxiv.org/abs/quant-ph/0003070
