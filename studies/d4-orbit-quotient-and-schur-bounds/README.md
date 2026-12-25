# $D_4$ orbit quotients, isotypic blocks and Schur complements

If a matrix, a positive definite form or a linear program is unchanged by a finite symmetry group, it can be split into smaller independent pieces without approximation. This study proves that in Lean 4 and works it out completely for the dihedral group $D_4$ acting on the $8\times 8$ grid.

| On the $8 \times 8$ grid | Exact value |
| :--- | :--- |
| Orbits | $10$: four of size $4$ (the diagonal cells), six of size $8$ |
| Fixed cells of the eight symmetries | $64,0,0,0,0,0,8,8$, so $80/8 = 10$ |
| Decomposition | $K^{64} \cong 10A_1 \oplus 6A_2 \oplus 6B_1 \oplus 10B_2 \oplus 16E$ |
| Blocks of an equivariant matrix | $10,\ 6,\ 6,\ 10$, and one $16\times16$ block occurring twice |
| Ranks of the five isotypic projectors | $10, 6, 6, 10, 32$ |

$B_1$ is $+1$ on the axis mirrors and $B_2$ is $+1$ on the diagonal mirrors.

## Main theorems

Full statements and short proofs are in [PROOFS.md](PROOFS.md).

| Theorem | Lean name | Holds for |
| :--- | :--- | :--- |
| Ten orbits; Burnside count | `card_orbit_quotient`, `burnside_count`, `fixed_point_counts` | the grid |
| $MQ = Q\widehat M$ with a unique $10\times10$ matrix $\widehat M$ | `board_compression`, `mul_orbitIso_eq` | any finite permutation action |
| Characters, orthogonality, irreducibility | `char_row_orthogonality`, `char_column_orthogonality`, `irr_irreducible` | $D_4$ |
| Orthogonal block-diagonalization, determinant and characteristic polynomial | `board_orthogonal_block_diagonalization`, `board_decomposition` | every equivariant $M$ on the grid |
| $\det M = \prod_\chi \det(A_\chi)^{d_\chi}\det(S_\chi)^{d_\chi}$, with $S$ equivariant and positive definite | `schur_factorization_finite_group`, `schur_factorization_D4` | every finite group over $\mathbb C$; $D_4$ over $\mathbb R$; all dimensions |
| Woodbury updates reduce label by label | `woodbury_isotypic` | as above |
| Averaging keeps feasibility and objective; the optimum is attained on invariants | `lp_reynolds_preserves`, `lp_values_eq`, `lp_optimum_on_invariants` | every finite group |
| The invariant program in orbit variables ($64 \to 10$) | `lp_orbit_reduction`, `board_lp_reduction` | any finite permutation action |

`lipschitz_orbit_bridge` connects this to [`quotient-lp-bounds`](https://github.com/Foundation-0/quotient-lp-bounds): averaging a feasible potential over a symmetry group of the transition graph gives a potential on the orbit quotient that satisfies the hypotheses used there, with the same weighted objective.

## Scope

- **The $10\times10$ matrix is not a lossless copy of $M$.** It is exact on the invariant subspace ($6.4\times$ fewer dimensions, $40.96\times$ fewer entries), but a nonzero equivariant $M$ can compress to $0$ (`board_compression_not_faithful`). Recovering $M$ takes all five blocks: $10^2+6^2+6^2+10^2+16^2 = 528$ numbers instead of $4096$.
- **The speedup is a count of $N^3$ operations, not a timing.** The ratio is $64^3/10624 \approx 24.7$ if the $E$ block is solved twice and $64^3/6528 \approx 40.2$ if it is solved once. The change of basis is not counted.
- **The group must be finite**, because the average divides by $|G|$.
- **The determinant formula for a general group is over $\mathbb C$.** Over $\mathbb R$ the blocks of other groups may have to be complex or quaternionic, since a real irreducible representation can have a commutant larger than $\mathbb R$ (rotations of order $3$ in the plane, for example). All five representations of $D_4$ are already defined over $\mathbb Q$, so $D_4$ needs no such restriction.
- **The mathematics is classical** (Maschke, Schur, Wedderburn, Burnside, Haynsworth). The contribution is the formalization and the exact worked case; no literature search for earlier formalizations was done.

## Reproduce

Lean `v4.36.0` with Mathlib `v4.36.0`, and Python 3.11+ (standard library only).

```bash
lake exe cache get && lake build                       # warnings are errors
lake env lean VerifyAxioms.lean | diff axiom_audit.log -

# kernel replay; use one process per module
for m in Grid MatrixUnits Reynolds Characters Board SchurComplement QuotientLP OrbitLP; do
  lake env leanchecker D4OrbitSchur.$m || echo "FAILED $m"
done

python3 -I -B verify_d4_schureig.py --json | diff certificate.json -
python3 -I -O -B verify_d4_schureig.py --json | diff certificate.json -
python3 -I -B -W error verify_d4_schureig.py --json | diff certificate.json -
sha256sum -c SHA256SUMS
```

`VerifyAxioms.lean` prints the axioms of the 43 headline theorems, then checks every declaration in the package and fails if any depends on something other than `propext`, `Classical.choice` and `Quot.sound`.

`verify_d4_schureig.py` repeats the grid results independently in exact rational arithmetic on a random equivariant positive definite $64\times 64$ matrix and two linear programs (673 checks, about 5 seconds). It compares characteristic polynomials modulo two primes; the Lean theorem covers the identity itself.
