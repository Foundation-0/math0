# Stiefel rigidity, orthogonal Procrustes and finite information saturation

This Lean 4 study proves when a trace maximum determines a subspace, how to align two matrices with orthonormal columns, and when a gain in mutual information uses the full budget supplied by side information.

## Main theorems

| Statement | Lean name |
| :--- | :--- |
| If $QQ^\top=1_d$, then $Q^\top$ is an isometric right inverse and $Q^\top Q$ projects orthogonally onto its range with trace $d$. | `stiefel_transpose_isometry`, `stiefel_projector` |
| For $A,B$ with orthonormal columns and $Q$ orthogonal, $\lVert A-BQ\rVert_F^2=2k-2\operatorname{tr}(Q^\top B^\top A)$. | `procrustes_frobenius_eq` |
| Given a singular value decomposition $B^\top A=U\operatorname{diag}(\sigma)V^\top$, the trace is at most $\sum_j\sigma_j$. The matrix $Q^*=UV^\top$ attains the bound and minimises the distance. | `procrustes_von_neumann_bound` |
| The decomposition exists for every real square matrix, so the minimum $2k-2\sum_j\sigma_j$ is attained. | `exists_svd`, `procrustes_isLeast` |
| For real symmetric $K$ and $X$ with orthonormal columns, the Ky Fan bound $\operatorname{tr}(X^\top KX)\le\lambda_1+\dots+\lambda_k$ is attained for every $k\le n$. | `ky_fan_le`, `ky_fan_attained` |
| Under the gap $\lambda_k>\lambda_{k+1}$, the maximisers form one $O(k)$ orbit. For any two maximisers $U,V$, the unique $Q$ with $V=UQ$ is $U^\top V$. | `spectral_gap_orthogonal_rigidity`, `maximizers_eq_orbit` |
| The maximising subspace is unique exactly when the gap is strict. A tie yields distinct maximising subspaces for every such $K$, with $\mathrm{diag}(2,1,1)$ as an explicit case. | `unique_maximizer_iff_gap`, `gap_collapse_nonunique`, `spectral_gap_collapse_nonunique` |
| $(UG)(WG^{-\top})^\top=UW^\top$ for invertible $G$. Orthogonal $G$ preserves the Frobenius norm. For every nonzero $U$ and $k\ge2$, $\lVert UG\rVert_F$ is unbounded even over $SL(k)$. | `gl_pairing_invariant`, `gl_gauge_unbounded_distortion`, `gauge_distorts_every_nonzero` |
| $I(A;B\mid C)\ge0$, with equality exactly when $A$ and $B$ are conditionally independent given $C$. | `FinDist.condMutualInfo_nonneg_iff` |
| $I(X;E\mid Y)-(I(X;Z)-I(X;Y))=I(X;(Y,E)\mid Z)-I(X;Z\mid Y,E)$. | `FinDist.info_chain_identity` |
| Under $X\to(Y,E)\to Z$, $I(X;Z)-I(X;Y)\le I(X;E\mid Y)$. The gap is $I(X;(Y,E)\mid Z)$, which vanishes exactly when $X\to Z\to(Y,E)$. The budget itself is always at most $\log\lvert\mathcal E\rvert$. | `FinDist.info_side_budget_saturation` |
| An action adds zero mutual information given the full prefix and adds $\log 2$ when an earlier action is omitted. | `prefix_omission_paradox` |
| A bijection of $Y$ preserves $I(X;Y)$ and can lower the second coordinate's conditional entropy from $\log 2$ to zero. | `fiber_bijection_mi_conserved_coord_collapse` |

See [the proof sketches](PROOFS.md).

## Scope

The spectral gap statements assume $0<k<n$. Lean indexes eigenvalues from zero, so the displayed $\lambda_k$ is `sortedEig hK ⟨k - 1, _⟩`. `IsEigendecomposition.eq_sortedEig` shows that any decreasing orthogonal diagonalisation gives the same list.

The Procrustes minimum can have several minimisers when $B^\top A$ is singular. The information gain bound can fail without its Markov hypothesis, as the oracle illustrates.

Random variables are functions on a finite sample space, which covers every finite joint distribution. Logarithms are natural and $\mathcal E$ is necessarily nonempty. Conditional independence is tested on the support of the conditioning variable. The two coin examples show what can happen when the conditioning changes.

The mathematical ingredients are classical. The contribution is their formalisation. Earlier formalisations were outside the literature scope of this study.

## Reproduce

Run from this directory with Lean `v4.36.0`, Mathlib `v4.36.0` and Python 3.11 or newer. The oracle uses the standard library.

```bash
set -euo pipefail
lake exe cache get
lake build
lake env lean VerifyAxioms.lean | diff axiom_audit.log -

for module in Stiefel Procrustes Spectral Gauge InfoBasic Saturation Paradox; do
  lake env leanchecker "StiefelSaturation.$module"
done

python3 -I -B verify_stiefel_saturation.py --json | diff certificate.json -
python3 -I -O -B verify_stiefel_saturation.py --json | diff certificate.json -
python3 -I -B -W error verify_stiefel_saturation.py --json | diff certificate.json -
sha256sum -c --strict SHA256SUMS
```

The axiom audit reports 214 declarations, including 105 named theorems, and permits only `propext`, `Classical.choice` and `Quot.sound`. Kernel replay covers the seven study modules and uses Mathlib as an imported dependency.

The independent oracle runs 1,749 checks per seed on small rational instances. It generates orthogonal matrices via the Cayley transform and represents entropies as rational combinations of logarithms of primes. This lets it check equality and signs exactly.
