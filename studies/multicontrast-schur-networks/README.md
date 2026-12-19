# Sharp Vertex Count and Prescribed-Pole Classification for Multi-Contrast Signed Networks

Fix integers $k, m \ge 2$ and $m$ distinct rational contrasts $x_1, \dots, x_m \in \mathbb{Q}$. Equip a finite graph with affine signed edge conductances $g_e(x) = a_e + x b_e$ ($a_e, b_e \in \mathbb{Q}$) whose interior Kirchhoff submatrix $L_{UU}(x)$ stays invertible at every contrast $x_i$, so the Schur complement $Y(x)$ defines a symmetric rational $k$-terminal response matrix with zero row sums. Every $m$-tuple of such response matrices is simultaneously realisable, and the exact worst-case vertex count is

$$V(k, m) = k + (k - 1)(m - 2).$$

Moreover, for diagonal interior blocks with prescribed pole multiplicities $c(p)$, universality holds if and only if the capped multiplicity sum reaches the interior dimension:

$$\sum_{p} \min\bigl(c(p),\, k - 1\bigr) \ge (k - 1)(m - 2).$$

## Proof architecture (`MultiContrastSchur.lean`)

The formalisation is self-contained in Pure-`Init` Lean 4.36.0 (`import Init` only, zero Mathlib) and proves 40 public theorems under `namespace Ports`:

1. **Cauchy interpolation and simultaneous rank-one elimination (`Ports.interp`, `Ports.peel`, `Ports.synthesis`, `Ports.upper`):** Grounding one terminal reduces $Y(x)$ to an arbitrary symmetric $d \times d$ matrix ($d = k - 1$). Subtracting the affine chord through two reference contrasts $a \ne b$ leaves $q = m - 2$ symmetric matrix targets $M(s_i)$ on $s = (s_1, \dots, s_q)$. Because $\mathbb{Q}$ is infinite, a single rational shear avoids the finitely many quadratic degeneracies across all $q$ poles simultaneously (`Ports.avoid`, `Ports.keep`, `Ports.pivot`), peeling one symmetric rank-one Cauchy layer per step until all $d$ coordinates vanish after $dq = (k - 1)(m - 2)$ cells.
2. **Exact Schur-complement cell (`Ports.cell`):** Each rational cell $(x - a)(x - b) w u u^\top / (x - p)$ splits identically into an affine terminal conductance $(x + p - a - b) w u u^\top$ minus the Schur complement of one interior vertex with invertible diagonal conductance $-w(p - a)(p - b)(x - p)$ and terminal coupling $-w(p - a)(p - b) u$.
3. **Harmonic-lift lower bound (`Ports.count`, `Ports.lower`, `Ports.vertex_count_exact`):** A target tuple with $Y(s_i) = 0$ at $m - 1$ distinct contrasts and $Y(b) = I_d$ forces the grounded Kirchhoff pencil to stay invertible at $x = b$, placing its $(m - 1)d$ pinned harmonic lifts into $m - 1$ separated generalized eigenspaces of dimension $d$ each. This bounds $d + r \ge (m - 1)d$, so $k + r \ge k + (k - 1)(m - 2)$ even when interior vertices are arbitrarily coupled. Because adding an affine shift leaves the obstruction intact, the bound persists even when every individual response matrix is strictly positive definite.
4. **Prescribed-pole iff classification (`Ports.cap_sufficiency`, `Ports.rank_cap_factor`, `Ports.cap_necessity`, `Ports.prescribed_pole_necessity`, `Ports.prescribed_pole_threshold_iff`):** Whenever $\sum_p \min(c(p), d) \ge dq$, grouping capped multiplicities contiguously and taking stride-$d$ slices (`bankList`, `stride_grid`) yields $d$ pole-disjoint interpolation grids of length $q$ respecting every multiplicity bound. Conversely, any diagonal-pole residue $R_p$ built from $c(p)$ rank-one cells factors through $\min(c(p), d)$ channels, embedding the harmonic lifts into dimension $d + \sum_p \min(c(p), d)$ and forcing $\sum_p \min(c(p), d) \ge dq$.

## Verification

- **Lean 4.36.0 kernel replay:**
  ```bash
  lean -DwarningAsError=true -o MultiContrastSchur.olean MultiContrastSchur.lean
  LEAN_PATH=. leanchecker -v MultiContrastSchur
  LEAN_PATH=. leanchecker --fresh MultiContrastSchur
  LEAN_PATH=. lean -DwarningAsError=true CheckAxioms.lean
  ```
  All 40 public theorems depend solely on a subset of `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`.
- **Exact rational Python oracle (`verify_multicontrast_schur.py`):** Uses `fractions.Fraction` exclusively (zero floating-point operations, zero `assert` statements), checking 181 full Kirchhoff Schur-complement realisations across $d \in \{1..4\}$, $q \in \{0..4\}$ and three pole distributions, 60 full-rank harmonic-lift certificates, and 10 negative controls (`contrast`, `collision`, `capacity`, `symmetry`, `singular`, `current`, `vertices`, `reciprocity`). Outputs are byte-identical across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.

## Scope and open questions

This study works with signed affine conductances over $\mathbb{Q}$; enforcing physical passivity (nonnegative conductances on the contrast interval, where responses satisfy Stieltjes/Pick-Nevanlinna positivity) or allowing non-diagonal interior Jordan blocks at repeated poles leads to different universality criteria that remain open. Literature priority for the prescribed-pole classification has not been established.
