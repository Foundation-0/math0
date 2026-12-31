# Algebraic Core for Multi-Contrast Signed Schur-Complement Networks: Capacity Bounds and a Pole-Threshold Criterion

**Status of the claims (read first).** Two layers are kept apart:

- **Lean-formalised (algebraic):** statements about rational matrix functions over `Rat` and abstract linear maps — Cauchy interpolation, rank-one peeling, a rank-cap factorisation, and an abstract counting/rank bound (`Ports.lower`), plus two arithmetic equivalences on natural numbers. `MultiContrastSchur.lean` is `import Init` only and **defines no graph, Laplacian/Kirchhoff matrix, Schur complement, terminal, edge or vertex**; those words appear in this README and in comments only as interpretation.
- **Oracle-checked (graph level):** the network-level reading below — explicit signed-conductance graphs whose interior Kirchhoff submatrix is invertible at the contrasts, with Schur complements as $k$-terminal responses — is checked only numerically (exact rationals) by `verify_multicontrast_schur.py`, for $d = k-1 \in \{1..4\}$ and $q = m-2 \in \{0..4\}$. **It is not proved in Lean and not proved for general $k, m$ in this study.**

## Network-level statements (interpretation; oracle-checked for small $d, q$, not formalised)

Fix integers $k, m \ge 2$ and $m$ distinct rational contrasts $x_1, \dots, x_m \in \mathbb{Q}$. Equip a finite graph with affine signed edge conductances $g_e(x) = a_e + x b_e$ ($a_e, b_e \in \mathbb{Q}$) whose interior Kirchhoff submatrix $L_{UU}(x)$ stays invertible at every contrast $x_i$, so the Schur complement $Y(x)$ is a symmetric rational $k$-terminal response matrix with zero row sums. The intended (conjectured-from-the-algebra, oracle-checked) statements are that every $m$-tuple of such response matrices is simultaneously realisable and that the worst-case vertex count is

$$V(k, m) = k + (k - 1)(m - 2),$$

and that, for diagonal interior blocks with prescribed pole multiplicities $c(p)$, universality holds iff $\sum_{p} \min(c(p), k - 1) \ge (k - 1)(m - 2)$. The Lean files prove the *algebraic lemmas* in the next section, which are the ingredients of such an argument; the step from them to a statement about graphs (that realisations come from Kirchhoff pencils, and that the rank/dimension parameter $r$ equals the number of interior vertices) is **not** formalised.

## What the Lean file proves (`MultiContrastSchur.lean`, 40 public theorems, namespace `Ports`)

Self-contained, `import Init` only (no Mathlib). With $d = k - 1$ and $q = m - 2$ the theorems are, precisely:

1. **Interpolation and rank-one peeling of rational matrix functions (`Ports.interp`, `Ports.peel`, `Ports.synthesis`, `Ports.upper`).** For a nodup grid `s` and pole lists with `Grid` conditions, any symmetric rational matrix function $Y$ on $d \times d$ indices equals the affine chord through two reference points $a \ne b$ plus $(x-a)(x-b)M(x)$ where $M$ is a sum of symmetric rank-one Cauchy terms with the prescribed pole lists (`Fit`). This is the algebraic upper-bound construction: $dq$ rank-one cells suffice. (`Ports.avoid`, `Ports.keep`, `Ports.pivot` choose a rational shear avoiding finitely many degeneracies.)
2. **One cell identity (`Ports.cell`).** $(x-a)(x-b)\,w u v/(x-p)$ equals an affine term minus $(cu)(cv)/(c(x-p))$ with $c = -w(p-a)(p-b)$ and $c(x-p) \ne 0$. This is field arithmetic; reading $c(x-p)$ as a conductance of one interior vertex and $cu$ as its terminal coupling is an *interpretation*, not a Lean statement.
3. **Abstract rank bound (`Ports.count`, `Ports.rows`, `Ports.lower`).** For arbitrary linear maps $A, B$ on coordinate vectors, lifts $v_i$ supported on the first $d + r$ coordinates, pinned to the standard basis on the first $d$ coordinates and satisfying $A v_{(t,j)} = (b - t) B v_{(t,j)}$ (plus the regularity hypothesis `reg`), one gets $|s|\cdot d \le d + r$. `Ports.lower` mentions no Kirchhoff pencil and no graph; identifying $A + xB$ with a grounded Kirchhoff pencil with $r$ interior vertices is the interpretation behind the vertex-count lower bound and is not formalised.
4. **Pole-capacity facts (`Ports.cap_sufficiency`, `Ports.rank_cap_factor`, `Ports.cap_necessity`, `Ports.prescribed_pole_necessity`).** *Sufficiency:* if $d\cdot|s| \le \sum_p \min(c(p), d)$ (`cap`) then the interpolation problem splits into $d$ pole-disjoint grids respecting the multiplicity bounds. *Factorisation:* a sum of $c$ rank-one terms restricted to a $d \times d$ block factors through $\min(c, d)$ terms. *Necessity:* a response of the form $A_0 + xB_0 + \sum_k (\text{rank-}m_k \text{ residue})/(x - p_k)$ that vanishes at the points of $s$ and equals $I_d$ at $b$ forces $|s| d \le d + (\text{total residue rank})$, resp. $\le d + \mathrm{cap}\ d\ \text{poles}$.
5. **Two arithmetic equivalences on naturals, renamed to say so (`Ports.vertex_count_arith`, `Ports.prescribed_pole_threshold_arith_iff`).** `vertex_count_arith`: $(m-1)(k-1) \le (k-1) + r \iff k + (k-1)(m-2) \le k + r$. `prescribed_pole_threshold_arith_iff`: $dq \le \mathrm{cap}\ d\ \mathrm{poles} \iff (q+1)d \le d + \mathrm{cap}\ d\ \mathrm{poles}$. They are bookkeeping steps (formerly named `vertex_count_exact` and `prescribed_pole_threshold_iff`, which overstated them) and do not by themselves establish $V(k,m)$ or any universality iff.

Together, items 1–4 give the *algebraic* two-sided statement: a rational-function realisation of the witness with a given total pole rank exists iff the rank budget satisfies $\sum_p \min(c(p), d) \ge dq$ (resp. $r \ge dq$), in the formal setting of those theorems. Whether this matches the graph/Schur-complement setting is the unformalised bridge described above.

## Verification

- **Lean 4.36.0 kernel replay (reviewer-reproduced at head adf561f; re-run on this revision with Lean 4.36.0: compile with `-DwarningAsError=true`, `leanchecker -v` and `--fresh` exit 0; real output of `CheckAxioms.lean` committed as `axioms_audit.txt`, 40 theorems, each axiom list a subset of `[propext, Classical.choice, Quot.sound]`):**
  ```bash
  lean -DwarningAsError=true -o MultiContrastSchur.olean MultiContrastSchur.lean
  LEAN_PATH=. leanchecker -v MultiContrastSchur
  LEAN_PATH=. leanchecker --fresh MultiContrastSchur
  LEAN_PATH=. lean -DwarningAsError=true CheckAxioms.lean
  ```
  All 40 public theorems depend solely on a subset of `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`.
- **Exact rational Python oracle (`verify_multicontrast_schur.py`):** Uses `fractions.Fraction` exclusively (zero floating-point operations, zero `assert` statements), checking, **numerically and only for these small parameters, the graph-level claims**: 181 full Kirchhoff Schur-complement realisations across $d \in \{1..4\}$, $q \in \{0..4\}$ and three pole distributions, 60 full-rank harmonic-lift certificates, and 10 negative controls (`contrast`, `collision`, `capacity`, `symmetry`, `singular`, `current`, `vertices`, `reciprocity`). Outputs are byte-identical across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.

## Scope and open questions

This study works with signed affine conductances over $\mathbb{Q}$; enforcing physical passivity (nonnegative conductances on the contrast interval, where responses satisfy Stieltjes/Pick-Nevanlinna positivity) or allowing non-diagonal interior Jordan blocks at repeated poles leads to different universality criteria that remain open. Literature priority for the prescribed-pole classification has not been established.
