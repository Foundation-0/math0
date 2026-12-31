# Exact 2-adic Vandermonde valuations for arbitrarily nested nonlinear orbit differences

For the polynomial family $F_P(x) = x + 4(1 + x + x^2 + 2P(x))$ with arbitrary $P \in \mathbb{Z}[x]$, taking iterated displacements at the leaves of any finite ordered binary tree and composing nonlinear differences at every internal vertex never blurs the 2-adic valuation of the resulting three-point Vandermonde determinant. Every tree collapses to a single power of two — strictly additive across the leaves and blind to how the tree is parenthesised — times a perturbation of $1 + x + x^2$ in $2\mathbb{Z}[x]$, so the normalised determinant quotient stays odd throughout.

## Main results

Set $B(x) = 1 + x + x^2$ and $F_P(x) = x + 4(B(x) + 2P(x))$ for $P \in \mathbb{Z}[x]$. Let $T$ be any finite ordered binary tree whose leaves $\ell \in L(T)$ are independently labelled by pairs $(P_\ell, n_\ell)$ with $P_\ell \in \mathbb{Z}[x]$ and $n_\ell \ge 1$. Define $D_T \in \mathbb{Z}[x]$ and its additive weight $W(T)$ recursively by
$$D_{P,n}(x) = F_P^{\circ n}(x) - x, \qquad D_{(L,R)}(x) = D_L(x + D_R(x)) - D_L(x), \qquad W(T) = \sum_{\ell \in L(T)} (2 + v_2(n_\ell)),$$
and form the $3 \times 3$ determinant
$$M_T(a, b, c) = \det\begin{pmatrix} 1 & a & D_T(a) \\ 1 & b & D_T(b) \\ 1 & c & D_T(c) \end{pmatrix} = (b - a)(D_T(c) - D_T(a)) - (c - a)(D_T(b) - D_T(a)).$$

1. **Structural factorisation (`norm`).** For every finite ordered binary tree $T$, there exists $Q_T \in \mathbb{Z}[x]$ such that
   $$D_T(x) = 2^{W(T)}\big(B(x) + 2Q_T(x)\big).$$
2. **Exact determinant valuation (`sharp`).** For every $T$ and all integers $a, b, c$, there exists $z \in \mathbb{Z}$ such that
   $$M_T(a, b, c) = 2^{W(T)}(b - a)(c - a)(c - b)(1 + 2z).$$
   In particular, for pairwise distinct $a, b, c \in \mathbb{Z}$,
   $$v_2(M_T(a, b, c)) = W(T) + v_2\!\big((b - a)(c - a)(c - b)\big).$$
3. **Orbit specialisation (`orbit`).** For any $P \in \mathbb{Z}[x]$, any starting point $x_0 \in \mathbb{Z}$ with orbit $x_{j+1} = F_P(x_j)$, and indices $i < j < k$,
   $$v_2(M_T(x_i, x_j, x_k)) = W(T) + 6 + v_2\!\big((j - i)(k - i)(k - j)\big).$$
4. **Sharpness of the step size.** Replacing $4$ by $2$ breaks exactness immediately at $P = 0$, $n = 2$, $(a, b, c) = (0, 2, 4)$, where $M(0, 2, 4) = 6528 = 2^7 \cdot 51$ exceeds the analogous predicted valuation of $6$.

## Why the factorisation closes

Write $H_P(x) = B(x) + 2P(x)$. Because $B(x + \delta) - B(x) = \delta(1 + 2x + \delta)$ and $B'(x) = 1 + 2x \equiv 1 \pmod 2$, substituting $\delta = 4t H_Q(x)$ gives
$$H_P(x + 4t H_Q(x)) - H_P(x) = 4t H_R(x)$$
for an explicit $R \in \mathbb{Z}[x]$ (`delta`). Every internal fork multiplies the outer power of two without disturbing the residue class $B(x) \pmod 2$. At the leaves, doubling an iterate gives
$$F_{t,P}^{\circ 2}(x) - x = 8t H_P(x) + 16t^2 H_R(x) = 4(2t) H_{P + t H_R}(x)$$
(`twice`), which is precisely where the factor $4$ matters: at step size $2$ and $t = 1$, the cross-term enters at the same 2-adic order as $H_P$, producing $H_P + H_R \equiv 2B \equiv 0 \pmod 2$ and forcing an extra carry. Once $D_T = 2^{W(T)} H_{Q_T}$ is established, $B[a, b, c] = 1$ locks the second divided difference of $H_{Q_T}$ to $1 + 2z$, giving the odd normalised determinant quotient (`sharp`), while $B(x) = 1 + x(x + 1) \equiv 1 \pmod 2$ locks every orbit displacement $x_{j+m} - x_j$ to $2^{2 + v_2(m)}$ times an odd integer (`gap`, `orbit`).

## Scope and literature note

The theorem covers arbitrary polynomial degrees, independent leaf polynomials, arbitrary positive iteration counts, and unbounded tree nesting. Related difference-operator divisibility for polynomial iterates appears in [Poonen (2014)](https://doi.org/10.1112/blms/bdu010). The arbitrary-tree odd-quotient identity was derived independently; worldwide historical priority remains unestablished, and classifying all integral polynomial residue classes and step sizes that preserve exact normalised Vandermonde valuations remains open.

## Verification

- **Lean 4.36.0 (`NestedNonlinear2AdicDeterminants.lean`):** standalone `import Init` proof compiled with `-DwarningAsError=true` and replayed with both `leanchecker -v` and `leanchecker --fresh`. All 12 public theorems (`subP`, `diff`, `hp`, `fp`, `delta`, `plus`, `twice`, `lift`, `norm`, `sharp`, `gap`, `orbit`) depend strictly on `[propext, Classical.choice, Quot.sound]` (`subP`, `hp`, `fp` use zero axioms; `plus` uses only `propext`), with zero `sorry`, `admit`, custom axioms, `native_decide`, or `unsafe`.
- **Exact Python oracle (`verify_tree_2adic_det.py`):** zero `assert` statements, zero floating-point literals or calls, and zero `/` operators; byte-identical output across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`:
  - `884` positive checks and `48` negative-control rejections per execution mode (`2,652` positive and `144` negative checks across all three modes, covering four deterministic seeds),
  - exact unrestricted `Fraction` quotients on leaves and depth-3 trees, plus exact mod-$2^{128}$ verification on 8-leaf random trees and 5-leaf orbit specialisations,
  - `12` distinct negative controls per seed covering three weakened hypotheses across four input triples.

## Reproducing

```bash
lean -DwarningAsError=true -o NestedNonlinear2AdicDeterminants.olean NestedNonlinear2AdicDeterminants.lean
LEAN_PATH=. leanchecker -v NestedNonlinear2AdicDeterminants
LEAN_PATH=. leanchecker --fresh NestedNonlinear2AdicDeterminants
python3 -I -B verify_tree_2adic_det.py
python3 -I -O -B verify_tree_2adic_det.py
python3 -I -B -W error verify_tree_2adic_det.py
sha256sum -c SHA256SUMS
```
