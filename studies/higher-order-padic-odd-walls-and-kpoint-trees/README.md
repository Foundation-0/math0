# Which primes preserve the Vandermonde valuation of every displacement tree?

Four points admit exactly one prime, namely $3$. Five points admit only $2$, and seven points admit both $2$ and $3$. The integer that decides the question is the order $d$, one less than the number of points.

Let $d\ge 3$, let $p$ be prime and take step $p^s$ with $s\ge 1$. There is an integral polynomial for which every tree and every choice of positive iteration counts have the exact valuation law if and only if

$$
p\mid d \qquad\text{and}\qquad (p>2\ \text{or}\ s\ge 2).
$$

The polynomial $X+X^d$ works throughout this range. If $p\nmid d$, a single leaf and its fork with itself, each leaf taken once, cannot both pass. At step two the answer depends on the parity of the counts.

## The law

Choose the leaf polynomials independently from a set $S\subseteq\mathbb Z[X]$. A leaf with polynomial $f$ and count $k p^e$, where $k>0$ and $p\nmid k$, has displacement and weight

$$
D_\ell(x)=(X+p^s f)^{\circ k p^e}(x)-x,\qquad W_\ell=s+e.
$$

At a fork set

$$
D_{(L,R)}(x)=D_L(x+D_R(x))-D_L(x),\qquad W_{(L,R)}=W_L+W_R.
$$

For distinct integers $u_0,\ldots,u_d$ put $V=\prod_{i<j}(u_j-u_i)$. A tree passes if on every such tuple

$$
v_p\det(1,u_i,\ldots,u_i^{d-1},D_T(u_i))_{i=0}^d=W_T+v_p(V).
$$

The formal statement asks for an integer quotient by $Vp^{W_T}$ prime to $p$. The determinant is evaluated by subtracting the first row from each subsequent row, removing the factors $u_i-u_0$ and continuing in the Newton basis. This is `minor` in [Rigidity.lean](lean/Rigidity.lean). In particular, the input to the elimination is the actual orbit displacement. The identity `factor` recovers the polynomial divided difference. The proof of `goodOfDistinct` permits coincident residues by successively choosing arbitrarily large distinct representatives.

## A finite test for each leaf

Work over $\mathbb F_p$ and write $J_j(f,a)=[t^j]f(a+t)$. A residue $a$ is **active** if some $g\in S$ has $g(a)\ne 0$. For each $f=\sum b_iX^i$ define

$$
A_f=\sum_{i<d}b_i X^i+\left(\sum_{i\ge d} b_i\right)X^d.
$$

This is Newton interpolation at $d$ copies of zero and one copy of one. Check the following conditions for every $f\in S$.

1. $p\mid d$ and $[X^d]A_f\ne 0$.
2. At every residue $a$, the coefficients $J_j(f,a)$ and $J_j(A_f,a)$ agree for $0\le j<d$, and $J_d(f,a)\ne 0$.
3. There is a single $c_f\ne 0$ such that $f'(a+t)\equiv c_f\bmod t^d$ at every residue.
4. At every active residue $a$, the coefficients $J_{d+1}(f,a),\ldots,J_{d+p-1}(f,a)$ all vanish.

**Classification.** These conditions are equivalent to the following statement for all labelled trees and all positive counts. A tree passes if and only if $p>2$, or $s\ge2$, or every count is odd. At step two, under the same conditions, any even count forces $2^{W_T+1}V$ to divide the determinant on every tuple.

The distinction between a common zero and a zero of one leaf matters. At a common zero the right factor of every fork vanishes. Adding a leaf which is nonzero there imposes the last condition on every polynomial already in the set.

## Why the test ends at degree $d+p-1$

**Recovering the polynomial.** If every second divided difference of $G$ is a unit, each map $x\mapsto G[a,x]$ permutes the residues. For a permutation polynomial $H$, multiply the secants $H[b,x]$ over the field. Away from $b$ the numerator and denominator products agree, leaving $H'(b)$ from the diagonal. Applying the identity to $G[a,X]$ and $G[b,X]$ gives $G[a,b,b]=G[a,b,a]$. Applying it after repeated synthetic division recovers the mixed coefficients of the order-$d$ test. This proves the single-leaf equivalence in `leaf_iff`.

**Forcing the derivative.** A fork reduces to $f\star g=f'g$. The core of the fork agrees with $A_f'A_g$ to order $d-1$ at every residue. For odd $p$, three residues give $3(d-1)>2d-1$ zeros counted with multiplicity. At $p=2$ every nonzero diagonal coefficient equals one, so we gain one more order of agreement before differentiating. This gives multiplicity $d$ at each of two points. In either case the two polynomials coincide. As $A_g$ and the fork core both have degree $d$, $A_f'$ is a nonzero constant. Its top term forces $p\mid d$.

**Detecting the next coefficient.** Fix an ordered pair $f,g\in S$. Define

$$
L_0=f,\quad L_{i+1}=L_i\star g,\qquad
R_{i,0}=g,\quad R_{i,n+1}=L_i\star R_{i,n}.
$$

The four conditions on $S$ hold if and only if all order-$d$ divided differences of $R_{i,n}$ for $0\le i\le p-2$ and $0\le n\le p-1$ are units on residue tuples, with repetitions allowed. The tests on $L_i$, $g$ and $L_i\star g$ give the constant derivative condition above. With $h=L_i$, $c=h'(a)$ and $a$ suppressed in the Taylor coefficients, this gives

$$
c J_d(R_{i,n})=c^n\bigl(c J_d(g)+n J_d(h')g(a)\bigr).
$$

If $g(a)\ne0$, a nonzero $J_d(h')$ would cause a zero for some $n$. Each further left fork brings the next coefficient into this calculation. The process stops because $d+p$ is zero in the field. Conversely the resulting vanishing conditions persist through a fork, which proves sufficiency by induction. At the exceptional first doubling the reduced leaf is $f+f'f$, and the same orders of vanishing propagate through either side of a fork.

## Proofs and checks

| Result | Declaration |
| --- | --- |
| Finite residue criterion for independent labels at every step | `classification` |
| Existence with unrestricted counts | `universal_existence` |
| Two trees suffice when $p\nmid d$ | `two_tree_obstruction` |
| Finite family of forks at regular steps | `tree_probes_iff` |
| Exact step-two split and uniform extra divisor | `step_two_iff`, `dyadic_jump` |
| Passage from the actual iterates to their leading polynomials | `normal`, `exact_iff` |

The [integer companion](scripts/check.py) checks the criterion against synthetic division, and computes displacement determinants by fraction-free elimination. For long orbits it reduces values modulo $p^{W_T+v_p(V)+1}$, retaining the full digit in question. The exhaustive binary order-four sweep covers all $2^{12}$ representatives modulo $(X^2-X)^6$. Further determinant tests reach $18$ points and include clustered nodes, negative nodes and counts with two factors of the prime.

For a boundary check take $f=1+X+X^d$ and subtract

$$
(1-X^{p(p-1)})(X-X^p)^{d+p-1}.
$$

For $(p,d)=(2,4),(2,8),(3,3),(3,6),(5,5)$ the companion verifies that only the final pair $(i,n)=(p-2,p-1)$ fails in the displayed rectangle. It also tests every intermediate forbidden degree, the first degree beyond the range and the change from a common zero to an active residue. These are finite checks.

For instance at $p=d=3$ take the perturbed polynomial above, step $9$ and nodes $(0,3,6,9)$. The last row of the test has $i=1$. For $n=0,1,2$ the three normalised determinants modulo $3$ are $1,2,0$. The last tree has five leaves, hence weight $10$, and $v_3(V)=7$. Its determinant is divisible by $3^{18}$, one power beyond the predicted $3^{17}$.

The final test uses $(p-1)^2+1$ leaves. Can a different set of tree shapes reduce the maximum number of leaves needed for general $p$?

The Horner implementation and elementary polynomial lemmas adapt [the three-point study](https://github.com/Foundation-0/math0/pull/246). The present classification concerns arbitrary orders $d\ge3$ of displacement trees. It makes no priority claim for the finite-field ingredients.

Run `bash scripts/verify.sh` from this directory. The script compiles with warnings as errors under Lean 4.36.0, replays the module in both modes, audits all 166 public theorems and compares three runs of the companion byte for byte against the [manifest](manifest.json).
