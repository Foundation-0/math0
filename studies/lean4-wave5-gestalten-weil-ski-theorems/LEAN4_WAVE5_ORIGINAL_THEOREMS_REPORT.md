# Three finite obstructions in Lean 4

A closed filtration can have a leg of degree two. Two adjacent cubics can have only real roots while the quartic built from the same five numbers has a nonreal root. A reduction can preserve every data atom and still need a record of where it fired.

The three modules contain 40 theorem declarations. All carry the status `uncompiled_source`. The [receipt](LEAN4_WAVE5_RECEIPT.md) records the static checks and exact arithmetic. Elaboration and kernel checking remain pending.

## Which degree vanishes?

[IntegralSpectralGestalten.lean](IntegralSpectralGestalten.lean) represents a split filtration by one integer weight per labelled line. The line of weight \(x\) survives the cut at \(i\) precisely when \(i\leq x\). Count lines surviving cuts \(i,j\) in both filtrations to obtain \(d(i,j)\). Taking the difference in both variables gives

\[
d(i,j)-d(i+1,j)-d(i,j+1)+d(i+1,j+1).
\]

Each line contributes one exactly at its own pair of weights. This is `exact_bidegree`. Its signed displacement is the target weight minus the source weight, \(j-i\). The sum over lines therefore depends only on the two total weights. Even a different matching of the lines at each leg leaves that sum unchanged.

For successive constant pieces \(F_0,\ldots,F_m\), `defect_endpoints` gives

\[
\sum_{i<m}\deg(\operatorname{pos}(F_i,F_{i+1}))=\deg F_m-\deg F_0.
\]

Closure cancels the endpoints in `closed_loop` and `closed_matched_legs`. Equal endpoint degrees already suffice. The three cuts in the study show why this distinction matters.

| Cut | Source | Target | Labelled displacement | Degree |
|---|---|---|---|---:|
| 1 | (0,0) | (1,1) | (1,1) | 2 |
| 2 | (1,1) | (0,2) | (-1,1) | 0 |
| 4 | (0,2) | (0,0) | (0,-2) | -2 |

The last position sorts to \((-2,0)\). The middle leg has degree zero and squared height two. In rank two, `trace_duality` verifies both adjoints for \(B(X,Y)=\operatorname{tr}(X^tY)\) and fixes \(B(E_{11},E_{11})=1\). Explicitly,

\[
B(UX,Y)=B(X,U^tY),\qquad B(XU,Y)=B(X,YU^t).
\]

The four entry squares give \(B(X,X)\). For \(X=\operatorname{diag}(-e,e)\) they give \(2e^2\). Removing the transpose changes the value on the quarter turn from \(2\) to \(-2\).

Two rank-one examples isolate the assumptions. The open step \(0\to1\) has defect one. A failure needs at least one line and one cut by `no_lines` and `no_cuts`. Separately, \(B(x,y)=-xy\) keeps both scalar adjoint rules and gives \(B(1,1)=-1\). Positive normalisation supplies information that the rules alone leave undetermined.

## What can the next degree detect?

[WeilLiPolyaObstructions.lean](WeilLiPolyaObstructions.lean) uses the rational power sums \(2,a,a^2-2q\) of a reciprocal pair. The first two Weil forms satisfy

\[
2W_1(x,y)=(2x+ay)^2+(4q-a^2)y^2,\qquad
W_2(x,y,z)=W_1(x-qz,y+az).
\]

Testing \((-a,2)\) gives the converse in `weilOne_psd_iff`. Positivity here means nonnegativity on every rational vector. At \(q=5\) the traces \(-3\) and \(2\) both pass, as does their sum of forms. For trace \(-3\), the nonzero vector \((5,3,1)\) has value zero.

For \(q=4\), take \(\alpha=11/5\) and \(\beta=20/11\). Their product is four. In the finite coordinate \(\rho(t)=1/(1-t^2/q)\) they become \(-100/21\) and \(121/21\), on opposite sides of \(1/2\). The first Li sum in `off_line_pair` is

\[
\lambda_1=1/\rho(\alpha)+1/\rho(\beta)
=2-(\alpha^2+\beta^2)/4=-441/12100.
\]

The determinant of the first Weil matrix is \(-441/3025\). Reciprocity has survived the split. Positivity has failed.

The Jensen example starts with \((11,25,29,25,11)\). Multiply each consecutive window of length \(d+1\) by the binomial coefficients of degree \(d\), in ascending powers. The three quadratic Turán differences are \(306,216,306\). The two cubic windows yield the following exact signs.

| Cubic coefficients | Evaluation points | Values |
|---|---|---|
| 11, 75, 87, 25 | -3, -2, -1, 0 | -106, 9, -2, 11 |
| 25, 87, 75, 11 | -10, -5, -1/2, 0 | -4345, 90, -9/8, 25 |

The intermediate value theorem places a root inside each of the three disjoint intervals in a row. Subtracting the cubic equations at distinct roots and dividing out their differences rules out any fourth root. Thus `cubic_windows` accounts for every complex zero.

The quartic is \(11+100z+174z^2+100z^3+11z^4\). Write \(u=z+1/z\) and divide by \(z^2\). The result is \(11u^2+100u+152\), with values \(-4\) and \(152\) at \(-2\) and \(0\). For a root between them,

\[
z=u/2+i\sqrt{1-(u/2)^2}
\]

has positive imaginary part. The proof in `quartic_failure` multiplies the factors back out, so the exhibited number really is a quartic zero. The same diagonal weights take \((1+z)^4\) to this quartic in `multiplier_obstruction`.

## What must an inverse know?

[NonErasingSKICube.lean](NonErasingSKICube.lean) allows a contraction at any application site. A public command records the rule and the path to that site. The rules I, B and C use each argument once. W and S copy their last argument. The data of a copied subtree enter the balance, while the inverse receives only the result and the commands.

For a trace from \(x\) to \(t\) with command list \(p\), `conservation_cube` proves all three statements together.

| Quantity | Exact statement |
|---|---|
| `V_atom` | The final count of each atom equals its initial count plus its occurrences in copied subtrees. |
| `W_step` | Final leaves plus the number of steps equal initial leaves plus copied leaves. Each contraction spends one head. |
| `I_undo` | Undoing the commands in reverse order reconstructs \(x\) from \(t\). |

Erasure changes the observation. At a fixed K site all terms \(K\,f\,x\) expose the same \(f\). A fibre is the set of distinguishable originals giving one public observation. With \(b\) extra bits a decoder can distinguish at most \(2^b\) members.

Conversely, numbering the members of a nonempty finite fibre supplies a tag and an inverse whenever the inequality holds. This proves `exact_undo_width` for arbitrary finite fibres, including those of a graph observation.

For K with \(m\) possible discarded data labels, `erasure_width` also handles \(m=0\). At \(m=3\), one bit fails and two suffice. At \(m=27\), four fail and five suffice. These bounds price all information beyond the stated observation. Hiding a path or retaining a discarded child changes the fibre and can change the price.

## Scope

The formal statements draw on the finite square study, sections 1, 4, 6 and 7, the finite spectral study, sections 1.2, 1.4 and 2.3, and the reversible graph study, sections 1 and 2. The new source works with split weights, explicit rational forms and finite terms. It does not construct a general lattice comparison or implement the graph allocator.

**NO_FORCED_LINK.** The finite Li calculation concerns the displayed rational transform. Neither it nor the Jensen separation proves global RH or global Weil positivity. The undo bound concerns logical distinguishability. It gives no estimate of physical heat. The [recursive why peel](RECURSIVE_WHY_PEEL_LEAN4_WAVE5.md) records the assumptions behind each stopping point.
