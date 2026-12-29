# Exact quadratic field certificates

The command `python -I -B verify_torsquad_exact.py curves.json inventory/inventory_curves.json` prints machine-readable proofs for those files. Pass any other witness lists as additional arguments. The verifier needs only the Python standard library. The verifier computes every prime, group order and matrix entry from scratch, so no external database or precomputed matrix is trusted.

## Data and curve operations

Each row specifies a nonsquare integer `d`. A pair `[u,v]` means \(u+v\sqrt d\), with integers and exact rational strings allowed as scalars. A point is an ordered pair of coordinates. The five entries of `a` are in the order \((a_1,a_2,a_3,a_4,a_6)\) for
\[
 y^2+a_1xy+a_3 y=x^3+a_2x^2+a_4x+a_6.
\]
The field law in `Quad` uses conjugation and the rational norm for division. The standard \(b_2,b_4,b_6,b_8\) formula tests nonzero discriminant before any group operations. All coordinates must satisfy the equation. The chord or tangent is intersected with the cubic and its third intersection reflected by \(y\mapsto-y-a_1 x-a_3\). Vertical lines give infinity.

## Full torsion

The `orders` entries are invariant factors. For each proposed generator \(T\) of order \(m\), the verifier tests \(mT=O\) and \((m/l)T\ne O\) for every prime divisor \(l\) of \(m\). For two generators it also counts distinct sums over both cycles. The resulting product \(M\) is a lower bound on torsion order by divisibility.

The verifier takes split primes \(p\ge5\) away from \(d\), denominators and the discriminant. It tests \(s^2=d\pmod p\) for the specified reduction. It finds \(N=\#E(\mathbf F_p)\) by counting roots of the quadratic in \(y\) for every \(x\), then adding infinity. Every output triple `[p,s,N]` specifies one such place. Prime-to-\(p\) torsion injects under good reduction since the reduction kernel is a formal group with successive quotients of residue characteristic \(p\).

For each prime \(l\) the torsion order therefore has \(l\)-valuation at most the minimum of \(v_l(N)\) over reductions **with \(p\ne l\)**. The code starts with two different residue characteristics and takes their gcd with the indicated exceptions. Each further step preserves the current \(p\)-part and intersects the remaining bound with the new order. The final bound must equal \(M\).

## Independence modulo split primes

Write \(P_1,\ldots,P_r\) for the proposed free points. The verifier requires a **single** auxiliary prime \(q\nmid M\) for which the following matrix has full column rank. It does not combine rows with different \(q\).

* Use a place with \(q\mid N\), \(q^2\nmid N\). Reduction followed by multiplication by \(N/q\) is a group homomorphism to the order-\(q\) subgroup. The image of all global torsion is zero since \(q\nmid M\).
* When any projected point is nonzero, use the first such point as a basis. The subgroup has exactly \(q\) elements. The verifier enumerates them for \(q\in\{2,3,5,7,11,13\}\) and reads off the resulting row \(v\in\mathbf F_q^r\).
* The `independence` entries `[p,s,N,v]` give a square full-rank matrix of rows selected by modular Gaussian elimination. Conjugate places over one split prime are valid distinct homomorphisms.

A relation modulo torsion could be divided by its coefficient gcd in the torsion-free quotient. The resulting primitive relation would give a nonzero vector modulo \(q\) in the kernel of this matrix, a contradiction. This proves rank **at least** \(r\). A failed test would be inconclusive. No rank upper bound, saturation, or basis for the entire Mordell–Weil group is claimed.

## Supplementary curves

The rows `lit-13` and `lit-14` give independent checks on the published models of [Rabarison, Theorem 4.3](https://www.impan.pl/shop/en/publication/transaction/download/product/82420#page=16) and [Halbeisen et al., section 5.1](https://arxiv.org/pdf/2106.06861#page=16). These certificates use the explicit points in those papers.

For `direct-11`, put \(t=15\), \(s=(1+\sqrt{12601})/2\), so \(s^2-s=t^3-t^2\). Use [Rabarison's chart above equation (4.1)](https://www.impan.pl/shop/en/publication/transaction/download/product/82420#page=12) with \(a_1=(st+t-s^2)/t\), \(a_2=a_3=s(s-1)(s-t)/t\), \(a_4=a_6=0\). An independent C11 search (3.162 s wall) tested abscissas \(x=j+i(1+\sqrt{12601})/450\) by filtering the quadratic discriminant in \(y\) for square residues and then testing exact squares. The three retained pairs \((i,j)\) are \((-34020,8442),(-21870,-5220),(11250,3240)\). Rechecking these abscissas and their explicit ordinates suffices to prove the lower bound. The same torsion type and field can also occur in other charts. Multiple such certificates do not count as distinct rank improvements.

The supplementary `direct-16` entry targets the specific field \(d=-183443183\) in the table. It uses Sutherland's parameter \(26/51\) as implemented in `hunt/families.py`. Completing the square and moving the order-two point to zero gives a rational model via `hunt/rational.py`, with
\[
Y^2=X^3-11000619296783X^2+152921368261022691283439616X.
\]
In the notation of `model(16, Fraction(26,51))`, the abscissa map back to the original coordinates is \(x=h+rX\). The two inputs are \(118651320499118477977996960000/171001522124029809\) and \(218034810575139415104/53304601\). Either sign of the lifted ordinate suffices. PARI/GP 2.19.0 found these points on the rational factor in a discovery run of `direct16.gp` (1.006 s wall including the twist attempt). The verifier checks the resulting points over the quadratic field from scratch. Further searches on the twist and a two-isogenous curve at effort 7 (87.580 s wall) and across its eight 2-isogenous models at effort 4 (24.938 s wall) did not yield additional generators. This proves rank at least two in this field. The separate rank-three certificate from the search uses a different field.

The `direct-2x10` entry extends the rational search at \(t=210/187\), \(d=2740223761\). After centering, the rational model has \(A=99344702981329\), \(B=-1629395314605555940800000\) in \(Y^2=X^3+AX^2+BX\). In the original chart, \(x=213003000/1354734029+X/209935004069956\). The twist has coefficients \(dA,d^2B\). An abscissa \(X'\) on the twist maps by \(X=X'/d\). Explicit ordinates are stored in the witness. In particular, the twist abscissa
\[
X'=-33708183295140632211757087064224052475/80493675447339404644
\]
provides the fourth point in this field. PARI/GP found this point at effort 6 (29.857 s wall including an unsuccessful run on the 2-isogenous twist). The discovery commands are in `direct210.gp`. Only the explicit points and the reduction matrix contribute to the reported bound.

In the twist run GP returned the numerical rank bounds `[2,2]` but only one point. This package certifies just that one twist contribution. It leaves the table's fifth independent point unverified for this example.
