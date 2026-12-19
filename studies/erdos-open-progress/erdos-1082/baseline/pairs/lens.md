# Exact diameter lens and reflection searches

## Scope and result

There is no set of at least 20 distinct points with no three on a line and at most **11** distances under any of the following hypotheses, where one common positive rescaling of all squared distances is allowed.

* All rescaled squared distances are integers in \([1,48]\).
* All are \(a+b\sqrt d\), integers \(|a|,|b|\le6\), for a common \(d\) in \(\{2,3,5\}\).
* The set is invariant under reflection in the line of a diameter, and all rescaled squared distances have that quadratic form with \(|a|,|b|\le10\).

These imply exclusions for all three budgets \(9,10,11\) at \(20,22,24\) points. In the first two cases, keep two endpoints of a diameter and any 18 other points. In the last case keep two endpoints and nine reflected pairs. The no-three condition puts every other point off the diameter line. These reductions preserve the upper bound of 11. All box bounds are on the **squared distances**. The original coordinates need not be in a specified field. The statement has no implications outside the indicated palettes without further argument.

## Reduction

Take a palette of positive permitted values. Loop over its possible largest realized element \(L\) and discard all larger entries. Place the diameter endpoints at \((0,0)\) and \((\sqrt L,0)\). Any further point with endpoint squared distances \(u,v\) lies in the common lens of the two closed discs of radius \(\sqrt L\), and must be
\[
 \frac1{2\sqrt L}\big(X,\sigma\sqrt H\big),\qquad
 X=L+u-v,\quad H=4Lu-X^2>0,\quad \sigma\in\{-1,1\}.
\]
In reflection mode a single site stands for both signs, so require \(H/L\) in the palette as well. Write \(K=\mathbb Q\) for the integer search and \(K=\mathbb Q(\sqrt d)\) otherwise. Two sites at an allowed squared distance \(c\) must satisfy
\[
 (X_i-X_j)^2+H_i+H_j-4Lc=2\sigma_i\sigma_j\sqrt{H_iH_j}.
\]
In particular \(H_iH_j\) must be a square in \(K\). This groups all sites of a potential solution in one square class, since all \(H_i\ne0\) and \(H_i/H_j=H_iH_j/H_j^2\). Filter first by the signed squarefree kernel of \(H_i\) over the rationals or of its rational norm in a quadratic field, then partition by the exact square test.

Create an edge if the mutual squared distance is in the palette and the two points do not form a collinear triple with either endpoint. In reflection mode require both mutual distances, for equal and opposite signs. Equal \(X\)'s are forbidden between two reflected pairs, which would give four collinear points. Checking the equal-sign pair with the endpoints suffices in this mode since \(0<X<2L\). An opposite-sign pair cannot align with either endpoint. Require a clique on 18 signed sites or nine reflected pairs, respectively, including at most 11 different labels over the diameter, all endpoint distances, all mirror distances if applicable, and all edges. Triples consisting entirely of further points can be ignored for exclusion. A surviving clique would require a separate check of those triples.

## Independent implementations

1. Oracle A in **lens.py** enumerates \(u\ge v\) and uses reflection across the perpendicular bisector to get the remaining possibilities. For one class representative \(A=H_i\), use coordinates \(x=2(u-v),\,y=2\sigma\sqrt{AH}\) in \(K\). Then \(16LA\) times the mutual squared distance is \(A(\Delta x)^2+(\Delta y)^2\). Determinants test alignment in these diagonally scaled coordinates. If \(z=a+b\sqrt d\) is a square in \(K\), the coefficients of twice its square root are integers. Indeed the root is integral, as \(z\) is integral, and the quadratic ring of integers is contained in \(\tfrac12\mathbb Z[\sqrt d]\). The two coefficients have squares \(2(a\pm\sqrt{N(z)})\) and \(2(a\mp\sqrt{N(z)})/d\). Enumerate these choices and check the square by multiplication. The integral palette uses a rational square-class filter first, so only rational roots are needed there. After repeated degree pruning a bitset search intersects the remaining neighbor sets and accumulates labels against earlier choices.
2. Oracle B in **eliminate.cpp** enumerates every ordered pair. For \(z=a+b\sqrt d>0\) and \(b\ne0\) the square test only needs a nonzero integer \(t\) such that \(t^2=2(a\pm\sqrt{N(z)})\). Necessity follows by taking the trace of a square root. Conversely \(t/2+(b/t)\sqrt d\) squares to \(z\). For rational \(z\), test whether \(z\) or \(z/d\) is a rational square. Instead of constructing any coordinates the program substitutes each palette entry \(c\) into the displayed mutual distance equation, checks its square and sign, and uses squared slope equalities for the endpoint tests. It branches on a degree ordering and propagates accumulated label requirements to future candidates. Its integer square test uses integer Newton iteration. The C++ runs enable undefined-behavior checking with immediate failure, including signed overflow. All intermediates are small for these boxes. For example, \(|L|,|u|,|v|\) in either real embedding are at most 48, hence \(|H|\le13\cdot48^2\), and \(|N(H_iH_j)|\le (13\cdot48^2)^4<2^{63}\). The few larger linear combinations in the edge equation are only squared once.

## Results and reproduction

| Palette | Reflection | Diameter choices | Classes of adequate size | Graph edges | Largest graph | Surviving classes |
|---|---|---:|---:|---:|---:|---:|
| Integers 1 through 48 | unrestricted | 48 | 569 | 123651 | 156 | 0 |
| \(d=2\), box 6 | unrestricted | 84 | 2915 | 527269 | 204 | 0 |
| \(d=3\), box 6 | unrestricted | 84 | 2439 | 370442 | 218 | 0 |
| \(d=5\), box 6 | unrestricted | 84 | 1794 | 247159 | 184 | 0 |
| \(d=2\), box 10 | required | 220 | 292 | 40634 | 74 | 0 |
| \(d=3\), box 10 | required | 220 | 151 | 18216 | 67 | 0 |
| \(d=5\), box 10 | required | 220 | 173 | 13860 | 50 | 0 |

The 960 choices across the seven runs give 8333 graphs and 1341231 edges in total. These counts include overlaps among palettes. **certificate.jsonl** records one line per run. Each line lists \(d\), the two coefficient bounds, a reflection flag, and the rows. Each row gives the two coefficients of \(L\), number of classes, number of edges, largest graph order and number of survivors. In the integer run the second bound is zero and \(d=2\) is unused for the palette.

Run **bash replay.sh** in this directory. The two implementations share no computational code or intermediate data. The shell harness compares all rows byte for byte between programs and against the saved output, in three modes. Each mode compiles the C++ oracle with a different optimization setting and runs Python isolated, isolated with optimization, or isolated with warnings treated as errors. Every executable and compiler invocation is bounded by a timeout with a five-second kill delay. The computations run synchronously. The replay writes only temporary build products and removes them on exit. Results are recorded in **verification.log**.

Both programs test polygons of orders 4, 6, 8 and 10 in both modes, giving eight positive controls. The ninth positive control accepts a nine-vertex clique at the label cutoff. Each polygon test rejects deletion of each possible nondiameter length and rejects two excess vertices, giving 28 negative controls. Each of the 36 edges in the nine-vertex clique is separately assigned a forbidden twelfth label, giving 64 negative controls total. Each mode passed all 64 and all nine positives in each implementation with byte-identical output.
