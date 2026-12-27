# How the rulers fit

A row with eight gaps contributes 36 distances. Choosing its marks from left to right makes the short distances easy to use. It leaves very few ways to place the last marks without a collision. Two constructions handle that constraint differently.

## Reserve the longest distances

Write the four outer marks as \(0,a,L-b,L\). Their six distances consist of \(a,b\) and

\[
 L,\quad L-a,\quad L-b,\quad L-a-b.
\]

For scope \(M\), put \(t=M-L\). Counting down from the top turns the four large distances into offsets \(t,t+a,t+b,t+a+b\). Choose those groups to cover \(0,\ldots,4n-1\) once each. Also require the \(2n\) small gaps to be distinct. This reserves the four longest cross distances of each outer pair before the interior search begins.

The [eight rulers of scope 392](data/n8k8.txt) give a concrete example. In the first row, the outer marks are 0, 12, 373 and 392. They take 12 and 19, then 361, 373, 380 and 392. Across the eight rows the four long distances per row fill 361 through 392. The small gaps include 19, outside the first 16 integers.

The interval construction in Section 2 of the [December note](https://aixiv.online/pdf/2612.07819) also fills the first \(2n\) integers with the small gaps. Allowing other small gaps changes which interior positions can coexist. If \(G\) is the small gap set and \(S\) the sum of the row lengths, summing the four long distances gives

\[
 4S=\sum_{d=M-4n+1}^M d+2\sum_{g\in G}g.
\]

For the eight rows, the two sums before doubling the second one are 12,048 and 174. Hence \(S=3099\). A larger sum of the small gaps allows longer rows on average at fixed scope. This identity describes the trade, without implying that every choice of gaps can be completed.

Each interior point \(x\) needs four unused distances to the outer marks, then one distance to every earlier interior point. The search samples ways to fill a row. It favours choices that leave room for the others. In most runs, a distance becomes more expensive when many sampled rows need it. In the remaining runs the score counts available positions.

For the last few rows the program lists candidate completions. Choosing one removes every candidate in another row that shares a distance. The next row has the fewest surviving choices. Lists and search time are bounded. A failed search gives no lower bound.

## Cut a circle at its widest gap

Four improvements use a variant of the construction on pages 7 to 10 of [Shearer's report](https://web.archive.org/web/20240309100630id_/https://dominoweb.draco.res.ibm.com/reports/rc24623.pdf). A modular ruler has distinct directed differences modulo \(v\). Start with one of the report's bases from Tables 1 and 2. Translate and multiply by a unit, then sort its residues \(b_j\).

Choose distinct slopes \(a_j\) modulo a prime \(p\) and a coefficient \(c\). On a circle of size \(pv\), let row \(t\) have marks

\[
 b_j+v\big((c a_j^2+t a_j)\bmod p\big).
\]

Equal directed differences reduce modulo \(v\) to the same ordered pair of columns. Comparing the lifts modulo \(pv\) then gives \((t-u)(a_j-a_i)=0\pmod p\). Since the slopes differ, the rows coincide as well.

Cut each circle in its largest empty arc and translate the next mark to zero. This preserves all directed residues and leaves a span equal to the circumference minus that gap. For 12 rows with nine gaps, keep the 12 shortest of 13 rows. The longest retained span is 745.

For 12 rows with eight gaps, use 11 rows modulo \(11\cdot80\). The base has distinct residues modulo 10. No difference of those 11 rows is divisible by 10, so a nine-mark ruler scaled by 10 supplies row 12. Its length is 440. The other rows set the scope of 586.

The [recipes](construction/recipes) record the chosen bases, coefficients and slopes. The other 30 recipes omit all interior marks of three rows apiece. Replay reconstructs those rows by trying marks in increasing order.

## How far from optimal

Counting pairs forces \(M\ge D=nk(k+1)/2\). A second count can improve this. Choose \(h\le\lfloor(k+1)/2\rfloor\) and take every pair whose indices differ by at most \(h\). There are \(Q=n\sum_{i=1}^h(k+1-i)\) such pairs, so their distances sum to at least \(Q(Q+1)/2\).

For a fixed step \(i\), telescoping on one row gives \(iL\) minus the distances from either end to its first \(i-1\) interior neighbours. The \(2n(i-1)\) subtracted distances across all rows are distinct. Also the row lengths are distinct. With \(T(z)=z(z+1)/2\) we obtain

\[
 T(Q)+\sum_{i=1}^h T(2n(i-1))\le T(h)\,[nM-T(n-1)].
\]

For eight rows and eight gaps, choosing \(h=2\) gives \(Q=120\) and \(M\ge312\). Shearer's archived lower table gives 327. The scope 392 is 65 above that published lower bound. The 104 unused distances count holes in this particular family. They measure a different quantity from the 65-unit gap between bounds.

## Cyclic shifts

Place ones at the marks in a binary word of length \(2M+1\). Positive differences lie between 1 and \(M\), and negative ones reduce to residues from \(M+1\) through \(2M\). Two overlaps at the same shift would repeat a directed difference. Thus any two distinct words overlap at most once per shift, as does a word with any nonzero shift of itself.

These are optical orthogonal codes of weight \(k+1\). The verification also counts overlaps directly for every shift. The corresponding lengths are consequences of the same families and are counted once with their triangle sets.
