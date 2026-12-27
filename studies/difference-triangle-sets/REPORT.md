# Constructing and checking the rulers

A difference triangle set with parameters \((n,k)\) has \(n\) rows of \(k+1\) strictly increasing integers. Each starts at zero. Subtract every earlier mark from each later one in the same row. All \(nk(k+1)/2\) answers must be different across the family. The largest mark is the scope. Write \(m(n,k)\) for the least possible scope.

## Reserve the ends of each row

The December [results list](https://beatarxiv.org/) describes constructions in which the four outer distances of each row together cover a final interval. The search here also fixes an initial interval for the two outer gaps.

For a target scope \(M\), start a row with the four marks \(0,a,L-b,L\), where \(L=M-c\). Two of the distances are \(a,b\). Subtracting the other four distances from \(M\) gives

\[
c,\quad c+a,\quad c+b,\quad c+a+b.
\]

Choose \(a<b\). Use each gap from 1 to \(2n\) once and each offset from 0 to \(4n-1\) once. This is an exact cover problem. The search chooses an uncovered value with the fewest remaining ways to cover it, tries a frame of four marks and backtracks on conflicts.

For instance, the first row in the six ruler example ends at 138 and has outer gaps 6 and 12. Its four long distances are 138, 132, 126 and 120. Relative to 143 the offsets are 5, 11, 17 and 23. Across the six rows these groups cover 0 through 23 exactly.

This places the shortest \(2n\) and longest \(4n\) distances. It also fixes the sum of the final marks. Summing the four offsets over each row gives \(4\sum c+2\sum(a+b)=2n(4n-1)\). Since \(\sum(a+b)=n(2n+1)\), the total length is \(n(M-n+1)\). These restrictions guide the search. The validity checks use the original definition.

## Fill the interiors

A new mark must avoid occupied distances and the midpoints of two existing marks. For the first few rows, sample legal completions. For each unfilled row, count places that avoid the occupied distances to its four fixed marks. This estimate includes midpoints, which the search rejects before placing a mark.

Score a completion by multiplying those counts and their minimum. Some runs also multiply by \((1+s/M)^e\), where \(s\) is the span of the added marks. This favours more widely spaced interior marks. Only the ranking of trial rows uses floating point.

For the remaining rows, list legal completions up to a fixed limit. For each distance, store a bit mask of completions using it. Branch on the shortest list. Once a completion is selected, remove every choice in the other lists that shares one of its distances. Backtrack if a list empties. Exhausting these lists would only rule out the choices retained for that restart.

## Reproduce a search

Each line of [restarts.txt](restarts.txt) gives \(n,k,M\), the seed, restart number, sample count, number of rows left for joint search, two stream offsets, a row order, a list limit and \(e\). Offsets count outputs of the 32 bit Mersenne Twister. The [C++ replay](src/replay.cpp) reconstructs the successful restart and skips the unsuccessful ones.

For a letter order, start the frame search at the first offset and resume the interior search at the second. The letters select frame indices starting at zero for `a`. For `shuffle`, generate the frames from the seed and shuffle them using a new stream seeded with 100000 times the seed plus the restart number. Neither format supplies interior marks.

## Check the claim

The [C++ checker](src/check.cpp) marks a slot for every positive distance. The [pair oracle](src/direct.py) records the two endpoints and row of each difference. The [shift oracle](src/shifts.py) represents each ruler by an integer with one bit per mark. For every positive shift through the scope, it counts the bits common to each ruler and its shifted copy, then sums over rulers.

A common bit at shift \(d\) corresponds to one pair at distance \(d\). A sum above one is a collision. Both Python programs check dimensions, order, normalization, the exact maximum, the pair total and the strict comparison. Each has its own parser and constants.

The [negative tests](src/tamper.py) alter one file at a time. They cover malformed text, row counts, widths, origins, order, scope and duplicated rulers. Two further changes preserve the shape and maximum but force a collision within one row or between rows. The tests require rejection for the expected reason in both cases.

## Formal proof

[Triangles](lean/Triangles.lean) defines the distances by subtracting each mark from every later mark in the row. It joins the lists without removing duplicates. The proposition `DTS` requires the shape, the exact scope, the expected count and a list with no repetitions.

For speed, an integer encodes a proposed position for each distance in ten bits. The kernel checks that looking up each successive distance returns the corresponding position, starting at one. The induction in `positions` proves that a repeated distance would need two different positions. The table itself needs no trust.

Each theorem states that a family exists at the given scope and that the scope is smaller than the comparison number. [The binding check](src/bind.py) matches the Lean literals to the text files and the comparison numbers to the snapshot. Publication history remains a separate source check.
