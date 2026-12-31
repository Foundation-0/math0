# An exact square for a block of digit differences

Paper 7 arranges equally likely strings in a square so that every row and every column sees at most one distinct nonzero block value. A placement exists on side $s$ if and only if the nonzero values, with multiplicities $n_i$, satisfy

$$
\sum_i\left\lceil2\sqrt{n_i}\right\rceil\le 2s.
$$

The equivalence holds for every finite list of natural numbers, including zero entries and the empty list. Unused cells represent the zero value. The result concerns the finite rearrangement inside the entropy lemma. It leaves the analytic inequality and the arithmetic conclusions of the paper unchanged.

## What the source uses

The source is *The Birch and Swinnerton-Dyer conjecture for abelian varieties over number fields*, 25 December 2026 edition, `build/main.tex`. The SHA-256 of the archived source is `a662cbbd56ad64324d16bd596c1aefd145dbedad208b189cec1fde0b36736ee4`. All line numbers refer to this edition.

| Lines | Role in the proof |
| --- | --- |
| 3849–3859 | The lemma labelled `lem:entropy` bounds the distance between observation flags by two conditional entropies. |
| 3908–3913 | Splitting the difference into blocks gives a sum of square roots of probabilities at most $1/2$. |
| 3914–3921 | For side $s=q^b$ the argument reserves $\lceil s\sqrt{P_i}\rceil$ rows and the same number of columns per nonzero value. Ignored digits allow larger squares. |
| 3923–3942 | The control uses the possible nonzero value in each row. The proof then exchanges the two axes. Rectangles preserve both requirements. |

The earlier analysis of this paper treated adaptive erasure and the energy comparison. It cited the entropy lemma as an input. The optimum for its square arrangement was absent from that analysis.

### Comparison with the other six manuscripts

The numbering follows the archive's two groups of four papers. The comparison uses selected statements and proof passages from the same edition.

| Paper | Source lines | Reason for selecting the grid problem |
| --- | --- | --- |
| 1, Artin holomorphy | 216–236, 1827–1842 | The support question involves smooth interpolation with infinitely many constraints. |
| 2, Synthetic arithmetic cohomology I | 837–866 | A prior analysis already investigated the triangle left by the forest formula. |
| 3, Synthetic arithmetic cohomology II | 30649–30698 | The manuscript proves the sharp precision bound and constructs the obstructing shear. |
| 4, Synthetic arithmetic cohomology III | 280–298, 21613–21631 | The volume comparison and cancellation step depend on arithmetic realisations. |
| 5, Synthetic arithmetic cohomology IV | 301–321, 5710–5728 | The factor two in the reduction bound comes from a stated cutoff on the modulus. |
| 6, Strong conjecture for elliptic curves | 14594–14623 | The tail bound uses an infinite sequence of weights attached to zeros. |

The square problem admits an exact finite converse with no assumptions on which distributions the arithmetic construction produces. This is the criterion used to select it.

## Proof of the minimum

For label $i$, let $r_i,c_i$ count the rows and columns that it uses. The two sets of projections are each disjoint across labels. Thus $n_i\le r_i c_i$ and both sums of line counts are at most $s$. Since $4r_ic_i\le(r_i+c_i)^2$, the integer $p_i=\lceil2\sqrt{n_i}\rceil$ is a lower bound on $r_i+c_i$.

Conversely, split $p_i$ into its two nearest halves. Their product is $\lfloor p_i^2/4\rfloor\ge n_i$. Give the longer half to the axis with the smaller running total. The totals start equal and stay within one unit. They sum to $\sum_i p_i$, so the larger one is $\lceil\sum_i p_i/2\rceil$.

Give every label fresh lines of the prescribed lengths. Choose any $n_i$ cells in their intersection. Each intersection is disjoint from all the others on both axes, and blanks fill the rest. Strings with the same value can be assigned bijectively to the cells for that value.

In `BlockSquare.lean`, `Line` permits a choice at each eligible position and `Paint` repeats this over rows. `paintCount` proves that all counts up to the rectangle capacity occur. `Picture` uses lists of row and column owners. A legal grid supplies these owners by reading the unique label on each used line. Empty lines may have arbitrary owners. The converse follows because a cell cannot have two common owners.

The lower bound is `charge`. The construction is `arrange`. Theorems `fits_iff` and `minimum` combine them. Since $2\lceil\sqrt{n_i}\rceil-p_i$ is zero or one according to parity, `save_iff` gives the saving stated in the findings. Each odd price is at least three. Thus $3o\le\sum_i p_i$, which gives the factor $4/3$.

## Why the uniform threshold is sharp

Put $R=\sum_i\sqrt{n_i}$. For every $n$ the price $p=\lceil2\sqrt n\rceil$ obeys $3p^2\le16n$. For $p\ge8$, use $3p^2\le4(p-1)^2<16n$. For $p<8$, it suffices to check $n<10$, since $3\cdot7^2<160$. At $n=3$ equality holds.

Consequently $\sum_i p_i\le4R/\sqrt3$. The condition $R\le s\sqrt3/2$ suffices. The family of counts equal to three in `sharpUniform` defeats every rational enlargement of the constant. By density it also defeats every larger real constant.

If $R\le s$ and the test fails, then $3(2s+1)^2\le16s^2$. This excludes $s=0,1,2,3$. For counts $(3,5)$ the prices are four and five. The bound $12(\sqrt3+\sqrt5)^2\le189<192$ proves strict room at side four. It follows by expanding $(4\sqrt3-3\sqrt5)^2\ge0$. Theorems `smallSide` and `strictFour` certify minimality.

## When adding digits works

Starting on side $s$, scale by a positive integer $t$. Each count becomes $t^2n_i$ and the side becomes $ts$. Adding $2j$ ignored digits from an alphabet of size $q$ gives $t=q^j$. For every $q\ge2$, some such scale works if and only if

* $R<s$, or
* all $n_i$ are squares and $R\le s$.

The same condition characterises success at every sufficiently large integer scale. The formal statements are `digits_iff` and `eventually_iff`. The case $q=1$ cannot repair $(3,5)$ on side four.

For necessity, write $p_i(t)=\lceil2t\sqrt{n_i}\rceil$. Feasibility forces $2tR\le\sum_i p_i(t)\le2ts$. At $R=s$ every term must be exact. A rational square root of a natural number is integral. The proof `squareDescent` reduces the denominator by taking a remainder. Square counts with roots summing to at most $s$ work at every scale.

For sufficiency under strict inequality, round each $2t\sqrt{n_i}$ up at a total cost of at most $k$, the list length. If $R^2\le A/B<s^2$ with positive integer $B$, then $s-R\ge1/(2Bs)$. Thus $t\ge Bs^2k$ suffices. This convenient bound in `padBound` can exceed the first working scale. The exact test at each scale gives the least admissible digit count.

### How the proof avoids real arithmetic

`MassLE ns A B` tests the inequality $BR^2\le A$ by quantifying over natural $x,y$ and all natural weights $w$ with $yw(n)^2\le xn$. It requires $By(\sum_i w(n_i))^2\le Ax$. The real inequality implies these tests by summation. Conversely use $x=d^2$, $y=1$, $w(n)=\lfloor d\sqrt n\rfloor$. After division by $d$, the sum misses $R$ by at most $k/d$.

This last interpretation in real numbers is a written argument. Lean proves the universal statements directly for the integer tests. In particular `envMass` bounds the squared sum using exact diagonal terms $4t^2 n_i$ and cross terms $2p_i(t)p_j(t)$ for $i<j$. Equality with the squared total price forces every diagonal term to be exact. This yields the converse in `padCases`.

## Why each condition matters

Working back from the row control gives six tests for the construction.

| Question | Operation | Threshold | Choice | Boundary test |
| --- | --- | --- | --- | --- |
| Why both axes? | Read the label on a line | One distinct nonzero value | Exchange axes | Counts $(1,2)$ fit side two with either condition alone. |
| Why count lines? | Project the occupied cells | $n_i\le r_ic_i$ | Blank positions are free | Area alone accepts that same impossible instance. |
| Why rectangles? | Minimise $r_i+c_i$ | $p_i$ | Swap the sides | Two counts of two save one line per axis. |
| Why balance globally? | Add the longer half to the shorter total | Difference at most one | Break ties either way | Identical orientations for two $1\times2$ rectangles need four columns. |
| Why a stronger probability test? | Bound each price | $3p_i^2\le16n_i$ | Choose the multiplicities | Repeated threes attain the limiting obstruction. |
| Why permit padding? | Scale both axes | $R<s$ or exact square counts that fit | Choose the digit base | $(3,5)$ needs another binary pair. $(3,3)$ on side three never works. |

## Independent checks

`python/cells.py` enumerates every array over three labels and a blank through side three. It also fills balanced rectangles and bounds roots by integer intervals. `python/frontier.py` enumerates disjoint projections of cell subsets. It minimises columns over possible row budgets and bounds roots using rational iteration. Neither imports the other or any shared project code.

Both programs check 4,845 nondecreasing lists with zero to four entries from 0 through 15, at each side from 0 through 16. Of 82,365 decisions, 32,179 fit. Separate squares miss 2,254 of these. Another 1,671 decisions fail initially and admit padding.

The result digest includes seven scales per list. The independent column search covers scales one through three. Larger scales use the proved line bound and balanced halves.

The checks include the boundary families and the arithmetic used in the proofs. They provide finite tests. Lean supplies the universal quantifiers. The saved output in `python/expected.txt` must match both programs in normal, optimised and warnings-as-errors runs.
