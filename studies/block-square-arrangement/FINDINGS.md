# The cost of reserving squares

A label with two cells needs either one row and two columns or two rows and one column. Pairing the two orientations saves a line on each axis. The same calculation works for arbitrary counts.

Set $p_i=\lceil2\sqrt{n_i}\rceil$ and let $o$ count the odd $p_i$. Reserving $\lceil\sqrt{n_i}\rceil$ rows and as many columns separately for each label costs exactly $\lfloor o/2\rfloor$ extra units of side. Its side is at most $4/3$ of the optimum. Every positive even number of labels with two cells each attains this ratio.

| Counts | Separate squares | Minimum side | What the example tests |
| --- | ---: | ---: | --- |
| 1, 2 | 3 | 3 | Side two has room by area alone. Either axis constraint on its own permits a placement. |
| 2, 2 | 4 | 3 | Side three is the first possible saving. |
| 3, 5 | 5 | 5 | The sum of the roots is below four, yet side four fails. No smaller side has this obstruction. |
| 12, 20 | 9 | 8 | Two ignored binary digits repair the preceding instance. |
| 1, 4 | 3 | 3 | The sum of the roots equals the side. Every positive integer scale works. |
| 3, 3 | 4 | 4 | On side three the sum of the roots is too large. No positive scale repairs it. |

## Which probability bound suffices?

On an existing square of side $s>0$, write $P_i=n_i/s^2$ for the probabilities of the distinct nonzero values. The largest constant that guarantees a placement for every such input without enlarging the square is

$$
\sum_i\sqrt{P_i}\le\frac{\sqrt3}{2}.
$$

The source uses $1/2$ with the option to add ignored digits. The stronger guarantee applies once the counts are integral on a square. It does not remove the need to put the original strings on a square in the first place.

On side $2m$, exactly $m$ labels of count three fit at equality. For $m\ge2$, one more label still fits by area but fails the line constraints. Its root sum is $\frac{\sqrt3}{2}(1+1/m)$. Taking $m$ through powers of two shows sharpness even on binary squares.

## Attribution

**N0.** Paper 7 supplies the line constraints and the construction with separate squares. **N1.** Bounding one rectangle by its side sum and balancing its sides are elementary integer arguments.

**N2 candidate.** The proposed extension combines the exact minimum with its sharp uniform threshold and an equivalence for padding by pairs of digits. The local comparison establishes a difference from the supplied proof and prior notes. Priority in the wider literature remains unverified.
