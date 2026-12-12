# Orthogonality loss in a regular graph

Join two 16-vertex cliques by a perfect matching, pairing vertex $i$ with
$i+16$ for $0 \le i < 16$. Every vertex has degree 16. A whole clique has
cut ratio $1/16$. With $J$ the all-ones matrix, the diagonal blocks of $A$
are $J-I$ and the off-diagonal blocks are $I$. On vectors $(u,u)$ the
action reduces to $J$, and on $(u,-u)$ to $J-2I$. Thus the spectrum is
$16,14,0^{(15)},(-2)^{(15)}$ and $\lambda_2=14$. The lower Cheeger bound
gives $h\ge(16-14)/32=1/16$, so this cut minimizes the ratio.

Start with $+1$ on the first clique and $-1$ on the second. Exactly,
$(A/16)^t$ multiplies this vector by $(7/8)^t$. The constant mode has
multiplier 1. Repeated products can introduce a constant component that
eventually dominates the shrinking signal.

## Experiment

Compute 460 products by $A/16$ without intermediate normalization. Within
each row, start at zero, add neighbors in ascending vertex order with
round-to-nearest, ties-to-even after each addition, then divide by 16.
The first clique adds its partner last, the second adds it first.
All coordinates in a clique stay equal. Denote the two values by $a,b$.
The mean is $(a+b)/2$. For the deflated trajectory, after each product
subtract the exact rational mean and round the centered coordinates to
the working precision.

The adjacency Rayleigh quotient of the stored coordinates, evaluated
over the rationals, is

$$
R=\frac{16(a+b)^2+14(a-b)^2}{(a+b)^2+(a-b)^2}.
$$

| Arithmetic | First nonzero mean | Last zero mean | Raw $R$ at 460 | Deflated $R$ |
|---|---:|---:|---:|---:|
| binary32 | 21 | 295 | $15999/1000 < R < 16$ | 14 |
| binary64 | 42 | 155 | $15999/1000 < R < 16$ | 14 |

Rounding sometimes restores a zero mean temporarily. Both final raw
states retain a nonzero balanced component. Centering even the final
state recovers 14. These witnesses depend on the stated summation order.

## Reproduction

Run `python3 -I -B drift.py`. The producer performs individual row sums
on the entire graph and evaluates the quotient directly from its edges.
An independent replay reduces the walk to the two clique coordinates,
uses integer units of $2^{-192}$, and rounds significands to 24 or 53
bits by quotient, remainder and parity. It checks that every nonzero
quantity stays in the normal range and that divisions are exact at this
scale. Verification compares both trajectories after every product,
checks both exact spectral quotients and rejects single-bit mutations
of each stored integer.

`data/drift.jsonl` stores the final coordinate pairs in these integer
units. Each Rayleigh pair gives the reduced numerator and denominator.
Run `python3 -I -B drift.py --generate` to rebuild the records.
