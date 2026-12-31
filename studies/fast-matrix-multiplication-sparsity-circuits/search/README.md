# Exact support search

Run `run.py` to regenerate the 84 seeded searches, `orbit_check.py` for the additional basis check and `audit.py` for a direct check of every saved seed and candidate. The first two scripts build temporary C++17 executables with native optimization. The third uses only the standard library. Raw files begin with the three flattening lengths. Each subsequent line gives one term in U,V,W order. Binary files use decimal masks with bit 0 first. Signed files use three space-separated vectors with comma-separated coordinates. Multiplicity is preserved. The two inputs remain independent for the polarized structured products. The oblique seed is a non-coordinate restriction representing ordinary 3 by 4 by 4 multiplication.

The walk follows [flip graphs for matrix multiplication](https://arxiv.org/abs/2212.01175). A 64-bit support represents a binary factor. Two disjoint 64-bit masks represent the positive and negative entries in characteristic three. Equal projective factors are indexed in collision lists, with exact comparison before each flip. When the first factors satisfy \(x_i=s x_j\), the replacements
\(y_i\gets y_i+t y_j\) and \(z_j\gets z_j-st z_i\) cancel their cross terms. A plus move splits two terms into three by the identity

\[
xyz+uvw=(x-u)yz+u(v+y)w+uy(z-w),
\]

where juxtaposition denotes an outer product. Zero terms are discarded. Periodic elimination in groups with a shared factor gives additional reductions. Matrix products also admit simultaneous changes of basis in adjacent modes. The last factor is transposed for this action and stored in output order.

Each binary candidate is tested for an integral lift at fixed support. Writing a nonzero coefficient as \(1-2b\) gives a linear system modulo four in the bits \(b\). A coordinate with \(m\) contributions and target \(e\) needs exactly \((m-e)/2\) negative products. After the first Hensel step, a Boolean solver branches on affine parities and propagates these exact cardinalities. It stops at a budget of 2048 nodes. Every successful lift is re-expanded over the integers. A failed lift only concerns that support. If necessary the characteristic-three walk starts from the signed seed lift or the direct decomposition. A residue certificate alone supplies no integer claim.

The objective orders candidates by number of terms and then total nonzeros. `summary.csv` includes the final local descent in its counters. `selected.csv` indexes the saved minima by field with seed and digest. The same coefficient list can represent multiple fields. Four workers completed 581,564,501 binary and 104,517,095 ternary walk flips in 12.509283965 seconds for the measured batch, excluding compilation. This wall time includes lift and local descent, while the throughput numerator excludes local descent. Timing is specific to that run.

## One-axis optimality

For a fixed binary scheme and one matrix dimension, let \(f(x)\) be the support cost of replacing a row by the combination indexed by \(x\). Let \(g(y)\) be the adjacent mode's cost for a column combination. A change of basis costs \(\sum_i f(x_i)+g(y_i)\) in these two modes with \(x_i\cdot y_j=\delta_{ij}\). Paired permutations leave this cost invariant. The branch search enumerates increasing subsets of rows. For a partial row matrix \(A\), greedy minimum-weight independent completion bounds the remaining row cost below. Each existing dual column must satisfy \(Ay_i=e_i\), so independent minima on those affine spaces are valid lower bounds. The remaining columns form a basis of the kernel of \(A\), bounded using another greedy independent completion. At a leaf the dual basis is unique. Pruning branches whose bound already meets the incumbent therefore preserves the minimum.

`orbits.csv` records the check of each of the 15 selected standard binary seeds after the walk. No single-axis invertible binary change lowers the resulting support. This leaves simultaneous changes of multiple axes, flips, alternative components and different cost objectives open.
