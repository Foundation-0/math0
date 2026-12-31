# An exact upper bound A(27,6,11) <= 65719 for binary constant-weight codes

## Statement

A binary constant-weight code of length n, weight w and minimum Hamming
distance d is a family of w-subsets of an n-set in which any two distinct
members differ in at least d positions. A(n,d,w) is the largest possible
size of such a family. This note proves, with every step carried out in
exact integer and rational arithmetic,

    A(27,6,11) <= 65719.

The ordinary Delsarte linear program gives 66079. Kang, Kim and Toan
obtained 66078 by adding constraints to that program (Theorem 22), and
Brouwer's table lists their bound.

The bound proved here improves that entry by 359. The single-set
calculation below gives 65756, so combining it with the disjoint-pair
calculation saves a further 37. At M = 65720 the combined necessary
condition fails by exactly 531063658125/1156.

## The Johnson scheme and the distance distribution

Write words as 11-subsets of a 27-set and measure distance by the Johnson
distance s(X,Y) = |X \\ Y|, which ranges from 0 to 11. Minimum Hamming
distance 6 means minimum Johnson distance 3, so two distinct codewords
share at most 8 points.

The distance-s graph of the Johnson scheme J(27,11) has eigenvalue

    E_s(j) = sum_i (-1)^i C(j,i) C(11-j,s-i) C(16-j,s-i)

on its j-th eigenspace, for j = 0 to 11, and v_s = E_s(0) = C(11,s)C(16,s)
counts the words at distance s from a fixed word.

The empty code satisfies the bound. For a code of size M > 0 let B_s be
the number of ordered codeword pairs at distance s, divided by M.
Then B_0 = 1, B_1 = B_2 = 0 and the B_s sum to M.
The Delsarte quantities

    D_j = sum_s E_s(j) B_s / v_s

are nonnegative. The scripts check this through the symmetric kernels
K_j(X,Y) = E_{s(X,Y)}(j) / v_{s(X,Y)}.

For words X and Y at distance s, the four regions defined by their
membership have sizes 11-s, s, s and 16-s. An intermediate word Z
selecting u, a, b and d points from these regions has distances 11-u-a
from X and 11-u-b from Y. The number of such Z is the product of the
four binomial counts, summed over u+a+b+d = 11.

This count evaluates every entry of the kernel square. Both checkers
verify K_j² = λ_j K_j for each j and each distance, with
λ_j = C(27,11) / (C(27,j) - C(27,j-1)) > 0. Thus for the indicator c of a
code, M D_j = cᵀ K_j c = ||K_j c||² / λ_j >= 0.

The scripts also check all 144 orthogonality identities. The sum
sum_s E_s(j)E_s(j')/v_s is zero off the diagonal and equals λ_j on it.

## A dual vector and the linear programming ceiling

The scripts use the explicit nonnegative multipliers

    y = (0, 1768/95, 15232/95, 16016/19, 56875/19, 141960/19, 248768/19,
         289432/19, 180895/19, 0, 0, 16744),

indexed by j = 0 to 11. Their sum is 66078 and they satisfy
v_s + sum_{j>=1} y_j E_s(j) = 0 for every s = 3 to 11.

Multiplying the definition of D_j by y_j and summing gives

    sum_{j=1}^{11} y_j D_j = 66079 - M,

because the coefficient of B_0 is the multiplier sum 66078 and the
coefficient of each B_s with s >= 3 is exactly -1. Nonnegativity of every
D_j and every y_j forces M <= 66079.

The second checker solves for a feasible primal distribution with the
same objective, so 66079 is the exact ordinary LP optimum. This ceiling
excludes every larger size and is one word above the published table entry.

## Two moment counts over 8-subsets

Let C = C(27,8) = 2220075 and pick a uniformly random 8-subset S of the
ground set. Let X count the codewords containing S. Each word contains
C(11,8) = 165 of the C 8-subsets, so E[X] = 165M/C.

For the second moment, pick a second 8-subset T uniformly among the
C(19,8) = 75582 8-subsets disjoint from S, and let Y count the codewords
containing T. The marginal of T is uniform, so E[Y] = E[X].

For a word pair at distance s the number of 8-subsets inside both words is
C(11-s,8), and the number of ordered disjoint pairs (S,T) with S in the
first word and T in the second is

    P_s = sum_i C(11-s,i) C(s,8-i) C(11-i,8).

Both counts expand in the eigenspace basis. With

    f_j = C(11-j,8-j) C(19-j,3) (C(27,j)-C(27,j-1)) / C(27,11),
    g_j = f_j (-1)^j C(8,j) / C(19,j),

the finite identities sum_j f_j E_s(j) = v_s C(11-s,8) and
C(19,8) sum_j g_j E_s(j) = v_s P_s hold for every s = 0 to 11.

Summing them against B_s/v_s gives E[X^2] = (M/C) sum_j f_j D_j and
E[XY] = (M/C) sum_j g_j D_j. Since f_0 = g_0 = 165^2/C, the j = 0 term is
exactly the squared mean, so centering deletes it:

    Var(X) = (M/C) sum_{j=1}^{8} f_j D_j,
    Cov(X,Y) = (M/C) sum_{j=1}^{8} g_j D_j.

The scripts verify all 24 identities at (27,11,8) and brute-force the same
formulas on small schemes by direct enumeration.

## The combined multiplier

For a real parameter t the combination (1-t)Var(X) + (t/2)Var(X+Y) equals
Var(X) + t Cov(X,Y), because X and Y have the same law. For t in [0,1]
both coefficients are nonnegative.

The combination is bounded above by

    Var(X) + t Cov(X,Y) = (M/C) sum_{j=1}^{8} (f_j + t g_j) D_j
                         <= (M/C) H(t) (66079 - M),

where H(t) = max_{1<=j<=8} (f_j + t g_j)/y_j uses the dual identity and
D_j >= 0.

Each ratio is linear in t, so H is a convex piecewise linear function. At
t = 19/68 the maximum is H = 800/86411, attained at both j = 1 and j = 2,
with slopes g_1/y_1 = -1280/289731 < 0 and g_2/y_2 = 140/96577 > 0.

For t < 19/68 the j = 1 ratio already exceeds H(19/68), and for t > 19/68
the j = 2 ratio does, so t = 19/68 is the unique global minimizer of H
over all real t. No other multiplier gives a smaller max ratio.

## Integer variance floors and the exclusion

If Z is an integer random variable with mean u = k + r, where k is an
integer and 0 <= r < 1, then E[(Z-k)(Z-k-1)] >= 0 because the product of
two consecutive integers is nonnegative. Expanding gives Var(Z) >= r(1-r).

Here X has mean 165M/C with fractional part a/C where a = 165M mod C, and
X+Y has mean 330M/C with fractional part b/C where b = 330M mod C.
Therefore every code of size M must satisfy

    (1-t) a(C-a) + (t/2) b(C-b)  <=  H C M (66079 - M),

with t = 19/68 and H = 800/86411. Multiplying both sides by 691288 clears
all denominators and lets us evaluate the inequality using integers.

At M = 65720 the two sides differ by exactly

    floor side - bound side  =  531063658125/1156  >  0,

so size 65720 is impossible. Direct evaluation shows the inequality fails
for every M from 65720 to 66079, and the dual ceiling excludes everything
above 66079. Hence A(27,6,11) <= 65719.

At M = 65719 the inequality still holds, with gap -180924915600/289.
Setting t = 0 keeps only the single-set count and gives the baseline
65756. Including the disjoint-pair count lowers that bound by 37.

## Optimality of the multiplier

The scripts scan all 7807 reduced fractions p/q in [0,1] with q <= 160.
For each one they compute H(p/q) exactly and the best bound it certifies
with the same necessary condition.

The best bound in the scan is 65719, with 48 ties including 19/68 and
5/18. The worst is 65798 at t = 1. The second checker compares the affine
ratios at 0, 19/68 and 1 to prove that ratio 1 controls H on the first
interval and ratio 2 on the second.

The gap is then affine in t on each
interval. At all three endpoints it is nonpositive for every M from 1 to
65719, so no real t in [0,1] improves the bound by this condition.

## Verification

The primary checker verifies the target kernel squares, the supplied dual,
the moment identities, the multiplier and the size exclusions in exact
arithmetic. It compares the canonical certificate with the file on disk.
The universal variance inequality follows from the consecutive-integer
product above, which the scripts exercise on finite samples.

The second checker uses integer pairs, an inclusion-kernel inversion for
the eigenvalues and a separate count for the kernel squares. It fixes a
nine-column dual support and solves for its coefficients, then recovers
the moments by orthogonal projection. It shares the problem parameters
and expected results with the primary checker and runs without reading
its source, output or certificate.

The mutation suite changes computed quantities, domains and witness data
while preserving the acceptance predicates; one bookkeeping mutant changes
only an internal identity counter. Separate probes cover source lint,
claim text, argument refusal and unexpected exceptions.

The Lean 4 file proves 15 theorems about the cleared integer inequalities
using kernel decide. `lean A27_6_11.lean` kernel-checks the file, and the
fresh replay commands in README.md re-check every proof term in a new
kernel environment (Lean 4.37.1).

The R4 runner executes the three computational scripts in standard,
optimized and warnings-as-errors modes and requires byte-identical output.

## References

P. Delsarte, An algebraic approach to the association schemes of coding
theory, 1973.

A. Schrijver, New code upper bounds from the Terwilliger algebra and
semidefinite programming, 2005.

B. G. Kang, H. K. Kim and P. T. Toan, Improved Linear Programming Bounds
on Sizes of Constant-Weight Codes, 2011.
[Theorem 22](https://arxiv.org/pdf/1108.5104#page=6).

A. E. Brouwer, [table of binary constant-weight codes](https://aeb.win.tue.nl/codes/Andw.html).
