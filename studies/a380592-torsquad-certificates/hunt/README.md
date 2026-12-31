# Exact point searches on 10 modular families

Reproduce from the project root with GCC, 64-bit Linux, GMP development headers and Python 3.11 or later. The two C11 filters run serially. The search writes to a temporary directory here so the committed witnesses stay unchanged. Its original timing log was not included in this checkout.

```sh
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1
result_dir=$(mktemp -d)
python -I -B -W error hunt/run.py "$result_dir"
cmp "$result_dir/hunt_curves.json" hunt/hunt_curves.json
python -I -B -W error verify_torsquad_exact.py hunt/hunt_curves.json
```

**Scope.** The N0 baseline consists of the published records. This is a targeted replication and bounded search. A match in the archived hunt is a lower bound on one curve. No strict improvement or novelty of a curve is claimed. Search limits cannot bound the rank from above. The verifier checks the selected coordinates directly. No analytic scores enter the result.

## Models

Each ID is `hunt-m-parameter`. Calling `families.row(m,parameter)` reproduces the curve and marked torsion data. The search processes one field at a time. All specialization and square-root computations use integers and fractions.

* For 11, 13, 14, 15, 16 and 18 use [Sutherland and van Hoeij's optimized equations](https://math.mit.edu/~drew/X1_optcurves.html) and their individual `X1optN.txt` maps. The parameter is rational x, except that for 15 a negative parameter denotes rational y. Solve the remaining quadratic by taking the positive formal coefficient of the square root in its discriminant. With the chart values r,s, the coefficients are `[1+s-rs, rs(1-r), rs(1-r), 0, 0]`. The marked point is the origin in affine coordinates.
* 210 and 212 use the same source for 10 and 12. Completing the square in y and shifting the known order-two root to zero leaves a quadratic factor. Adjoining its discriminant's square root provides a second order-two point. The search takes the resulting quadratic fields, omitting rational or degenerate specializations.
* 36 uses the parameter v from [Rabarison, §4.9](https://www.impan.pl/shop/en/publication/transaction/download/product/82420). For the unscaled Tate model use the second linear factor of the 3-division polynomial, with root `-4(3v²-6v+4)(3v²+4)/(27(v-2)^4)`. Recover its ordinate by exact square root over the field with d = −3.
* 44 uses `a=2t, b=1+t², c=1-t²` and `y²=x(x+a²)(x+b²)`. Since `b²=a²+c²`, ab and −a²+iac provide abscissas of two order-four points over the Gaussian rationals.

## Searches and limitations

For 11, 13, 14 and 18 the chart inputs were chosen by solving the quadratic discriminant condition for [Dujella's listed field](https://web.math.pmf.unizg.hr/~duje/tors/torsquad.html) at small rational height. For 15 the search includes the listed field at y = −8/5 and all reduced positive x of numerator and denominator at most 6. For 16 the parameters include the listed field and a lower-height example motivated by [Halbeisen et al., §6.1](https://arxiv.org/abs/2106.06861). The four product groups use coprime, distinct numerator and denominator from 1 through 12. The exact bounds are in `run.parameters`.

* **Lattice search.** For the cyclic groups except 16 form the integer span of the nonzero torsion abscissas and their products by an integral basis element of the field. Bézout elimination and exact Gauss reduction give two generators U,V. The chosen metric divides by the abscissa of twice the marked point. For each denominator k, test `x=(iU+jV)/k` in a bounded rectangle. At split primes with invertible denominators the discriminant of the quadratic in y must be a square. The allowed i for fixed j are shifts of a periodic bit mask. The C implementation intersects the masks in blocks of 64. Python lifts the survivors exactly. For 18, also try the conjugated 2-isogeny suggested by [Bosman et al., §4.6](https://web.math.pmf.unizg.hr/~duje/pdf/ranknf.pdf#page=14). In coordinates centered at the order-two point, write `Y²=X(X²+aX+b)`. Try `a·conjugate((X+a+b/X)/(-2a))` as a new centered abscissa and retain only exact lifts.
* **Rational and twist search.** For 16 and the product groups, normalize to `Y²=X(X²+AX+B)` with integral A,B by completing the square, translating and scaling. Try `X=s(u/v)²` with bounded squarefree classes s supported on primes dividing BD, where D ranges over 1 and the field radicand. Check that `D(s³u⁴+As²u²v²+Bsv⁴)` is square. C sieves with 16 small primes and checks survivors using GMP. Each accepted abscissa is mapped to the original model and lifted there. Bounds on the search box and the classes are heuristic.
* **Selection.** Rank candidate columns are selected using exact split-prime reductions and a small auxiliary prime. Verify the full torsion and independence again for every improving witness. Keep the first witness attaining the largest certified bound in each family. The `lifts` count in the regenerated `hunt.log` includes torsion, repetitions and successful secondary lifts. The `nonsingular` count records chart inputs surviving the specialization and discriminant checks, without any quotient by isomorphisms. The log's monotonic wall time includes C compilation and the searches.
