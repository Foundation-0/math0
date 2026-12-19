# 5-adic Tropical Farkas Alternative & Exact Gaussian Factorization

## What is proved

For $f(X)=X^2+1$ over the 5-adics, the Hensel lift starting at $2 \bmod 5$ is unique at every stage. The representative $r=280182$ satisfies

$$280182^2+1 = 40193\cdot 5^9,\qquad 40193\equiv 3\pmod 5,$$

and in the Gaussian integers the exact factorisation is

$$280182+i=(2+i)^9(-103+172i),\qquad 280182-i=(2-i)^9(-103-172i).$$

At the prime $(2-i)$ the orders of $(r-i,\ r+i)$ are $(9,0)$; at the conjugate prime they reverse. The compatible infinite lift $i_5\equiv 2\pmod 5$ makes $-1$ a square in $\mathbb Z_5$, which rules out a compatible total ring order on $\mathbb Z_5$ (squares would be nonnegative). A finite congruence alone leaves this argument incomplete; the infinite lift is what closes it.

## The tropical alternative

Let $A_{ij}=v_5(M_{ij})$, $c_j=v_5(b_j)$, with $\infty$ for zero. Seek nonnegative heights $x_i$ (allowing $\infty$) for which every column minimum equals $c_j$ with at least $d$ hits at each finite target. Define the row-wise lower envelope

$$L_i=\max\bigl(\{0\}\cup\{c_k-A_{ik}: c_k,A_{ik}<\infty\}\bigr).$$

Every feasible vector dominates $L$, and $L$ itself satisfies all lower inequalities. Exactly one of the following holds:

1. Every finite target has at least $d$ hits at $L$. Take $x=L$.
2. Some finite column $j$ has fewer than $d$ possible hits. The deficient column together with row-by-row blocking constraints certifies that no choice of heights can work.

The Python verifier checks both directions exhaustively over all 1,458 small two-by-two cases with entries in $\{0,1,\infty\}$ for $d\in\{1,2\}$, plus 512 seeded random cases including actual linear images, 16 strict cancellations, and 256 matched feasible/infeasible pairs. A forged separator is rejected.

## Files

- `TropicalFarkasZ5.lean` — the alternative theorem (`alternative`) and the exact extra-digit computation (`extraDigit`), proved in Lean 4.33.1 with no `sorry` and no custom axioms. `alternative` uses the standard axioms `propext`, `Classical.choice`, `Quot.sound`; `extraDigit` is a finite `decide +kernel` check using no axioms.
- `verify_tropical_farkas_z5.py` — independent Python replay of the Hensel lift, Gaussian factorisation, and the exhaustive/random tropical feasibility audit. Standard library only.

## Verification

```
python3 -I -B verify_tropical_farkas_z5.py
python3 -I -O -B verify_tropical_farkas_z5.py
python3 -I -B -W error verify_tropical_farkas_z5.py
```

All three modes exit 0 with identical stdout. The Lean module builds with `lake build` and passes `leanchecker --fresh`.
