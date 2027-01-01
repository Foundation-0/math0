# Signed split-shift flow on a finite ring

This Lean study proves that every orbit starting with rational values enters a cycle. On seven sites, a state involving $\sqrt{17}$ gets closer to a cycle every three steps without ever repeating, even up to rotation.

## The rule

Each site compares its value with its right neighbour. It sends the smaller value to the left and the remaining excess to the right. All sites update together. With indices taken modulo the ring size, the new value at site $i$ is

$$
(Tx)_i = \min(x_{i+1},x_{i+2}) + \max(x_{i-1}-x_i,0).
$$

Values can be negative. Their sum stays constant. For example, $(0,0,3,2,1)$ becomes $(1,2,1,1,1)$. The smallest sum of two non-adjacent entries rises from 1 to 2.

## What the proofs cover

[SignedSplitShiftFlow.lean](SignedSplitShiftFlow.lean) contains 141 theorems and uses only Lean's implicit `Init`. The [proof notes](PROOF.md) give the arguments and the hypotheses for both seven-site families.

| Result | Lean theorem |
| --- | --- |
| The minimum sum over any fixed number of non-adjacent sites never decreases on integer inputs. | `Flow.Lj_mono` |
| Every integer or rational orbit enters a cycle. | `Flow.integer_periodic`, `Flow.rational_periodic` |
| For a family on seven sites, the first periodic step is $3\lceil (Q-b)/(3e)\rceil$. | `Flow.rational_siphon_transient` |
| Every coordinate's difference from the corresponding cycle value scales by $(\sqrt{17}-3)/2$ every three steps in a rotating frame. | `Quadratic.residual_contracts` |
| No orbit in the contracting family repeats a state, even up to rotation. | `Quadratic.no_shifted_return` |

The rational rotation-band conjecture remains open. It asks whether every rational cycle on $d$ sites admits a return with one of two specified rotations after some $k$ steps between $\lceil d/3\rceil$ and $\lfloor d/2\rfloor$.

## Reproduce the checks

Run these commands from this directory with Lean 4.37.1 and Python 3.9 or later. The verifier uses the Python standard library.

```sh
sha256sum -c SHA256SUMS.txt
lean -M 4096 -DwarningAsError=true -o SignedSplitShiftFlow.olean SignedSplitShiftFlow.lean
LEAN_PATH=. leanchecker --fresh SignedSplitShiftFlow && rm SignedSplitShiftFlow.olean
```

```sh
python3 -I -B verify_miracle1_theorem.py
python3 -I -O -B verify_miracle1_theorem.py
python3 -I -B -W error verify_miracle1_theorem.py
```

Each run prints the same five `PASS` lines. The verifier uses exact arithmetic to check 300 steps of the contracting orbit, all 9,837 states over $\{-1,0,1\}$ on rings of size 2 to 8, and a trajectory that first enters its cycle after 1,848 steps.
