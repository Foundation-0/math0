# Exact Reset Thresholds Under Arbitrary Forward Interval Maps and Bounded Rotations

On $\mathbb{Z}/n\mathbb{Z}$, take every cyclic rotation $a_s(x) = (x + s) \bmod n$ with $0 \le s \le d$ together with every forward interval transformation $f$ satisfying $x \le f(x) \le k$ for $x < k$ and $f(x) = x$ for $x \ge k$ (including arbitrary nonmonotone maps inside $[0, k]$). For every $1 \le k < n$ and every $d \ge 1$ — without requiring $d \mid (n - k)$ or $d \le n - k$ — the exact shortest reset-word length is

$$\operatorname{rt}(n, k, d) = 1 + \left\lfloor \frac{n - 2}{k} \right\rfloor \left(1 + \left\lceil \frac{n - k}{d} \right\rceil\right).$$

When $d \mid (n - k)$ with $n = k + rd$, this specializes to $\operatorname{rt}(n, k, d) = 1 + \lfloor (n - 2) / k \rfloor (1 + (n - k) / d)$. When $k = d = 1$, the letter family collapses onto the classical Černý automaton $\mathcal{C}_n$ (plus redundant identities) and recovers the benchmark threshold $\operatorname{rt}(n, 1, 1) = (n - 1)^2$. When $d \ge n - k$, the ceiling drops to $1$ and the exact threshold becomes $1 + 2\lfloor(n - 2)/k\rfloor$.

## Why non-divisible rotations cannot be amortized

A total-displacement invariant tracking cumulative rotation distance $A$ and accumulated interval gain $G$ yields $G \ge n - 1$, forcing at least $m + 1$ interval letters ($m = \lfloor(n - 2)/k\rfloor$) and total rotation distance at least $m(n - k)$. When $d \mid (n - k)$, dividing $m(n - k)$ by $d$ closes the gap immediately against $b(a_d^r b)^m$.

When $d \nmid (n - k)$, that displacement bound amortizes partial rotations across rounds and drops to $1 + m + \lceil m(n - k)/d \rceil$, which is strictly too weak — for $(n, k, d) = (4, 1, 2)$ it gives $6$ while the true reset threshold is $7$. Switching the trajectory invariant from cumulative distance to rotation-letter count $u$ with discrete wraparound progress $\phi(q) = \lceil(q - k)_+/d\rceil$ removes the amortization: a wraparound that lands at $q' \ge k$ does not reduce $\min(q, k)$ and keeps the lap counter $t$ fixed, whereas any wraparound that re-enters $[0, k - 1]$ resets $\phi(q') = 0$ and must pay the full lap cost $\lceil(n - k)/d\rceil$ in rotation letters. An explicit block `rotBlock` of length $\lceil(n - k)/d\rceil$ with total shift $n - k$ matches the lower bound identically for every $1 \le k < n$ and $d \ge 1$.

## Formalization (`SynchronizingIntervalAutomata.lean`)

Standalone Lean 4.36.0 (`import Init` only, zero Mathlib, compiled with `-DwarningAsError=true` and replayed through `leanchecker -v` and `leanchecker --fresh`). Every theorem depends solely on subsets of `[propext, Classical.choice, Quot.sound]`.

- **Divisible displacement invariant (`cost`, `track`, `lower`, `app`, `spin`, `win`, `threshold`):** Proves $\operatorname{rt}(n, k, d) = 1 + \lfloor(n-2)/k\rfloor(1 + r)$ whenever $rd = n - k$, via the witness $b(a_d^r b)^m$ synchronizing every state to $k$.
- **Černý specialization (`cerny_letter_dichotomy`, `cerny_reduction`):** Proves that for $k = d = 1$ and $n \ge 2$ every letter acts as identity, $+1 \bmod n$, or the Černý merge $0 \mapsto 1$, and establishes exact reset threshold $(n - 1)^2$.
- **Unconditional exact threshold (`rots_add_gates`, `trackGen`, `lowerGen`, `rotBlock_length`, `spinBlock`, `wordGen_length`, `winGen`, `thresholdGen`):** Drops both $d \mid (n - k)$ and $d \le n - k$, proving $\operatorname{rt}(n, k, d) = 1 + \lfloor(n - 2)/k\rfloor(1 + \lceil(n - k)/d\rceil)$ for all $1 \le k < n$ and $d \ge 1$.
- **Boundary corollaries (`threshold_unbounded_rotations`, `nondivisible_witness_4_1_2`):** Isolates the unbounded-rotation regime $d \ge n - k$ ($\operatorname{rt} = 1 + 2\lfloor(n - 2)/k\rfloor$) and proves $\operatorname{rt}(4, 1, 2) = 7 > 6$.

## Scope and open questions

- All interval transformations here are forward ($x \le f(x) \le k$ on $[0, k - 1]$) and fix $[k, n - 1]$. Allowing backward interval moves, negative rotations, or disjoint active intervals changes the trajectory monotonicity and remains open.
- Publication priority for the invariance of the exact threshold under arbitrary nonmonotone forward interval maps and the unconditional non-divisible ceiling formula remains unconfirmed.

## Verification

```bash
lean -DwarningAsError=true -o SynchronizingIntervalAutomata.olean SynchronizingIntervalAutomata.lean
leanchecker -v SynchronizingIntervalAutomata
leanchecker --fresh SynchronizingIntervalAutomata
lean -DwarningAsError=true CheckAxioms.lean
python3 -I -B verify_synchronizing_interval_automata.py
python3 -I -O -B verify_synchronizing_interval_automata.py
python3 -I -B -W error verify_synchronizing_interval_automata.py
```

The exact-integer Python oracle (`verify_synchronizing_interval_automata.py`, zero bare asserts, zero floats) independently checks 44 divisible exact-BFS instances, 11 Černý benchmark cases ($n = 2 \dots 12$), 222 unconditional exact-BFS triples (including 144 non-divisible and 86 unbounded-rotation cases, 78 strictly beating the amortized displacement bound), 5 large bitmask instances up to $n = 1{,}052{,}672$ states, and 9,869 negative controls across all three execution modes with byte-identical output.
