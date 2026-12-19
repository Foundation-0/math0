# Erdős #1157: Exact Three-Edge and Four-Edge Extremal Thresholds via Local Per-Block Rounding

Let $P_s(v, w, u)$ be the maximum number of distinct $w$-element subsets of a $v$-element ground set whose $s$-wise intersections have size at most $u$. Taking complements maps each $w$-set $B_i$ to a $(v-w)$-edge $E_i = [v] \setminus B_i$ with $|E_{i_1} \cup \dots \cup E_{i_s}| = v - |B_{i_1} \cap \dots \cap B_{i_s}|$, so avoiding $s$ edges on at most $v - u - 1$ vertices is identical to bounding $s$-wise block intersections by $u$:

$$P_s(v, w, u) = \operatorname{ex}_{v-w}\bigl(v,\, \mathcal{F}(v - u - 1, s; v - w)\bigr).$$

Global convex-hull bounds such as the generalised second Johnson bound ([arXiv:2410.22607](https://arxiv.org/abs/2410.22607)) sum $\binom{d(x)}{s}$ across all $v$ points before rounding; splitting the same incidence sum across individual blocks instead yields an integer fee inside each block $B_i$, whose floor drops a strict fraction per block whenever a congruence obstruction holds. That local rounding excludes parameter points where the unrounded global bound still leaves non-negative slack, and paired with explicit additive incidence constructions it pins down exact infinite threshold families for both three-edge and four-edge forbidden configurations.

## Three-edge local-rounding bound and exact thresholds ($s = 3$)

Write $P(v, w, u) = P_3(v, w, u)$ and define the per-block integer budget

$$L(b, w, u) = \left\lfloor \frac{(b - 1)(b - 2)u + 2w}{4} \right\rfloor.$$

For every point degree $d \in \mathbb{N}$, the fee $\operatorname{fee}(d) = \lfloor ((d-1)(d-2) + 2)/4 \rfloor$ satisfies $5d \le 12 + d \cdot \operatorname{fee}(d)$ (tight at $d \in \{3, 4\}$) and $4 \operatorname{fee}(d) \le (d-1)(d-2) + 2$. Summing over $x \in B_i$ bounds $\sum_{x \in B_i} \operatorname{fee}(d(x))$ by $L(b, w, u)$ for each block $i$, giving the general inequality

$$12v \ge b\bigl(5w - L(b, w, u)\bigr).$$

Whenever $(b - 1)(b - 2)u + 2w \equiv 2 \pmod 4$, each block loses $1/2$ at the floor and the lower bound on $v$ tightens by $b/24$ over the unrounded second Johnson bound $8v \ge 3bw - u\binom{b}{3}$.

Setting $w = 10 + 15t$ and $u = 1 + t$ for any integer $t \ge 0$ (`ThreeEdges` in [Erdos1157ThreeEdgeThresholds.lean](Erdos1157ThreeEdgeThresholds.lean)):

- $P(v, w, u) = 6$ for $20 + 35t \le v \le 22 + 35t$ (`ThreeEdges.six`),
- $P(v, w, u) = 7$ for $23 + 35t \le v \le 23 + 38t$ (`ThreeEdges.seven`),
- $P(v, w, u) \ge 8$ for $v \ge 24 + 38t$ (`ThreeEdges.eightLower`), with equality $P(v, w, u) = 8$ whenever $24v < 558 + 963t + 9(t \bmod 2)$ (`ThreeEdges.eight`),
- $P(24, 10, 1) \ge 9$ (`ThreeEdges.jump`), so at $t = 0$ the extremal value jumps directly from $P(23, 10, 1) = 7$ to at least $9$.

Consequently, the exact minimum ground-set orders for seven and eight blocks are

$$V_7(t) = 23 + 35t, \qquad V_8(t) = 24 + 38t \qquad (t \ge 0).$$

At both excluded boundaries $v = 22 + 35t$ ($b = 7$, global slack $1$) and $v = 23 + 38t$ ($b = 8$, global slack $0$), the unrounded generalised second Johnson bound remains feasible for every $t \ge 0$, whereas local per-block rounding rules both out. A further transversal family ($b = 12m$, $m \ge 1$) attains equality in $12v = b(5w - L(b,w,1))$ and improves the unrounded lower bound on $v$ by $b/24$.

## Four-edge extension ($s = 4$)

The same per-block rounding mechanism extends to arbitrary $s \ge 3$ and degree pivot $q \ge s$ via $M = \binom{q-1}{s-2}$ and $\operatorname{fee}_{s,q}(d) = \lfloor (\binom{d-1}{s-1} + c)/M \rfloor$ where $c = (-\binom{q-1}{s-1}) \bmod M$. Specialising to $s = 4$, $q = 4$ gives

$$L_4(b, w, u) = \left\lfloor \frac{(b - 1)(b - 2)(b - 3)u + 12w}{18} \right\rfloor, \qquad 20v \ge b\bigl(6w - L_4(b, w, u)\bigr),$$

which improves the unrounded four-edge second Johnson bound $15v \ge 4bw - u\binom{b}{4}$ by up to $b/30$ vertices. Setting $w = 6 + 20t$ and $u = 1 + t$ for any integer $t \ge 0$ (`FourEdges` in [Erdos1157ThreeEdgeThresholds.lean](Erdos1157ThreeEdgeThresholds.lean)):

- $P_4(9 + 35t, w, u) = 6$ for all $t \ge 0$ (`FourEdges.six4`), excluding $b = 7$ where the unrounded four-edge bound leaves constant slack $2$ for every $t \ge 0$,
- $P_4(v, w, u) \ge 7$ for all $v \ge 10 + 35t$ (`FourEdges.seven4Lower`), fixing the exact minimum order $V_7^{(4)}(t) = 10 + 35t$,
- $P_4(v, w, u) = 7$ for all $t \ge 1$ and $10 + 35t \le v \le 8 + 38t$ (`FourEdges.seven4`).

## Scope and status

Unrestricted Erdős #1157 (the Brown–Erdős–Sós problem) remains open, and independent literature priority confirmation for these exact parameter families remains outstanding.

## Verification

- **Lean 4 (Pure `Init`, no Mathlib):** [Erdos1157ThreeEdgeThresholds.lean](Erdos1157ThreeEdgeThresholds.lean) compiles cleanly under Lean 4.36.0 with `-DwarningAsError=true` and passes independent replay under `leanchecker -v` and `leanchecker --fresh`, with zero `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe` declarations and axioms restricted to `[propext, Classical.choice, Quot.sound]`.
  ```sh
  lean -DwarningAsError=true -o Erdos1157ThreeEdgeThresholds.olean Erdos1157ThreeEdgeThresholds.lean
  LEAN_PATH=. leanchecker -v Erdos1157ThreeEdgeThresholds
  LEAN_PATH=. leanchecker --fresh Erdos1157ThreeEdgeThresholds
  ```
- **Independent Python oracle:** [verify_erdos1157_thresholds.py](verify_erdos1157_thresholds.py) checks all finite incidence witnesses, complement union bounds, arithmetic identities for $t = 0\dots 1000$, explicit block constructions, transversal $b/24$ savings, and eleven negative controls using exact integer/rational arithmetic and zero `assert` statements:
  ```sh
  python3 -I -B verify_erdos1157_thresholds.py
  python3 -I -O -B verify_erdos1157_thresholds.py
  python3 -I -B -W error verify_erdos1157_thresholds.py
  ```
