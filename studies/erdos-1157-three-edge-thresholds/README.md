# Erdős #1157: Exact Three-Edge and Four-Edge Extremal Thresholds via Local Per-Block Rounding

**Status.** The finite statements (`ThreeEdges.*`, `FourEdges.*`: the local-rounding bounds and the exact thresholds listed below) are formally verified by the Lean 4.36.0 kernel, and the Lean build, `leanchecker --fresh` and the axiom audit are re-run by [CI](../../.github/workflows/erdos-1157-three-edge-thresholds-ci.yml). The complement translation to $\operatorname{ex}$ below is prose only (not formalised), the transversal-family remark and the $(s,q)$ remark are *not* proved (see their sections), and the literature priority is unconfirmed. Not peer reviewed.

Let $P_s(v, w, u)$ be the maximum number of distinct $w$-element subsets of a $v$-element ground set whose $s$-wise intersections have size at most $u$. Taking complements maps each $w$-set $B_i$ to a $(v-w)$-edge $E_i = [v] \setminus B_i$ with $|E_{i_1} \cup \dots \cup E_{i_s}| = v - |B_{i_1} \cap \dots \cap B_{i_s}|$, so avoiding $s$ edges on at most $v - u - 1$ vertices is identical to bounding $s$-wise block intersections by $u$:

$$P_s(v, w, u) = \operatorname{ex}_{v-w}\bigl(v,\, \mathcal{F}(v - u - 1, s; v - w)\bigr).$$

Global convex-hull bounds such as the generalised second Johnson bound (the unrounded count; compare Burgess, Danziger, Horsley et al., *Packing designs with large block size*, [arXiv:2410.22607](https://arxiv.org/abs/2410.22607), discussed below) sum $\binom{d(x)}{s}$ across all $v$ points before rounding; splitting the same incidence sum across individual blocks instead yields an integer fee inside each block $B_i$, whose floor drops a strict fraction per block whenever a congruence obstruction holds. That local rounding excludes parameter points where the unrounded global bound still leaves non-negative slack, and paired with explicit additive incidence constructions it pins down exact infinite threshold families for both three-edge and four-edge forbidden configurations.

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

At both excluded boundaries $v = 22 + 35t$ ($b = 7$, global slack $1$) and $v = 23 + 38t$ ($b = 8$, global slack $0$), the unrounded generalised second Johnson bound remains feasible for every $t \ge 0$, whereas local per-block rounding rules both out. *(Computationally observed, not proved.)* A further transversal family with $b = 12m$ appears to attain equality in $12v = b(5w - L(b,w,1))$ and to improve the unrounded lower bound on $v$ by $b/24$. It is parametrised by $q \ge 0$ through $w = (b-1)(b-2)/2 - 2q - 1$ and $v = m(4w - q)$. The oracle checks the arithmetic (equality and the $b/24$ saving) for $1 \le m \le 100$ and $q \in \{0, 1, \lfloor 9m^2/2 \rfloor, 9m^2\}$, and constructs and verifies the explicit family only for $m \le 3$. There is no Lean statement and no proof for general $m$ or all $q$. The $b/24$ improvement for the congruence case above is plain congruence algebra and does not depend on this family.

### Relation to arXiv:2410.22607

Writing $\mathrm{PDN}_\lambda(v,k,t)$ for the maximum number of $k$-subsets of a $v$-set in which every $t$-subset lies in at most $\lambda$ blocks, one has $P_s(v,w,u) = \mathrm{PDN}_{s-1}(v,w,u+1)$ (some $(u+1)$-set lies in $s$ blocks iff some $s$ blocks meet in at least $u+1$ points). That paper proves $\mathrm{PDN}_\lambda(v,k,t) = n$ whenever $nk - (t-1)\binom{n}{\lambda+1} \le \lambda v < (n+1)k - (t-1)\binom{n+1}{\lambda+1}$, the unrounded Johnson-type window. That window is nonempty only if $k > (t-1)\binom{n}{\lambda}$, i.e. $w > u\binom{n}{s-1}$. For the parameter families here ($s = 3$: $w = 10 + 15t$, $u = 1 + t$, $n \in \{6,7,8\}$; $s = 4$: $w = 6 + 20t$, $u = 1 + t$, $n \in \{6,7\}$) one has $w < u\binom{n}{s-1}$, so the window is empty (checked for $t \le 1000$ by the oracle; it is a one-line inequality for all $t$). The thresholds here therefore lie outside that theorem's range and rest on the local per-block rounding. This is a comparison of ranges only; it does not establish priority.

## Four-edge extension ($s = 4$)

Only $s = 3$ (degree pivot $3$) and $s = 4$ (degree pivot $4$) are treated; no general-$(s,q)$ statement is claimed or checked. (The same pattern suggests a family $M = \binom{q-1}{s-2}$, $\operatorname{fee}_{s,q}(d) = \lfloor (\binom{d-1}{s-1} + c)/M \rfloor$ with $c = (-\binom{q-1}{s-1}) \bmod M$, which reproduces `fee` at $(3,3)$ and `fee4` at $(4,4)$; this is a heuristic remark, and neither the general derivation nor the analogue of $5d \le 12 + d\operatorname{fee}(d)$ is shown.) For $s = 4$ the per-block fee is

$$L_4(b, w, u) = \left\lfloor \frac{(b - 1)(b - 2)(b - 3)u + 12w}{18} \right\rfloor, \qquad 20v \ge b\bigl(6w - L_4(b, w, u)\bigr),$$

which improves the unrounded four-edge second Johnson bound $15v \ge 4bw - u\binom{b}{4}$ by up to $b/30$ vertices. Setting $w = 6 + 20t$ and $u = 1 + t$ for any integer $t \ge 0$ (`FourEdges` in [Erdos1157ThreeEdgeThresholds.lean](Erdos1157ThreeEdgeThresholds.lean)):

- $P_4(9 + 35t, w, u) = 6$ for all $t \ge 0$ (`FourEdges.six4`), excluding $b = 7$ where the unrounded four-edge bound leaves constant slack $2$ for every $t \ge 0$,
- $P_4(v, w, u) \ge 7$ for all $v \ge 10 + 35t$ (`FourEdges.seven4Lower`), fixing the exact minimum order $V_7^{(4)}(t) = 10 + 35t$,
- $P_4(v, w, u) = 7$ for all $t \ge 1$ and $10 + 35t \le v \le 8 + 38t$ (`FourEdges.seven4`).

## Scope and status

Unrestricted Erdős #1157 (the Brown–Erdős–Sós problem) remains open, and independent literature priority confirmation for these exact parameter families remains outstanding. The translation from $P_s$ to $\operatorname{ex}_{v-w}(v, \mathcal{F}(\cdot))$ is not formalised; the Lean statements are about the set-system form `Realises`/`Opt`.

## Verification

Everything below is re-run by [CI](../../.github/workflows/erdos-1157-three-edge-thresholds-ci.yml) (Python 3.10, 3.12, 3.13).

- **Lean 4 (Pure `Init`, no Mathlib):** [Erdos1157ThreeEdgeThresholds.lean](Erdos1157ThreeEdgeThresholds.lean) builds with `lake build` (`lakefile.toml` sets `-DwarningAsError=true`) under Lean 4.36.0, passes `leanchecker --fresh`, and has no `sorry`, `admit`, `axiom`, `native_decide` or `unsafe`. [VerifyAxioms.lean](VerifyAxioms.lean) prints `#print axioms` for every theorem (including the headline `six`, `seven`, `eight`, `eightLower`, `jump`, `six4`, `seven4Lower`, `seven4`); CI diffs its output against the committed [axiom_audit.log](axiom_audit.log). All axioms lie within `[propext, Classical.choice, Quot.sound]`.
  ```sh
  lake build
  lake env leanchecker --fresh Erdos1157ThreeEdgeThresholds
  lake env lean VerifyAxioms.lean | diff - axiom_audit.log
  ```
- **Independent Python oracle (Python 3.10+, because of `int.bit_count`):** [verify_erdos1157_thresholds.py](verify_erdos1157_thresholds.py) checks the finite incidence witnesses, complement union bounds, arithmetic identities for $t = 0\dots 1000$, explicit block constructions for $t \le 12$ ($s=3$) and $t \le 8$ ($s=4$), the transversal family as described above (arithmetic $m \le 100$, construction $m \le 3$), the empty-window check against arXiv:2410.22607, and eleven negative controls (8 + 3), using exact integer/rational arithmetic and no `assert` statements:
  ```sh
  python3 -I -B verify_erdos1157_thresholds.py
  python3 -I -O -B verify_erdos1157_thresholds.py
  python3 -I -B -W error verify_erdos1157_thresholds.py
  ```
