# Erdős #616 & #644 — Machine-Checked Regime Closures and Exact Obstructions

Two open Erdős hypergraph-transversal problems, attacked with the same machinery:
linear-programming duality over intersection patterns, closed in Lean 4.36.0 and
cross-checked by two independent exact-arithmetic oracles. The full conjectures
remain open. What is proved here is that entire regimes of would-be counterexamples
cannot exist, and that the surviving configurations are pinned to exact knife-edges.

## Erdős #616 — 3-uniform-local covering/transversal problem

Conjectured bounds: $3r/16 \le t(r) \le r/5 + O(1)$ (Erdős–Hajnal type). We close
the local regimes below and isolate exactly where the $3/16$ threshold can still live.

- **Universal $s$-intersecting lemma** (`s_intersecting_tau_bound`): a non-empty
  $r$-uniform $s$-intersecting hypergraph ($s \ge 2$) with $\tau(H) \ge t \ge 1$
  forces $(s-1)(t-1) < r$. One inequality that every subsequent bound inherits.
- **Universal Helly-order Farkas bounds** (`erdos616_universal_helly_caseB`,
  `erdos616_universal_helly_caseA`): for all $m \ge 4$ with the local-$3r/3$
  property and minimum $(m-2)$-intersection $q$, Farkas peeling over the Helly
  order gives $2(m-1)q + 2(m(m-4)+2)(t-1) \le 2(m-3)r + 4$ in the intersecting
  case, and $m(m-2)q \le 2(m-3)r + 4$ otherwise. No case analysis is left to chance.
- **Complete 4-intersecting closure** (`erdos616_four_intersecting_closure`):
  every non-empty 4-intersecting $r$-uniform $H$ ($r \ge 3$) with the local
  property and $\tau(H) \ge t \ge 2$ satisfies $11t \le 2r + 9$, which lies
  strictly below $3r/16$ for all $r \ge 176$. The 4-intersecting regime is closed.
- **Pairwise and triple closure** (`erdos616_full_pairwise_closure`,
  `erdos616_m4_triple_bound`): minimum pairwise intersection $s$ always gives
  $5t \le r + 4$ (a clean recovery of the $r/5$ upper side); if $9s \ge 10t$ then
  $16t \le 3r + 12$, the exact $3/16$ threshold; and for any 4-empty tuple,
  $3s + 2|E_0 \cap E_2 \cap E_3| \le r + 2$.
- **Complement-design star rigidity** (`erdos616_complement_star_rigidity`): for
  all $t \ge 2$, every $t$-uniform hypergraph on $[3t-1]$ covering all
  $(t-1)$-subsets with no 3-edge cover is a star. The proof runs through 2-step
  connectivity of the Kneser graph $KG(2t-1, t-1)$, which blocks core-plus-private
  constructions above $3/16$ on $[3t-1]$.
- **Exact $k$-edge symmetric all-4-empty LP**: $r_{\min}(k) = 6 - \frac{4}{k-2}$
  ($k=6 \mapsto 5$, $k=7 \mapsto 26/5$, $k=8 \mapsto 16/3$, recovering $3/16$).
  The knife-edge obstruction is exact: at $m=4$, $s \in [t, \frac{10}{9}t)$,
  $\max(y_0, y_1) < \frac{7}{6}t$, the 5-edge pentagon ($C_5 / \overline{C_5}$)
  and 6-edge symmetric Venn LPs both survive at $r = 5t$. That survival is the
  precise remaining opening, not a gap in the argument.

## Erdős #644 — $P(r,2)$ hypergraph transversal problem

Conjectured: $f(k,7) \sim 3k/4$ and more generally $f(k,r) \sim c_r k$.

- **Sharpened Fano static killing** (`erdos644_fano_static_killing`): under
  $P(7,2)$, any three edges with $E_0 \cap E_1 \cap E_2 = \emptyset$ force
  $\tau(H) \le \lfloor |E_0 \cup E_1 \cup E_2|/2 \rfloor + 1$ — sharpened from
  $+2$ to $+1$, which is what makes the Fano plane statically dead.
- **Exact $\alpha \ge 1/2$ closure** (`erdos644_alpha_half_closure`): under
  $P(7,2)$ on a $k$-uniform $H$, if every pair of edges satisfies
  $2|E \cap E'| \ge k$, then $\tau(H) \le \lfloor 3k/4 \rfloor + 1$, matching
  FKW99's lower bound $f(4m,7) \ge 3m+1$ to the exact integer. The companion
  universal lower bound $f(k,r) \ge \lceil \frac{\gamma(r)}{1-\gamma(r)} k \rceil$
  with $\gamma(7) = 3/7$ holds for all $r$.
- **Exact obstructions**, each verified: $PG(\lceil r/2 \rceil, q)$ hyperplanes
  refute any bounded $\tau^*$ under $P(r,2)$; the static 5-edge AM-GM wall
  $2/\sqrt{5} > 7/8$; the adaptive 4-edge rectangle
  ($E_1 = A \sqcup B$, $E_2 = C \sqcup D$, $E_3 = A \sqcup C$, $E_4 = B \sqcup D$)
  hits $7/8$; and naive vertex blow-up breaks $P(r,2)$ outright on two stars.

## Verification

- `lean/Erdos616And644.lean` — 2330 lines, pure `Init`, 13 main theorems.
  `lake build` RC=0; `leanchecker --fresh` RC=0; zero `sorry`/`admit`/`axiom`/
  `native_decide`/`unsafe`; every theorem depends only on
  `[propext, Classical.choice, Quot.sound]`.
- `oracle_a_616_644.py` (`Fraction` arithmetic) and `oracle_b_616_644.py`
  (pure `int`, zero shared code) agree byte-for-byte across three interpreter
  configurations (`-I -B`, `-I -O -B`, `-I -B -W error`), with adversarial
  negative controls rejected in both.

## Reproducibility

```bash
cd lean && lake build
lake env leanchecker --fresh Erdos616And644
python3 -I -B oracle_a_616_644.py
python3 -I -B oracle_b_616_644.py
```
