# Erdős #616 & #644 — Machine-Checked Regime Closures and Exact Obstructions

Two open Erdős hypergraph-transversal problems, attacked with the same machinery:
linear-programming duality over intersection patterns, formalized in Lean 4.36.0 and
backed by two independent exact-arithmetic oracles for the finite and arithmetic parts.
Both problems remain open. What is proved here is that entire regimes of would-be
counterexamples cannot exist (Lean proofs; see Verification for how they are replayed).

## Erdős #616 — transversals under the local 3r−3 union condition

Setting (as formalized, `HasLocal3r3`): $H$ is $r$-uniform, and any family of its edges
with empty common intersection has union of size $\ge 3r-2$. $\tau(H)$ is the transversal number.

This study gives the following bounds on the largest possible $\tau$.

- **Lower side, $\tau \approx 3r/16$.** Hypergraphs of the EHT91 type (a core of size $9q-1$,
  edges taking $6q$ core vertices plus $r-6q$ private vertices, $r = 16q-2$) have the local property
  and $16\tau = 3r+6$. Oracle A §4 checks the integer parameter conditions for $q = 1..9$ only;
  the hypergraphs are not built explicitly and this construction is not formalized in Lean.
  The EHT91 source itself was not re-checked.
- **Upper side, $\tau \le (r+4)/5$.** `erdos616_full_pairwise_closure` proves $5\tau \le r+4$ for every
  such $H$.

### Comparing the integer bounds

For $r\ge3$, our theorem gives $5t\le r+4$ when $2\le t\le\tau$. Taking $t=\tau$ gives $\tau\le\lfloor(r+4)/5\rfloor$. The bound also holds when $\tau\le1$.

The [linear error proof in solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/blob/28328e8583185b3f38cab3461e26904882330fcc/results/erdos-616-local-transversals/LINEAR-ERRORS.md) reports $\tau\le\lceil(r+2)/(5+10^{-8})\rceil$; the external proof was not reviewed or reproduced here. If correct, the smaller leading coefficient puts the unknown optimal asymptotic constant in $[3/16,1/(5+10^{-8})]$.

Rounding matters. Write $r=5m+j$ with $1\le j\le5$. Our bound is $m+1$. The other bound is smaller exactly when $m\ge(j+2)10^8$. The first such $r$ is $1{,}500{,}000{,}001$, at $j=1$. Before that, ours wins or ties. At $r=10$ the bounds are 2 and 3. At $r=1{,}500{,}000{,}000$ both give $300{,}000{,}000$.

[Exact checks](../verify_bounds_and_identities.py) cover all five residue classes. The same script checks the characteristic polynomials of the cycles $C_5$ and $C_7$, the product of the FCC and scaled BCC Gram matrices, and the Hadamard identity $H_4P=2PF$. These finite identities are independent of the transversal bounds.

### Further restrictions on constructions

- **Universal $s$-intersecting lemma** (`s_intersecting_tau_bound`): a non-empty
  $r$-uniform $s$-intersecting hypergraph ($s \ge 2$) with $\tau(H) \ge t \ge 1$
  forces $(s-1)(t-1) < r$. One inequality that every subsequent bound inherits.
- **Universal Helly-order Farkas bounds** (`erdos616_universal_helly_caseB`,
  `erdos616_universal_helly_caseA`): for all $m \ge 4$ with the local $3r-3$
  property and minimum $(m-2)$-intersection $q$, Farkas peeling over the Helly
  order gives $2(m-1)q + 2(m(m-4)+2)(t-1) \le 2(m-3)r + 4$ in the intersecting
  case, and $m(m-2)q \le 2(m-3)r + 4$ otherwise.
- **4-intersecting closure** (`erdos616_four_intersecting_closure`):
  every non-empty 4-intersecting $r$-uniform $H$ ($r \ge 3$) with the local
  property and $\tau(H) \ge t \ge 2$ satisfies $11t \le 2r + 9$. Since
  $(2r+9)/11 < 3r/16$ exactly when $r > 144$, such $H$ stay strictly below ratio $3/16$ for $r > 144$
  (for $r \le 144$ the bound holds but is not below $3r/16$). This does not bound the $16\tau = 3r+6$
  constructions above: they are not 4-intersecting ($4s \le 3b$ for core size $b$ and $s$ core vertices per edge).
- **Pairwise and triple closure** (`erdos616_full_pairwise_closure`,
  `erdos616_m4_triple_bound`): minimum pairwise intersection $s$ always gives
  $5t \le r + 4$ (the $r/5$ upper side); if $9s \ge 10t$ then
  $16t \le 3r + 12$; and for any 4-empty tuple,
  $3s + 2|E_0 \cap E_2 \cap E_3| \le r + 2$.
- **Complement-design star rigidity** (`erdos616_complement_star_rigidity`): for
  all $t \ge 2$, every $t$-uniform hypergraph on $[3t-1]$ covering all
  $(t-1)$-subsets with no 3-edge cover is a star. The proof runs through 2-step
  connectivity of the Kneser graph $KG(2t-1, t-1)$, which blocks core-plus-private
  constructions above $3/16$ on $[3t-1]$.
- **k-edge all-4-empty Venn LP** (oracle A, exact rational simplex, $k = 4..8$): each vertex lies in at
  most 3 of the $k$ edges, every edge has size $r$, pairwise intersections are $\ge 1$, every 4 edges have
  union $\ge 3r$; minimize $r$. The optimum is $r_{\min}(k) = 6 - \frac{4}{k-2}$ for $k = 4..8$
  ($k=6 \mapsto 5$, $k=7 \mapsto 26/5$, $k=8 \mapsto 16/3$, so $1/r_{\min}(8) = 3/16$).
  For $k = 9..12$ only an explicit feasible point is checked ($r_{\min}(k) \le 6 - \frac{4}{k-2}$);
  no optimality certificate is computed there ($k=9$ exceeds the simplex iteration cap).
- **Open, not computed here (conjectural).** The suspected remaining opening is the knife-edge window
  $m=4$, $s \in [t, \frac{10}{9}t)$, $\max(y_0, y_1) < \frac{7}{6}t$: the claim is that a 5-edge pentagon
  ($C_5 / \overline{C_5}$) configuration and a 6-edge symmetric Venn configuration both remain feasible
  at $r = 5t$. Nothing in this repository computes this: oracle A's LPs do not contain the $s$ and $y$
  window constraints and the two configurations are not encoded. It needs an exact LP with those
  constraints (feasible point at $r = 5t$ for each configuration) before it can be stated as a result.

## Erdős #644 — $P(r,2)$ hypergraph transversal problem

Here $P(r,2)$ means every $r$ edges have a 2-vertex transversal, and $f(k,r)$ is the largest $\tau$ of a
$k$-uniform hypergraph with $P(r,2)$. As stated in the problem (not re-derived here): $f(k,7) \sim 3k/4$
is conjectured, and more generally $f(k,r) \sim c_r k$.

- **Sharpened Fano static killing** (`erdos644_fano_static_killing`): under
  $P(7,2)$, any three edges with $E_0 \cap E_1 \cap E_2 = \emptyset$ force
  $\tau(H) \le \lfloor |E_0 \cup E_1 \cup E_2|/2 \rfloor + 1$ (sharpened from
  $+2$ to $+1$).
- **$\alpha \ge 1/2$ closure** (`erdos644_alpha_half_closure`): under
  $P(7,2)$ on a $k$-uniform $H$, if every pair of edges satisfies
  $2|E \cap E'| \ge k$, then $\tau(H) \le \lfloor 3k/4 \rfloor + 1$. For $k=4m$ this is $3m+1$, the same
  number as the FKW99 lower bound $f(4m,7) \ge 3m+1$ as quoted by the author. That literature value was not
  re-derived or checked here, and whether FKW99's examples satisfy $\alpha \ge 1/2$ was not checked either,
  so only the numerical coincidence is claimed. This theorem is covered by the Lean proof only; oracle B
  does not test it.
- **Complete-hypergraph lower bound** (elementary; checked in oracle A, not in Lean). For
  $r \in \{3,4,5,6,7\}$: $f(k,r) \ge \lceil \gamma(r)\,k/(1-\gamma(r)) \rceil$, where $\gamma(r)$ is the
  minimum, over pairwise-intersecting families $\mathcal F$ on $[r]$ and probability weights on $\mathcal F$,
  of the largest marginal $\max_i \Pr[i \in S]$. Computed values: $\gamma(3..7) = 2/3,\ 3/5,\ 5/9,\ 1/2,\ 3/7$.
  No formula for general $r$ is claimed.
  *Argument.* $\binom{[N]}{k}$ has $\tau = N-k+1$. It fails $P(r,2)$ iff the $r$ complements $C_1..C_r$
  (size $c = N-k$) of some $r$ edges cover every pair $\{x,y\}$ (some $C_i$ contains both). For a vertex $v$
  put $S_v = \{i : v \in C_i\}$; covering means the sets $S_v$ pairwise intersect (and are non-empty), and
  $\Pr_v[i \in S_v] = c/N$ for every $i$. Hence covering forces $c/N \ge \gamma(r)$, i.e. $\binom{[N]}{k}$
  has $P(r,2)$ whenever $(N-k)/N < \gamma(r)$.
  *The case $r=7$.* If some $|S_v| \le 2$, say $S_v \subseteq \{i,j\}$, every vertex lies in
  $C_i \cup C_j$, so $N \le 2c$. Otherwise all $|S_v| \ge 3$ and $7c = \sum_v |S_v| \ge 3N$. Either way
  $c \ge 3N/7$, so $\gamma(7) \ge 3/7$; the Fano plane (uniform weights on its 7 lines) gives $\gamma(7) \le 3/7$.
  Taking $N = \lceil 7k/4 \rceil - 1$ gives $\binom{[N]}{k}$ with $P(7,2)$ and $\tau = \lceil 3k/4 \rceil$.
  This is weaker than the FKW99 value $3m+1$ at $k = 4m$ (it gives $3m$).
  *What oracle A checks.* $\gamma(3..6)$ by exact LP over all maximal intersecting families on $[r]$
  (4, 12, 81, 2646 families); $\gamma(7)$ via the argument above (size bound $\min_m \max(m/7, 1/m) = 3/7$,
  the same bound agreeing with the LP at $r=3,6$) plus the Fano witness; the integer identity
  $N_{\max} - k + 1 = \lceil \gamma k/(1-\gamma) \rceil$ for $k = 4..24$; and a brute-force search confirming
  that no $r$ sets of size $N-k$ cover all pairs of $[N]$ at the largest admissible $N$, for $k = 2..4$
  and each $r = 3..7$.
- **Unverified remarks (not machine-checked anywhere in this study).** None of the following appears in
  `Erdos616And644.lean` or in either oracle; they are the author's observations and should be read as
  unverified until turned into exact checks: (i) $PG(\lceil r/2 \rceil, q)$ hyperplane families refute any
  bounded $\tau^*$ under $P(r,2)$; (ii) a static 5-edge AM-GM wall $2/\sqrt{5} > 7/8$; (iii) an adaptive
  4-edge rectangle ($E_1 = A \sqcup B$, $E_2 = C \sqcup D$, $E_3 = A \sqcup C$, $E_4 = B \sqcup D$) reaching
  $7/8$; (iv) naive vertex blow-up breaking $P(r,2)$ on two stars.

## Verification

- `lean/Erdos616And644.lean` — 2330 lines, pure `Init`, 13 main theorems. The author reports `lake build`
  and `leanchecker --fresh` succeeding, no `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`, and only
  `[propext, Classical.choice, Quot.sound]` as axioms. Those reports were not replayed by the reviewers.
  `.github/workflows/erdos-616-644-ci.yml` now replays them: `lake build`, `leanchecker --fresh`,
  `lean/VerifyAxioms.lean` (`#print axioms` for each of the 13 theorems; the job fails on any axiom outside
  the three above or any missing theorem), and a token grep. First CI run pending.
- `oracle_a_616_644.py` (`Fraction` arithmetic) and `oracle_b_616_644.py` (pure `int`, zero shared code)
  each produce byte-identical output under three interpreter configurations (`-I -B`, `-I -O -B`,
  `-I -B -W error`), checked locally and in the workflow, with adversarial negative controls. They check finite
  instances, exact LPs and arithmetic, not the Lean theorems themselves; in particular the
  `erdos644_alpha_half_closure` theorem has no oracle test.

## Reproducibility

```bash
cd lean && lake build
lake env leanchecker --fresh Erdos616And644
lake env lean VerifyAxioms.lean
cd .. && python3 -I -B oracle_a_616_644.py   # about 1 minute
python3 -I -B oracle_b_616_644.py
```
