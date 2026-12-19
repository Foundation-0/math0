# Sharp cut thresholds and saturation in Lorentzian causal reconstruction

Ahraz Arifuddin

Calibrating a finite set of events against a fixed spacelike frame in Minkowski space $\mathbb{R}^{1+d}$ pins down every spatial coordinate $p_i \in \mathbb{R}^d$ and every absolute time $h_i > 0$, because $q(X - E_j) - q(X - O) = 2p_j - 1$ and $t^2 = q(X - O) + \|p\|^2$; what remains unknown is one time-orientation bit $s_i \in \{0,1\}$ per event, with a single trusted reference event anchored at $s_r = 1$. From a finite list of squared Lorentzian intervals $M_{ij}(s) = (\tau_i - \tau_j)^2 - \|p_i - p_j\|^2$ and directed causal comparisons $R_{ij}(s) \in \{-1, 0, 1\}$ (null boundaries included, coincidence mapped to $0$), we want to recover the directed causal relation $R_{uv}$ of a switching target pair $(u,v)$ under adversarial substitutions and erasures.

Appending $k$ independently corruptible copies of the target interval measurement $M_{uv}$ raises the worst-case Hamming separation one for one only until a direction-reversal obstruction locks the ceiling:

$$
\Delta(k) = \min\{A + k,\; B\}.
$$

Here $A$ is the minimum binary $u$–$v$ cut of the normalised measurement multigraph $G = R \cup M$ (with $x_r = 0$), whereas $B$ is the minimum over anchored three-colourings $c : V \to \{0, +, -\}$ satisfying $c_r = 0$ and $\{c_u, c_v\} = \{+, -\}$ of

$$
W_G(c) = \sum_{ij \in R} [c_i \ne c_j] + \sum_{ij \in M} [\alpha_i \ne \alpha_j], \qquad \alpha_i = [c_i \ne 0].
$$

Because a squared interval only detects parity $s_u \oplus s_v$, it catches single-endpoint flips ($\alpha_u \ne \alpha_v$, pushing that branch to $A + k$) yet stays completely blind to simultaneous sign reversal on $(u, v)$ ($\alpha_u = \alpha_v = 1$ with $\{c_u, c_v\} = \{+, -\}$); no number of repeated target intervals can push separation past $B$.

## Main theorems

* **Geometric normalisation (`geometry`, `intervals`, `normalise`).** Every interval measurement $M_{ij}$ has the exact equality classes of binary parity $P(s_i, s_j) = [s_i \ne s_j]$ whenever $h_i, h_j > 0$. Every directed comparison $R_{ij}$ collapses to a switching comparison $F(s_i, s_j) = s_i - s_j$, an anchor-coupled comparison $F(s_r, s_i)$ or $F(s_r, s_j)$ when one height dominates ($h_i > h_j$ and $d_{ij} \le h_i - h_j$, or symmetrically), or the constant loop $F(s_r, s_r)$ when $d_{ij} > h_i + h_j$.
* **Exact error-and-erasure channel (`channel`).** Two configurations $s, t$ admit a common received record within $a$ substitutions from $s$, $b$ substitutions from $t$, and $z$ erasures if and only if $H_G(s, t) \le a + b + z$. Guaranteed recovery under $e$ substitutions and $z$ erasures therefore holds if and only if $\Delta > 2e + z$.
* **Pointwise weighted-cut reduction (`doubled`, `pointwise`).** For any fixed anchored configuration $s$, write $t = s \oplus x$ with $x_r = 0$. The identity $2[x_i \lor x_j] = [x_i \ne x_j] + x_i + x_j$ turns $2 H_G(s, s \oplus x)$ into the exact cut capacity of $x$ in an undirected weighted multigraph $L_s$ (capacity $2$ on $ij$ when $e \in M$ or $s_i = s_j$; capacity $1$ on each of $ij, ir, jr$ otherwise). The nearest conflicting explanation is therefore determined by at most two ordinary binary min-cuts: $\Delta_s = \lambda_{L_s}(u, v)/2$ when $s_u = s_v$, and $\Delta_s = \min\{\lambda_{L_s}(r, u), \lambda_{L_s}(r, v)\}/2$ when $s_u \ne s_v$.
* **Uniform saturation and minimum redundancy (`copies`, `uniform`, `minimumCopies`).** Writing $c_i = s_i - t_i \in \{0, +, -\}$ yields $H_G(s, t) = W_G(c)$ with every anchored three-colouring realised by a valid pair $(s, t)$. Splitting on whether $\alpha_u = \alpha_v$ gives $\Delta(k) = \min\{A + k, B\}$. Consequently, recovery under $e$ substitutions and $z$ erasures is achievable for some finite $k$ if and only if $B > 2e + z$, in which case the exact minimum redundancy is $k_{\min} = \max\{0,\; 2e + z + 1 - A\}$.
* **Three-terminal barrier.** Under a trusted opposite-sign target promise ($s_u \ne s_v$ and $t_u \ne t_v$), the separation is $B$ independently of $k$. On comparison-only graphs ($M = \emptyset$), $B$ equals the ordinary minimum three-terminal multiway cut on $(r, u, v)$, and every finite graph is realised as a switching configuration already in $1+1$ dimensions ($h_i = 1$, $p_i = i / (n + 1)$). Mixed graphs can also reach $B < A$ (saturation already at $k = 0$), whereas fixed-orientation separation $\Delta_s$ always reduces to binary min-cuts.

## Proof and verification scope

* `LorentzianCausalReconstruction.lean` builds on pure Lean 4.36.0 `Init` with zero Mathlib imports, zero `sorry` or `axiom` declarations, and `-DwarningAsError=true`. All 130 declarations pass standalone `leanchecker -v` and `leanchecker --fresh -v`, and every public theorem depends at most on `[propext, Quot.sound]` (no `Classical.choice`). The geometric cone lemma is formalised over integer linear distances $d$ (covering rational $d_{ij}$ after denominator clearing), while the graph, channel, pointwise-cut, saturation, and minimum-redundancy theorems are polymorphic over arbitrary vertex types.
* `verify_causal_reconstruction.py` uses exact `int` and `fractions.Fraction` arithmetic with zero floating-point operations and zero bare `assert` statements. It evaluates the squared condition $(\tau_i - \tau_j)^2 \ge D_{ij}$ directly (including irrational spatial distances such as $\sqrt{10}/3$ in the planar family), exhaustively tests 2,187 measurement graphs across $1+1$, $1+2$, and $1+3$ dimensions (139,968 ordered configuration pairs, 10,935 redundancy checks, 448 channel checks), reproduces the switching triangle plateau $A = 3, B = 6 \implies \Delta(k) = (3, 4, 5, 6, 6, 6)$, and rejects 12 explicit negative controls covering both null boundaries, coincidence, zero height, missing calibration or spatial projections, missing anchor, grouped faults, binary-cut insufficiency, non-saturation, edge-type substitution, and weak threshold equality.
* Neighbouring methods in distance geometry, pairwise-difference cuts, function-correcting codes, multiterminal cuts, and causal-set embeddings were reviewed; publication priority for this combined characterisation remains unconfirmed.

## Reproduce

Run from this directory with Lean 4.36.0 and Python 3 (standard library only):

```sh
lake build
lake env leanchecker -v LorentzianCausalReconstruction
lake env leanchecker --fresh -v LorentzianCausalReconstruction
python3 -I -B verify_causal_reconstruction.py
python3 -I -O -B verify_causal_reconstruction.py
python3 -I -B -W error verify_causal_reconstruction.py
sha256sum -c SHA256SUMS
```
