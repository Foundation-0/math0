# Exact Binary Gram Off-Diagonal Spectrum and Sharp Singleton Obstruction

Consider a two-row binary matrix partitioned into an even number $k$ of column blocks, where block $i$ has width $n_i$ and prescribed row weights $a_i + x$ and $b_i + y$ under common integer shifts $0 \le x \le t$ and $0 \le y \le u$ ($t, u \ge 1$, $0 \le a_i \le n_i - t$, $0 \le b_i \le n_i - u$). Under $\pm 1$ sign encoding, the off-diagonal entry of the $2 \times 2$ Gram matrix is $N - 2d$, where $N = \sum_i n_i$ and $d$ is the Hamming distance between the two rows.

Define the piecewise-linear envelope sums

$$L(z) = \sum_i |a_i - b_i + z|, \qquad H(z) = \sum_i \bigl(n_i - |n_i - a_i - b_i - z|\bigr),$$

together with the global hull bounds $\ell = \min_{-u \le z \le t} L(z)$ and $h = \max_{0 \le z \le t + u} H(z)$, the interior gap endpoints $E = \max(H(0), H(2))$ and $O = \min(L(-1), L(1))$, and the singleton block count $S = \#\{i : n_i = 1\}$.

## Exact Characterisation and Sharpness

1. **Single-interval iff characterisation (`classify`):**
   A Hamming distance $d$ is realisable by some valid shift pair $(x, y) \in [0, t] \times [0, u]$ and binary block completion if and only if

   $$\ell \le d \le h, \qquad d \equiv L(0) \pmod 2, \qquad d \notin (E, O).$$

   Moreover, $E \equiv O \equiv L(0) \pmod 2$ and

   $$O - E \le S,$$

   so at most $\max\!\bigl(0, \lfloor S/2 \rfloor - 1\bigr)$ parity-compatible distances in $[\ell, h]$ can ever be missed.

2. **Why only one gap can open — and only through singletons (`bounds`, `par`, `bridge`, `descend`):**
   At any fixed shift pair $(x, y)$, the attainable Hamming distances form the contiguous step-$2$ interval $[L(x - y), H(x + y)] \cap (L(x - y) + 2\mathbb{Z})$, decoupling the lower endpoint (a function of $x - y$ alone) from the upper endpoint (a function of $x + y$ alone). Because $k$ is even, $L(x - y) \equiv L(0) \pmod 2$ aligns every shift pair into the same parity coset. Stepping diagonally $(x, y) \mapsto (x - 1, y - 1)$ holds $L(x - y)$ fixed while decreasing $s = x + y$ by $2$; therefore, any missed parity-compatible $d \in [\ell, h]$ forces $H(s) < d \iff H(s - 2) < d$ for every $2 \le s \le t + u$. Combined with $L(0) \le H(1)$, strong descent mod $2$ traps every omitted distance inside $(E, O)$.
   Block-by-block, every nonsingleton block ($n_i \ge 2$) contributes nonpositive defect to $L(1) + L(-1) - H(0) - H(2)$, whereas each singleton block ($n_i = 1$) contributes exactly $+2$; summing gives $L(1) + L(-1) \le H(0) + H(2) + 2S$, hence $O - E \le S$. When $S = 0$, the interval $(E, O)$ is empty; when $S > 0$, feasibility on a width-$1$ block forces $t = u = 1$, leaving $(0,0),(1,1) \le E$ and $(1,0),(0,1) \ge O$ so nothing in $(E, O)$ can be reached.

3. **Exact sharpness for every singleton count (`family`, `sharp`):**
   For every $r, s \ge 0$ and $e \in \{0, 1\}$, `family r s e` combines $2s + e$ blocks $(1, 0, 0)$ with $r$ quadruples of width-$2$ blocks $\{(2, 0, 0), (2, 1, 1), (2, 1, 0), (2, 0, 1)\}$ (and one extra $(2, 0, 0)$ when $e = 1$). It has $S = 2s + e$ and exact realisable spectrum

   $$2\mathbb{Z} \cap \bigl([2r, 4r + 2e] \cup [4r + 2s + 2e, 6r + 2s + 2e]\bigr),$$

   attaining $O - E = 2\lfloor S/2 \rfloor$ and the full $\max(0, \lfloor S/2 \rfloor - 1)$ missing parity-compatible distances with arbitrarily large nonsingleton parts.

## Scope

- `BinaryGramSingletonObstruction.lean` is completely self-contained over Lean 4.36.0 `Init` (`bounds`, `par`, `bridge`, `descend`, `classify`, `sharp`), encoding binary block realisability directly through the four nonnegative column-type multiplicities (`11`, `10`, `01`, `00`).
- Odd block counts $k$, non-uniform per-block shift caps, and binary Gram completion for three or more rows lie outside this theorem.
- Independent literature priority has not been established.

## Reproduction

```bash
# Lean 4.36.0 kernel build and independent replay
lean -DwarningAsError=true -o BinaryGramSingletonObstruction.olean BinaryGramSingletonObstruction.lean
LEAN_PATH=. leanchecker -v BinaryGramSingletonObstruction
LEAN_PATH=. leanchecker --fresh BinaryGramSingletonObstruction

# Independent exact bit-enumeration Python oracle (64,951 multisets, 234 sharp cases, 1,188 negative controls)
python3 -I -B verify_binary_gram_singleton.py
python3 -I -O -B verify_binary_gram_singleton.py
python3 -I -B -W error verify_binary_gram_singleton.py
```
