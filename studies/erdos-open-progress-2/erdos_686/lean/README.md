# Scope of the Lean verification

`Strip.lean` imports only `Init` and builds with Lean 4.36.0 (pinned in `lean-toolchain`, no Mathlib). The consecutive product is defined recursively: `block t k` is $(t+1)(t+2)\cdots(t+k)$ and `center t k` is $2t+k+1$. All variables are natural numbers.

* `slope`: if $n<m$, $k\ge2$ and $F_k(m)=N\,F_k(n)$, then $X^k<N\,Y^k$ for $X=2m+k+1$, $Y=2n+k+1$.
* `lowerSlope`: under the same equation with $m\ge n+k$, $N^2\,(Y^2-(k-1)^2)^k\le(X^2-(k-1)^2)^k$.
* `high`: for $N=4$, $m\ge n+k$ and $k\ge2$, one has $k^2<Y$.
* Supporting lemmas: `strict` (strict monotonicity of the centered ratio), `sandwich` (the pairing comparison), `truncBinomial` and `scale` ($4k^k\le(k+2)^k$).

These are the two centered inequalities and the lower bound on $Y$ from [HEIGHT.md](../HEIGHT.md#1-centered-estimates). The logarithmic estimate (1), the square-root expansion, the prime-power arguments and all computations are outside this formalization.

From this directory run

```sh
lake build
lake env leanchecker --fresh --verbose Strip
```

The lakefile sets `warningAsError`. The file contains no `sorry`, `admit` or `axiom` declarations, and `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for `slope`, `high` and `lowerSlope`. The transcripts are the Lean section of [../logs/replay.txt](../logs/replay.txt); `../replay.sh --lean` also writes them to `build.log` and `leanchecker.log` here, which are untracked scratch files (the repository ignores `*.log`).
